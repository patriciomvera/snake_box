import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s32074 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13086752784) (lf 891816087560699964) (lf 57349)) (node (lf 15771984011) (lf 6862972514117985091624) (lf 15771984011) (lf 15771984011)) (node (lf 120410819158163) (lf 1117010363385823296) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028053) (lf 909818389160312840) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 13892706443) (lf 123159665205334) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730988573316399126) (lf 837765192095268910) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357961290) (lf 122604942254092) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658419804) (lf 7674593209172499939340) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1946378259) (lf 138546787024912) (lf 1946378259) (lf 1946378259)) (node (lf 1564859) (lf 9298140893534214635566) (lf 1564859) (lf 1564859)) (node (lf 1876163) (lf 846758100181942292) (lf 1876163) (lf 1876163)) (node (lf 3440925) (lf 7748434233061047418900) (lf 3440925) (lf 3440925))) (node (node (lf 1826971) (lf 1135043453861691408) (lf 1826971) (lf 1826971)) (node (lf 1053955576127045770) (lf 123157516648502) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7181262891) (lf 122608834936902) (lf 7181262891) (lf 7181262891)) (node (lf 3277139) (lf 9002839863767970807850) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1089541) (lf 123158389915688) (lf 1098981670956761148) (lf 1089541)) (node (lf 4362461225) (lf 1080956277062271016) (lf 4362461225) (lf 4362461225)) (node (lf 64327135158293) (lf 8855365006862502707272) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 1098976173398310920) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422773267) (lf 819740897712504848) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023607) (lf 7896026214343152943150) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 120952655151112) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 8560117989505461846028) (lf 1056863) (lf 1056863))) (node (node (lf 33537050976269) (lf 123157785034768) (lf 33537050976269) (lf 33537050976269)) (node (lf 12027736546106405347334) (lf 102258876825652) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7047274567) (lf 909818390569893926) (lf 7047274567) (lf 7047274567)) (node (lf 3309875) (lf 891794095985967124) (lf 3309875) (lf 3309875))) (node (node (lf 417827) (lf 7895990175650529263644) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 900822184887844922) (lf 1695823) (lf 1695823)) (node (lf 16175194347) (lf 114356457824336) (lf 16175194347) (lf 16175194347)) (node (lf 3539291) (lf 846774593728774194) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13356032135) (lf 900827140340645946) (lf 8117504252211544850506) (lf 13356032135)) (node (lf 92487031319405306755432466) (lf 963862685005905960) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134155184283796) (lf 9150666034429723279432) (lf 134155184283796) (lf 134155184283796)) (node (lf 113643749955258445145505848) (lf 909835981346619400) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10182981046450943836164) (lf 927833887449874448) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 94905178124558541550665754) (lf 963865983540789294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 1004400582834143244) (lf 139103053766813) (lf 139103053766813)) (node (lf 1126035162746568894) (lf 7674755338759085572108) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 103914654638229) (lf 981894675969933328) (lf 103914654638229) (lf 103914654638229)) (node (lf 5973286983) (lf 954873077803057204) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642313) (lf 1044940128319766570) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522875) (lf 990873289130475540) (lf 3522875) (lf 3522875))) (node (node (lf 127005875314855) (lf 7379535384781250838556) (lf 127005875314855) (lf 127005875314855)) (node (lf 8191291231262545068174) (lf 8043744288718243676218) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507192074449) (lf 1044956066809110620) (lf 132507192074449) (lf 132507192074449)) (node (lf 3457393) (lf 7305757431078695960632) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13624369291) (lf 123158725681224) (lf 990907372917162066) (lf 13624369291)) (node (lf 33538930286613) (lf 1008922876038512680) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108007568553951382) (lf 8855419056655101018196) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255135803) (lf 127550328864776) (lf 8255135803) (lf 8255135803))) (node (node (lf 1499287) (lf 981880382318559248) (lf 1499287) (lf 1499287)) (node (lf 68723570860085) (lf 1008919577906233390) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827035) (lf 76972190007308) (lf 1827035) (lf 1827035)) (node (lf 3227913) (lf 990868890010189836) (lf 3227913) (lf 3227913))) (node (node (lf 270351) (lf 1117009263874179088) (lf 270351) (lf 270351)) (node (lf 57729796874249) (lf 123159932780596) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388457) (lf 101161445818424) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162439) (lf 891803992932794406) (lf 3162439) (lf 3162439))) (node (node (lf 7046766601) (lf 8043681221830785957916) (lf 7046766601) (lf 7046766601)) (node (lf 132506252353737) (lf 954876376337989696) (lf 132506252353737) (lf 132506252353737)) (node (lf 16846315731) (lf 936825693675814920) (lf 16846315731) (lf 16846315731)) (node (lf 3375485) (lf 9002920936257845018680) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 155659) (lf 15033982992) (lf 8117477222917199183932) (lf 155659)) (node (lf 1400973) (lf 7822203205952626606120) (lf 1400973) (lf 1400973)) (node (lf 8929206034056162730178) (lf 1117012562409111616) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135043461982863588) (lf 990883183660941320) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 927837190347636870) (lf 1135024766928781398) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 101717107859607) (lf 954858784151732270) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 76972189384712) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792886373586534460) (lf 6789203536828359393292) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107389979) (lf 927841584031383568) (lf 6107389979) (lf 6107389979)) (node (lf 4362575905) (lf 9150666020136072118318) (lf 4362575905) (lf 4362575905)) (node (lf 1990851) (lf 945837291984273428) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 7674674278363839266836) (lf 3359007) (lf 3359007))) (node (node (lf 1564815) (lf 7379454319987958022172) (lf 1564815) (lf 1564815)) (node (lf 761931) (lf 7822320307239519846454) (lf 761931) (lf 761931)) (node (lf 16846250155) (lf 111057050468426) (lf 16846250155) (lf 16846250155)) (node (lf 3424599) (lf 1098971775352274986) (lf 3424599) (lf 3424599)))) (node (node (node (lf 106501) (lf 900827139535339566) (lf 1044938474891575356) (lf 106501)) (node (lf 7583834159) (lf 7379517376979811090472) (lf 7583834159) (lf 7583834159)) (node (lf 5973385237) (lf 8855392028460266979400) (lf 5973385237) (lf 5973385237)) (node (lf 16577781943) (lf 101160975794184) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 927827290380009488) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119913) (lf 9297978763947629002798) (lf 66524279119913) (lf 66524279119913)) (node (lf 8389369947) (lf 7248535560) (lf 8389369947) (lf 8389369947)) (node (lf 974959) (lf 7453331359479384997900) (lf 974959) (lf 974959))) (node (node (lf 85835946946058649289785356) (lf 109955995140112) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 113812943986823) (lf 1080966172666970164) (lf 113812943986823) (lf 113812943986823)) (node (lf 16577798375) (lf 1004423674323501094) (lf 16577798375) (lf 16577798375)) (node (lf 3424565) (lf 8560199058696801173524) (lf 3424565) (lf 3424565))) (node (node (lf 15302197380) (lf 9297942725255005323292) (lf 15302197380) (lf 15302197380)) (node (lf 100949364644900102929465358) (lf 981886979388473402) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943823) (lf 1044950569250971730) (lf 16040943823) (lf 16040943823)) (node (lf 3195235) (lf 8560199075189475590194) (lf 3195235) (lf 3195235)))) (node (node (node (lf 79791760605864921497911300) (lf 113262784528448) (lf 9002956974950468698186) (lf 79791760605864921497911300)) (node (lf 133603213598867) (lf 1116985074618204200) (lf 133603213598867) (lf 133603213598867)) (node (lf 48934106587159) (lf 1008922878588649550) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775456441) (lf 108858899480584) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10182981059645553156100) (lf 123156576927760) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 102816351084699) (lf 1116988373153087534) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053717661) (lf 860290892316508172) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658034801) (lf 8560199054298754662412) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914386137229) (lf 1135017065582231568) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535120453641) (lf 1117002666804314164) (lf 44535120453641) (lf 44535120453641)) (node (lf 108807456308923179341512744) (lf 1098983323848310826) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408193) (lf 8560054953404329705510) (lf 3408193) (lf 3408193))) (node (node (lf 1035927981531660455) (lf 9150422815860589019164) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1712209) (lf 9150566947541339553850) (lf 1712209) (lf 1712209)) (node (lf 132507124957392) (lf 1099000919389798492) (lf 132507124957392) (lf 132507124957392)) (node (lf 3277173) (lf 846777890921480248) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1140957195) (lf 954876383787122766) (lf 1098993765584830546) (lf 1140957195)) (node (lf 11363464596172608782356) (lf 1008923975550156840) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 66526426882133) (lf 9150666041026793046100) (lf 66526426882133) (lf 66526426882133)) (node (lf 16980598971) (lf 120953527566344) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159239) (lf 1135002771930857488) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311901) (lf 7896161322331974303790) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709958095056) (lf 1044940126306500620) (lf 123709958095056) (lf 123709958095056)) (node (lf 3244301) (lf 8560280119092047478796) (lf 3244301) (lf 3244301))) (node (node (lf 778267) (lf 1080981565829988368) (lf 778267) (lf 778267)) (node (lf 127557309112518) (lf 136354475212852) (lf 127557309112518) (lf 127557309112518)) (node (lf 136905372803241) (lf 936852082962071612) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457353) (lf 936839987864404006) (lf 3457353) (lf 3457353))) (node (node (lf 128105521160359) (lf 7896134290838605381660) (lf 128105521160359) (lf 128105521160359)) (node (lf 1080987069898670280) (lf 1080977167783411776) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2007157) (lf 76973061799944) (lf 2007157) (lf 2007157)) (node (lf 3506557) (lf 9002947957855609290808) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204357) (lf 927848736091652124) (lf 8560226102284798001212) (lf 1204357)) (node (lf 1433647) (lf 8855220874082240544808) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 138553498501184) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982748884) (lf 846770192460890120) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 2214731789) (lf 1135026965952036954) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925142) (lf 1080959575597154350) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 105015708942344) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664395965) (lf 9002812825677532119052) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698127515) (lf 123157516566544) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 900819985864507444) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1044940126843371540) (lf 7852597349) (lf 7852597349)) (node (lf 3162407) (lf 7305757411287486660628) (lf 3162407) (lf 3162407))) (node (node (lf 2214830097) (lf 8855193845887406506012) (lf 2214830097) (lf 2214830097)) (node (lf 7315480589) (lf 8855392018564662329398) (lf 7315480589) (lf 7315480589)) (node (lf 8389533805) (lf 111063493083210) (lf 8389533805) (lf 8389533805)) (node (lf 3211609) (lf 828760193877082162) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1220741) (lf 109964249595956) (lf 909835983628353606) (lf 1220741)) (node (lf 7583637521) (lf 837761893963087912) (lf 7583637521) (lf 7583637521)) (node (lf 7852433429) (lf 1008923977697640520) (lf 7852433429) (lf 7852433429)) (node (lf 66528440295481) (lf 891816085010481160) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12013756563) (lf 1116978477548142608) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 7896044228741662457902) (lf 16711622839) (lf 16711622839)) (node (lf 6241820701) (lf 666609717040283660) (lf 6241820701) (lf 6241820701)) (node (lf 2056431) (lf 8117414146134136815628) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663780156267462668) (lf 119852807749648) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 127008023109831) (lf 113254932676660) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 122606687453222) (lf 16040911015) (lf 16040911015)) (node (lf 3408183) (lf 936830093601931284) (lf 3408183) (lf 3408183))) (node (node (lf 88858040197222780681601030) (lf 954848888547082268) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912858300559) (lf 1135009369000771642) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040714415) (lf 1098993765584724050) (lf 16040714415) (lf 16040714415)) (node (lf 3211625) (lf 945853785531105330) (lf 3211625) (lf 3211625)))) (node (node (node (lf 5033517067) (lf 15032909859) (lf 990902975944425546) (lf 5033517067)) (node (lf 133053390676114) (lf 7896107275837910876200) (lf 133053390676114) (lf 133053390676114)) (node (lf 103367511432038939215151126) (lf 1008926177123582030) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905708437688) (lf 1044946171204288520) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10537312389) (lf 95661001654288) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150620029082) (lf 7896107279136445759534) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135030266232520860) (lf 1004411577950584844) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3187075) (lf 936825694213242892) (lf 3187075) (lf 3187075))) (node (node (lf 6936696433977169445004) (lf 123159127375888) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 5973352521) (lf 1080977167783411764) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803303) (lf 1004423675128807474) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522881) (lf 828753596807315494) (lf 3522881) (lf 3522881))) (node (node (lf 1384489) (lf 954848888547180572) (lf 1384489) (lf 1384489)) (node (lf 44535523123217) (lf 927851479636181056) (lf 44535523123217) (lf 44535523123217)) (node (lf 7852679219) (lf 1099005865245966440) (lf 7852679219) (lf 7852679219)) (node (lf 3408249) (lf 7674737348549831868472) (lf 3408249) (lf 3408249)))) (node (node (node (lf 10537246859) (lf 1135020368882270286) (lf 127550597431384) (lf 10537246859)) (node (lf 11363716799950764785684) (lf 9298140890235679752232) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1549287205854937160) (lf 1117015867252473942) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 16846250171) (lf 6936642381429482881036) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416458901) (lf 109955995041808) (lf 12416458901) (lf 12416458901)) (node (lf 16980091067) (lf 9150539919346505515054) (lf 16980091067) (lf 16980091067)) (node (lf 843877) (lf 76973062479884) (lf 843877) (lf 843877)) (node (lf 3178773) (lf 1098955282677858316) (lf 3178773) (lf 3178773))) (node (node (lf 1319067) (lf 1080983764853276688) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 1135043453861691444) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 105015977803836) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359055) (lf 8560280133385698639910) (lf 3359055) (lf 3359055))) (node (node (lf 10994520702000933650442) (lf 8043744272225569259548) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12470512453668972429395) (lf 981901273039798336) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 68727329169461) (lf 846758097832804360) (lf 68727329169461) (lf 68727329169461)) (node (lf 3408255) (lf 1044936275599753272) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204363) (lf 123158389817372) (lf 945859283089244220) (lf 1204363)) (node (lf 855780147877691534) (lf 92363272126504) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972369429) (lf 7822347338732888768584) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986667575) (lf 891810587452260360) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907356971112272592904) (lf 1117024662070427760) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 35737953558581) (lf 819750793988456494) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191345281055680184474) (lf 111057050353672) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104999932092) (lf 7674674273965792755724) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 14698111115) (lf 102258876825616) (lf 14698111115) (lf 14698111115)) (node (lf 1630279) (lf 123157516566580) (lf 1630279) (lf 1630279)) (node (lf 958565) (lf 122605479493652) (lf 958565) (lf 958565)) (node (lf 3309867) (lf 8117414150532183326740) (lf 3309867) (lf 3309867))) (node (node (lf 15100813469) (lf 6862972507520915324956) (lf 15100813469) (lf 15100813469)) (node (lf 893021) (lf 1008926175512969270) (lf 893021) (lf 893021)) (node (lf 7584210991) (lf 945870277333106768) (lf 7584210991) (lf 7584210991)) (node (lf 3391835) (lf 7674692309255023198258) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208351879) (lf 107214598045750) (lf 108858899628102) (lf 11208351879)) (node (lf 32439284441139) (lf 8855274917277769089064) (lf 32439284441139) (lf 32439284441139)) (node (lf 134705007206549) (lf 8855419050058031251528) (lf 134705007206549) (lf 134705007206549)) (node (lf 66527500640313) (lf 990895278289027080) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1220629) (lf 819747494782369808) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 9297996778346138517550) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218715) (lf 1004393985764278284) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023647) (lf 7453376395475658784780) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230805) (lf 138546787123216) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466154191170060422) (lf 15032909876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 1004406082405629994) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359035) (lf 9002956945263654748180) (lf 3359035) (lf 3359035))) (node (node (lf 100617059377319) (lf 1134992876326256668) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405532717255) (lf 9298059835337991585850) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584194665) (lf 12818677848) (lf 7584194665) (lf 7584194665)) (node (lf 3260781) (lf 990889781804892210) (lf 3260781) (lf 3260781)))) (node (node (node (lf 13624254603) (lf 927851487487967304) (lf 114356457766992) (lf 13624254603)) (node (lf 64325255864371) (lf 9150485872852442087464) (lf 64325255864371) (lf 64325255864371)) (node (lf 118211661586583) (lf 1008923978502946900) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615731) (lf 114356457701384) (lf 8389615731) (lf 8389615731))) (node (node (lf 1237015) (lf 900815587817930768) (lf 1237015) (lf 1237015)) (node (lf 35738222026805) (lf 9150485876150976970798) (lf 35738222026805) (lf 35738222026805)) (node (lf 778331) (lf 936825694683004940) (lf 778331) (lf 778331)) (node (lf 3293443) (lf 9002947933666353479692) (lf 3293443) (lf 3293443))) (node (node (lf 8117414155484147122316) (lf 963886874261880848) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5973286921) (lf 1117009263874179124) (lf 5973286921) (lf 5973286921)) (node (lf 136904835915945) (lf 97863783407666) (lf 136904835915945) (lf 136904835915945)) (node (lf 3227973) (lf 7674692302657953431590) (lf 3227973) (lf 3227973))) (node (node (lf 31338833174537) (lf 1080949679992602652) (lf 31338833174537) (lf 31338833174537)) (node (lf 7583965201) (lf 123158724673600) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 747674506507681800) (lf 16443662547) (lf 16443662547)) (node (lf 3506553) (lf 7674755362948341383224) (lf 3506553) (lf 3506553)))) (node (node (node (lf 3154255887) (lf 1080980471888609364) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796951) (lf 9150666016837537234984) (lf 31339772796951) (lf 31339772796951)) (node (lf 1794139) (lf 1135030266030424154) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 8559955859918876213260) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12349259924) (lf 119852807651344) (lf 12349259924) (lf 12349259924)) (node (lf 532543) (lf 9150548926545760272430) (lf 532543) (lf 532543)) (node (lf 13060808272824844976162) (lf 1099000914021089292) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3293461) (lf 747678909252026388) (lf 3293461) (lf 3293461))) (node (node (lf 1826977) (lf 136354475212816) (lf 1826977) (lf 1826977)) (node (lf 129206509461643) (lf 927841584031465526) (lf 129206509461643) (lf 129206509461643)) (node (lf 9150666052578913616040) (lf 1099000917242314812) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3490127) (lf 1098969576329019430) (lf 3490127) (lf 3490127))) (node (node (lf 11745452171) (lf 1135030261869674524) (lf 11745452171) (lf 11745452171)) (node (lf 12470512453668972421138) (lf 1135023662652096576) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 139104933028083) (lf 81371108376584) (lf 139104933028083) (lf 139104933028083)) (node (lf 3539327) (lf 1044936275868319800) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 155653) (lf 109964249595920) (lf 9002902924058358759484) (lf 155653)) (node (lf 102816082649227) (lf 783718698434543656) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361377491) (lf 1135024762163740736) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641205973) (lf 936839987327189000) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 11745222791) (lf 1080981571400237142) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 95661807009838) (lf 101717107957927) (lf 101717107957927)) (node (lf 104575551798932480008470554) (lf 105013293342740) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672658288700) (lf 8560036924712169029644) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946378251) (lf 837769590141796368) (lf 1946378251) (lf 1946378251)) (node (lf 1564855) (lf 1080987067549089838) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 909808494965243924) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 801722103438393364) (lf 3473693) (lf 3473693))) (node (node (lf 1237135) (lf 6420223628153316507676) (lf 1237135) (lf 1237135)) (node (lf 1053962173196812426) (lf 1080963973643763766) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943819) (lf 936859779543466058) (lf 16040943819) (lf 16040943819)) (node (lf 3342675) (lf 8560136020396645777450) (lf 3342675) (lf 3342675)))) (node (node (node (lf 872488965) (lf 1080971124227833896) (lf 8560280145480326545468) (lf 872488965)) (node (lf 3154452497) (lf 1116985074618105896) (lf 3154452497) (lf 3154452497)) (node (lf 6241853525) (lf 7896161336625625464904) (lf 6241853525) (lf 6241853525)) (node (lf 16577880279) (lf 846777889042399240) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570453523) (lf 837755296490422288) (lf 5570453523) (lf 5570453523)) (node (lf 66524279136297) (lf 1008906383766503470) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241869909) (lf 127556167467016) (lf 6241869909) (lf 6241869909)) (node (lf 1007735) (lf 828739304498331660) (lf 1007735) (lf 1007735))) (node (node (lf 51129237020685) (lf 1080966172666970128) (lf 51129237020685) (lf 51129237020685)) (node (lf 12027736550504451858438) (lf 900822184887795764) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7047274535) (lf 91265841168422) (lf 7047274535) (lf 7047274535)) (node (lf 3326259) (lf 8560181044298291658772) (lf 3326259) (lf 3326259))) (node (node (lf 1384581) (lf 1008901984511967260) (lf 1384581) (lf 1384581)) (node (lf 61028197556295) (lf 927843783054721082) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194343) (lf 1098992666073096272) (lf 16175194343) (lf 16175194343)) (node (lf 3318163) (lf 9002857882564526833714) (lf 3318163) (lf 3318163)))) (node (node (node (lf 891803995751956615) (lf 123158390063162) (lf 936859780415881290) (lf 891803995751956615)) (node (lf 102816619585683) (lf 981877083783823400) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 9298239987019668127816) (lf 1761367) (lf 1761367)) (node (lf 113643749955257345633878072) (lf 936857579513495560) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10182981059645553156114) (lf 954855485616750608) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 94905178124558541550600218) (lf 981880382318706734) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218709) (lf 860288693293219852) (lf 139103322218709) (lf 139103322218709)) (node (lf 8658067577) (lf 7748542315054057996300) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506840682645) (lf 123158724673552) (lf 121506840682645) (lf 121506840682645)) (node (lf 7047028807) (lf 963880277192015924) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642281) (lf 105014769844266) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244349) (lf 9003001981259928535060) (lf 3244349) (lf 3244349))) (node (node (lf 100617059360903) (lf 7896044218846057807900) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125297806) (lf 1008923976758116410) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507124957392) (lf 120953527591004) (lf 132507124957392) (lf 132507124957392)) (node (lf 3482023) (lf 7453331383668640809016) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13624500363) (lf 1080973874818842696) (lf 115455969394770) (lf 13624500363)) (node (lf 64325524332597) (lf 8855392010868080934952) (lf 64325524332597) (lf 64325524332597)) (node (lf 1108007568553853078) (lf 1080987070099226708) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599027) (lf 7248478216) (lf 16980599027) (lf 16980599027))) (node (node (lf 1761431) (lf 123156979630096) (lf 1761431) (lf 1761431)) (node (lf 68723570860061) (lf 8855364992568851546158) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827031) (lf 122604942458892) (lf 1827031) (lf 1827031)) (node (lf 3260681) (lf 1044912086343942156) (lf 3260681) (lf 3260681))) (node (node (lf 778273) (lf 1135023662652096528) (lf 778273) (lf 778273)) (node (lf 57730333745161) (lf 1080983764853276724) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835899593) (lf 990893079467360312) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211591) (lf 7674755353052736733222) (lf 3211591) (lf 3211591))) (node (node (lf 57728185999369) (lf 1008916278163341340) (lf 57728185999369) (lf 57728185999369)) (node (lf 123159329751240) (lf 963883575726948416) (lf 123159329751240) (lf 123159329751240)) (node (lf 16846315699) (lf 76971719622664) (lf 16846315699) (lf 16846315699)) (node (lf 3391869) (lf 936849883469054008) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 9518673074317735018500) (lf 131954482479120) (lf 8560199080687033729084) (lf 9518673074317735018500)) (node (lf 12684976269) (lf 7895990182247599030312) (lf 12684976269) (lf 12684976269)) (node (lf 8043744303020015894674) (lf 1135026961187029056) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135043461982863572) (lf 1044926379994693640) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1140973581) (lf 123159933640794) (lf 1140973581) (lf 1140973581)) (node (lf 135802102669479) (lf 963865983540690990) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139091) (lf 122604941836296) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245789) (lf 7674647252368028483596) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10537361555) (lf 954863182198259728) (lf 10537361555) (lf 10537361555)) (node (lf 8657575997) (lf 9298239972726016966702) (lf 8657575997) (lf 8657575997)) (node (lf 1089999768121016514) (lf 81370236518420) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3440927) (lf 7748461254658811691028) (lf 3440927) (lf 3440927))) (node (node (lf 1826959) (lf 7822176177757792567324) (lf 1826959) (lf 1826959)) (node (lf 893003) (lf 8855337975369133785142) (lf 893003) (lf 893003)) (node (lf 15772246187) (lf 990902975072010314) (lf 15772246187) (lf 15772246187)) (node (lf 3490135) (lf 6936804531906789441586) (lf 3490135) (lf 3490135)))) (node (node (node (lf 172037) (lf 963877534318641198) (lf 9003056046445689634876) (lf 172037)) (node (lf 7583686673) (lf 1008906383363850280) (lf 7583686673) (lf 7583686673)) (node (lf 64327403610133) (lf 9150539933640156676168) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577650871) (lf 1044936275599491080) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 963856087935844368) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023593) (lf 837765192497971246) (lf 66524816023593) (lf 66524816023593)) (node (lf 6241869853) (lf 134153237331976) (lf 6241869853) (lf 6241869853)) (node (lf 909407) (lf 7674692288364302270476) (lf 909407) (lf 909407))) (node (node (lf 85837127537679366701088780) (lf 113254932676624) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127008023060679) (lf 1116994970222805044) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257863) (lf 1044926379995160614) (lf 15638257863) (lf 15638257863)) (node (lf 3506485) (lf 909808495837659156) (lf 3506485) (lf 3506485))) (node (node (lf 1368103) (lf 837755296490618908) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929432590) (lf 123157785083962) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943791) (lf 115455969452114) (lf 16040943791) (lf 16040943791)) (node (lf 3309923) (lf 9002920932959310135346) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9740205152082650513412) (lf 116561319460928) (lf 1044946171204403274) (lf 9740205152082650513412)) (node (lf 102266796662930) (lf 1134999473396121640) (lf 102266796662930) (lf 102266796662930)) (node (lf 65426781003847) (lf 8855392031758801862734) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641238713) (lf 1098987168514752520) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10537312403) (lf 1080956277062172688) (lf 10537312403) (lf 10537312403)) (node (lf 138001260109995) (lf 1135002771931004974) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135030266232520916) (lf 846753702135431180) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8658034753) (lf 909804097791148044) (lf 8658034753) (lf 8658034753))) (node (node (lf 121506572181645) (lf 954876376337989648) (lf 121506572181645) (lf 121506572181645)) (node (lf 57730333745223) (lf 1135017065582231604) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751456828358694338600) (lf 860288695843356722) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440961) (lf 6936777503711955402790) (lf 3440961) (lf 3440961))) (node (node (lf 1035923583082487942) (lf 9297996768450533867548) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 5436465225) (lf 1135030263882940474) (lf 5436465225) (lf 5436465225)) (node (lf 16175136976) (lf 127556167499880) (lf 16175136976) (lf 16175136976)) (node (lf 3309941) (lf 8560136028093227171896) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1946263563) (lf 963883583041880142) (lf 1044956066809086040) (lf 1946263563)) (node (lf 11363716799950966136882) (lf 8855401018067335692328) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 66526426882121) (lf 9298239993616737894484) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846315739) (lf 127550597431304) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642887) (lf 100059182432272) (lf 14429642887) (lf 14429642887)) (node (lf 68723570810909) (lf 8043735274921919152174) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709958095008) (lf 1044912086343999500) (lf 123709958095008) (lf 123709958095008)) (node (lf 3260685) (lf 990868891083964428) (lf 3260685) (lf 3260685))) (node (node (lf 188431) (lf 1117010363385823248) (lf 188431) (lf 188431)) (node (lf 13960290502) (lf 138553498501172) (lf 13960290502) (lf 13960290502)) (node (lf 132506789159081) (lf 945860937725395004) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391821) (lf 8560226090190170095654) (lf 3391821) (lf 3391821))) (node (node (lf 15637881001) (lf 1008919576698273820) (lf 15637881001) (lf 15637881001)) (node (lf 131956429430984) (lf 1117005965339246656) (lf 131956429430984) (lf 131956429430984)) (node (lf 68727597867093) (lf 1098955282677071880) (lf 68727597867093) (lf 68727597867093)) (node (lf 3539325) (lf 945857082723811384) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597573) (lf 963877533110681628) (lf 936852083834486844) (lf 1597573)) (node (lf 3154468903) (lf 9150368779262130241576) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 1117024657037197376) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 1044928579017981960) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 131956429316208) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651826838) (lf 1116988373152989230) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855819) (lf 105015977410568) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105000128732) (lf 6936804511016068513804) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 12550627475) (lf 1080963973643681808) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 954863182198259764) (lf 1728707) (lf 1728707)) (node (lf 860261) (lf 1044916484390510612) (lf 860261) (lf 860261)) (node (lf 3309863) (lf 7453331363877431509012) (lf 3309863) (lf 3309863))) (node (node (lf 4362346525) (lf 9150341751067296202780) (lf 4362346525) (lf 4362346525)) (node (lf 761937) (lf 9150539923744552026166) (lf 761937) (lf 761937)) (node (lf 13429788193594314408036) (lf 111057922941002) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277145) (lf 9002839868166017318962) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2617319431) (lf 117660831105076) (lf 936857580050448454) (lf 2617319431)) (node (lf 7583834129) (lf 7379535391378320605224) (lf 7583834129) (lf 7583834129)) (node (lf 134705007206611) (lf 8855401035659521736776) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528306077785) (lf 909830483788398600) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14161240211) (lf 1134992876326060048) (lf 14161240211) (lf 14161240211)) (node (lf 16711622825) (lf 1008908582789791790) (lf 16711622825) (lf 16711622825)) (node (lf 68725718556701) (lf 1004384090159480844) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056415) (lf 8560136003903971360780) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736230924) (lf 15032909840) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466157489772093634) (lf 116553870213172) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781959) (lf 860285396771553322) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 945837291514511380) (lf 3424567) (lf 3424567))) (node (node (lf 88859811120685952419553314) (lf 123155771719708) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 131405666967751) (lf 7822320309438543102010) (lf 131405666967751) (lf 131405666967751)) (node (lf 8855513644349823500462) (lf 120959097602136) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3178861) (lf 9002956961756329164850) (lf 3178861) (lf 3178861)))) (node (node (node (lf 9597722763) (lf 15033983040) (lf 1044946171472969802) (lf 9597722763)) (node (lf 1089973376620322962) (lf 8043681228427855724584) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 103367511432038939215052822) (lf 1080987069696573518) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905708339384) (lf 111057922768904) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14295474325) (lf 819750793317302288) (lf 14295474325) (lf 14295474325)) (node (lf 9224227824150619963546) (lf 8043681231726390607918) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1135028616763703452) (lf 909832137485139980) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3219847) (lf 8117504218126684389388) (lf 3219847) (lf 3219847))) (node (node (lf 8117288054694580748428) (lf 1080977167783411728) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7047094345) (lf 1117005965339246644) (lf 7047094345) (lf 7047094345)) (node (lf 132506789404873) (lf 1044940128856637490) (lf 132506789404873) (lf 132506789404873)) (node (lf 3547567) (lf 8560118003799113007142) (lf 3547567) (lf 3547567))) (node (node (lf 3825541159) (lf 963856087936139292) (lf 3825541159) (lf 3825541159)) (node (lf 62127843434513) (lf 954873077803057216) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 134153237332076) (lf 7718199347) (lf 7718199347)) (node (lf 3424633) (lf 891813887195267128) (lf 3424633) (lf 3424633)))) (node (node (node (lf 10537246853) (lf 963886881576763476) (lf 1099005860212703320) (lf 10537246853)) (node (lf 11363716799950966136852) (lf 1080987067146436648) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 12691900403601495457864) (lf 1135030265761988694) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16846119099) (lf 7453151215494289850380) (lf 16846119099) (lf 16846119099))) (node (node (lf 101165808402580) (lf 113254932578320) (lf 101165808402580) (lf 101165808402580)) (node (lf 139100906021021) (lf 9298113871936450363438) (lf 139100906021021) (lf 139100906021021)) (node (lf 942181) (lf 122604942622732) (lf 942181) (lf 942181)) (node (lf 3195157) (lf 6936723450620822208532) (lf 3195157) (lf 3195157))) (node (node (lf 1319063) (lf 1117012562409111568) (lf 1319063) (lf 1319063)) (node (lf 6107553867) (lf 837769590544482358) (lf 6107553867) (lf 6107553867)) (node (lf 8855486620552901755048) (lf 103361341546556) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408207) (lf 990883184735125542) (lf 3408207) (lf 3408207))) (node (node (lf 10994736874783047434250) (lf 1008923974744850460) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12470404365078758055954) (lf 123159530078272) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 112434676557187077582389332) (lf 891794094777597960) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3441023) (lf 101162318233656) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597579) (lf 878297596123529256) (lf 990895278289256508) (lf 1597579)) (node (lf 1071961176664260774) (lf 900812289283096616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 6241820755) (lf 7896134315027861192776) (lf 6241820755) (lf 6241820755)) (node (lf 16712130803) (lf 945853783786012680) (lf 16712130803) (lf 16712130803))) (node (node (lf 1204243) (lf 756690501989793808) (lf 1204243) (lf 1204243)) (node (lf 31339772813353) (lf 7379517380278345973806) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675162) (lf 114355585286152) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104597278908) (lf 7748461250260765179916) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 14698373275) (lf 900822184887795728) (lf 14698373275) (lf 14698373275)) (node (lf 47834058006599) (lf 1080963973643681844) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580645) (lf 1098983322371915796) (lf 16443580645) (lf 16443580645)) (node (lf 3326251) (lf 8560136008302017871892) (lf 3326251) (lf 3326251))) (node (node (lf 1843361) (lf 783712101364776988) (lf 1843361) (lf 1843361)) (node (lf 761869) (lf 1117015865104990262) (lf 761869) (lf 761869)) (node (lf 7449960527) (lf 114355585351760) (lf 7449960527) (lf 7449960527)) (node (lf 3440987) (lf 7748479285549995622450) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13355835527) (lf 123158390030390) (lf 1098987168514900038) (lf 13355835527)) (node (lf 30240126951443) (lf 9150422822457658785832) (lf 30240126951443) (lf 30240126951443)) (node (lf 134155184283858) (lf 9150566955237920948296) (lf 134155184283858) (lf 134155184283858)) (node (lf 113643749955258445950943288) (lf 1044938474622779400) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 29139004465171) (lf 837761893560287248) (lf 29139004465171) (lf 29139004465171)) (node (lf 33539064487963) (lf 900815587818078254) (lf 33539064487963) (lf 33539064487963)) (node (lf 123709890977949) (lf 860280996711710732) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023615) (lf 891789697939456012) (lf 2023615) (lf 2023615))) (node (node (lf 121506572230797) (lf 927851479636181008) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466157489704943750) (lf 131948912050228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 945860936517435434) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 990873288056700948) (lf 3391803) (lf 3391803))) (node (node (lf 96218610196615) (lf 819740898383806492) (lf 96218610196615) (lf 96218610196615)) (node (lf 113813078204559) (lf 1008919578711539770) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584194641) (lf 7248535640) (lf 7584194641) (lf 7584194641)) (node (lf 3285391) (lf 9003001997752602951730) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11476787339) (lf 954873085252239432) (lf 990906274479308880) (lf 11476787339)) (node (lf 33538661834773) (lf 9298059825442386935848) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804116066455) (lf 8855401042256591503444) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615723) (lf 115454627168264) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838921751) (lf 927837185984806928) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026781) (lf 9298059828740921819182) (lf 35738222026781) (lf 35738222026781)) (node (lf 778327) (lf 945832893937762316) (lf 778327) (lf 778327)) (node (lf 3326211) (lf 945832893468000268) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615890572) (lf 981901273039798288) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7047028745) (lf 1135023662652096564) (lf 7047028745) (lf 7047028745)) (node (lf 128108608430249) (lf 122607492759602) (lf 128108608430249) (lf 128108608430249)) (node (lf 3260741) (lf 8560136018197622521894) (lf 3260741) (lf 3260741))) (node (node (lf 57728185999399) (lf 1116978477548437532) (lf 57728185999399) (lf 57728185999399)) (node (lf 123709085573321) (lf 1080973869248479296) (lf 123709085573321) (lf 123709085573321)) (node (lf 16443662515) (lf 828739301008310280) (lf 16443662515) (lf 16443662515)) (node (lf 3539321) (lf 909828285704781880) (lf 3539321) (lf 3539321)))) (node (node (node (lf 5301739535) (lf 1117009268907638868) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855654) (lf 9298239969427482083368) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278219) (lf 9298239996915272777818) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 666609717912698892) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12349341846) (lf 15032811536) (lf 12349341846) (lf 12349341846)) (node (lf 516155) (lf 9298122879135705120814) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 860280997248581652) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 6936741465019331723284) (lf 3326229) (lf 3326229))) (node (node (lf 1269911) (lf 138553498501136) (lf 1269911) (lf 1269911)) (node (lf 129207314768011) (lf 954863182198341686) (lf 129207314768011) (lf 129207314768011)) (node (lf 1925227) (lf 108858027212870) (lf 1925227) (lf 1925227)) (node (lf 3539279) (lf 801734199408476202) (lf 3539279) (lf 3539279))) (node (node (lf 15772016811) (lf 9298239962830412316700) (lf 15772016811) (lf 15772016811)) (node (lf 120410953392339) (lf 981902372551442496) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641320661) (lf 765703198936973320) (lf 136905641320661) (lf 136905641320661)) (node (lf 107213658325008) (lf 1098979471933669432) (lf 107213658325008) (lf 107213658325008)))))) (node (node (node (node (node (lf 90119) (lf 116561319460880) (lf 7674755365147364638780) (lf 90119)) (node (lf 1053944579064422538) (lf 7379481348182792060968) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410953375891) (lf 123159932780608) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664461525) (lf 945847186716147720) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 13892706439) (lf 1117010363385823267) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957911) (lf 900815587817979950) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 105015306608690) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672121417788) (lf 747674511205515276) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959660571) (lf 100059853537296) (lf 3959660571) (lf 3959660571)) (node (lf 1564847) (lf 1117015864568119342) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 1004413777510744084) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 8560090972305744085012) (lf 3490077) (lf 3490077))) (node (node (lf 1564823) (lf 756690502795198492) (lf 1564823) (lf 1564823)) (node (lf 8634058124478159274122) (lf 1116992771199598646) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 945866978798223434) (lf 16040943787) (lf 16040943787)) (node (lf 3359063) (lf 8560199070791429079082) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409359877) (lf 107214061174830) (lf 990895279363031100) (lf 1409359877)) (node (lf 7583686697) (lf 1134999473396023336) (lf 7583686697) (lf 7583686697)) (node (lf 51133264076821) (lf 8043735289215570313288) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880247) (lf 891813885987192840) (lf 16577880247) (lf 16577880247))) (node (node (lf 10134659219) (lf 85766202163216) (lf 10134659219) (lf 10134659219)) (node (lf 35737953542185) (lf 8855256906177794457646) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718605909) (lf 127550328922120) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007727) (lf 9002839847275296391180) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569877) (lf 1116994970222805008) (lf 51131384569877) (lf 51131384569877)) (node (lf 118211393167559) (lf 954865381221548084) (lf 118211393167559) (lf 118211393167559)) (node (lf 6912794663) (lf 990896932522786854) (lf 6912794663) (lf 6912794663)) (node (lf 3375413) (lf 891794097328144404) (lf 3375413) (lf 3375413))) (node (node (lf 1876137) (lf 8855220867485170778140) (lf 1876137) (lf 1876137)) (node (lf 43435743043599) (lf 954865381221597242) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194319) (lf 115455096979538) (lf 16175194319) (lf 16175194319)) (node (lf 3514795) (lf 891810588660383794) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926016521) (lf 1080971125435793466) (lf 945866978328461386) (lf 40134926016521)) (node (lf 133603213631667) (lf 123156577124392) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106587207) (lf 9298276015816687157320) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554793) (lf 108857557303304) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10182981059645083369476) (lf 963862685005709328) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103916399648923) (lf 123156979777582) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890928797) (lf 828739303625916428) (lf 123709890928797) (lf 123709890928797)) (node (lf 8658067569) (lf 909804096448970764) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506840682637) (lf 1080973869248479248) (lf 121506840682637) (lf 121506840682637)) (node (lf 4899528713) (lf 123158724673588) (lf 4899528713) (lf 4899528713)) (node (lf 66527500509225) (lf 93465736896554) (lf 66527500509225) (lf 66527500509225)) (node (lf 3350935) (lf 1044916484659019796) (lf 3350935) (lf 3350935))) (node (node (lf 127005875364007) (lf 1008908581581832220) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092566125265038) (lf 1008926175781404730) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175186152) (lf 122610311331932) (lf 16175186152) (lf 16175186152)) (node (lf 3506545) (lf 7674692312553558081592) (lf 3506545) (lf 3506545)))) (node (node (node (lf 7453250302387237781643) (lf 1117002671837872200) (lf 1098993765584666706) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 9150539916047970631720) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 1117015867118256212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 134148203937800) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159251) (lf 1080959575597105168) (lf 12282159251) (lf 12282159251)) (node (lf 35738221977629) (lf 9150512897748741242926) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827023) (lf 990868890211549196) (lf 1827023) (lf 1827023)) (node (lf 3326217) (lf 76973062422540) (lf 3326217) (lf 3326217))) (node (node (lf 221207) (lf 981902372551442448) (lf 221207) (lf 221207)) (node (lf 99135754527527676485877768) (lf 1117012562409111604) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835899561) (lf 105015709368376) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293511) (lf 8560199068592405823526) (lf 3293511) (lf 3293511))) (node (node (lf 12416524455) (lf 8855337961075482624028) (lf 12416524455) (lf 12416524455)) (node (lf 131955422773448) (lf 981897974504865856) (lf 131955422773448) (lf 131955422773448)) (node (lf 16309182643) (lf 990868890009567240) (lf 16309182643) (lf 16309182643)) (node (lf 3416479) (lf 8560226100085774745656) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1106053) (lf 107212853215260) (lf 909830486070214716) (lf 1106053)) (node (lf 1548429) (lf 8043564134837543878696) (lf 1548429) (lf 1548429)) (node (lf 8929188018558074372242) (lf 131956428636224) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1117027414004498644) (lf 91266713174024) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1140957193) (lf 1080983770423492698) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 981880382318608430) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439131) (lf 81370235961352) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067245757) (lf 8560090967907697573900) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537361547) (lf 963870381587218448) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 9298276001523035996206) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1876069) (lf 990873288258060308) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 828743701202665492) (lf 3490079) (lf 3490079))) (node (node (lf 8191210140627507527822) (lf 8043537106642709839900) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 614413) (lf 9150485880549023481910) (lf 614413) (lf 614413)) (node (lf 1126030764498567338) (lf 1044946177043005514) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3539287) (lf 7305739413381651562546) (lf 3539287) (lf 3539287)))) (node (node (node (lf 10000375941) (lf 123158389964846) (lf 1098981670956924988) (lf 10000375941)) (node (lf 4362412049) (lf 8855256902879259574312) (lf 4362412049) (lf 4362412049)) (node (lf 7852499029) (lf 9298113886230101524552) (lf 7852499029) (lf 7852499029)) (node (lf 9150697582724241866934) (lf 101162317971464) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12013723795) (lf 123155771523088) (lf 12013723795) (lf 12013723795)) (node (lf 12416639145) (lf 7379535394676855488558) (lf 12416639145) (lf 12416639145)) (node (lf 68725718605853) (lf 134148203995144) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 7748479264659274694668) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280084) (lf 116553870213136) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118210990497927) (lf 1135009369000722484) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 105014501408806) (lf 15638257831) (lf 15638257831)) (node (lf 3522869) (lf 9002920916466635718676) (lf 3522869) (lf 3522869))) (node (node (lf 30239724216359) (lf 85766202359836) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912858300615) (lf 1080966172667019322) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911055) (lf 122609640243282) (lf 16040911055) (lf 16040911055)) (node (lf 3342691) (lf 936846586276347954) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1138699) (lf 117660831105088) (lf 111057922883658) (lf 1138699)) (node (lf 133053390700723) (lf 7600959370658021179432) (lf 133053390700723) (lf 133053390700723)) (node (lf 47834326425623) (lf 8043744299713359953998) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905708437736) (lf 936859778536783880) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14295408787) (lf 1116985074618007568) (lf 14295408787) (lf 14295408787)) (node (lf 7010609527555859234970) (lf 7600959373956556062766) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1008927827197329564) (lf 1004406080392364044) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8657969217) (lf 9002920912068589207564) (lf 8657969217) (lf 8657969217))) (node (node (lf 121508719730837) (lf 963883575726948368) (lf 121508719730837) (lf 121508719730837)) (node (lf 48933166964745) (lf 954876376337989684) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807751488355205487591464) (lf 846774592856358962) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3473729) (lf 8560090982201348735014) (lf 3473729) (lf 3473729))) (node (node (lf 1035927981128999046) (lf 900805692213428252) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7583965263) (lf 9298239979323086733370) (lf 7583965263) (lf 7583965263)) (node (lf 1990771) (lf 127550597431391) (lf 1990771) (lf 1990771)) (node (lf 3252619) (lf 846777892263657528) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1946296333) (lf 123159128334414) (lf 120953527566424) (lf 1946296333)) (node (lf 93091568025198314593337364) (lf 1008926174573445160) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526426865737) (lf 1008926177660452950) (lf 66526426865737) (lf 66526426865737)) (node (lf 16846315707) (lf 1099005860212703240) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429905047) (lf 102258474123280) (lf 14429905047) (lf 14429905047)) (node (lf 11658900736126696718364) (lf 1008922876441165870) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1013431976714698912) (lf 1044957718492545036) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375377) (lf 1044912086612508684) (lf 3375377) (lf 3375377))) (node (node (lf 778263) (lf 1135024762163740688) (lf 778263) (lf 778263)) (node (lf 15570903238) (lf 1117024657037197364) (lf 15570903238) (lf 15570903238)) (node (lf 136904835670185) (lf 1004423675799896124) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457357) (lf 936839989206581286) (lf 3457357) (lf 3457357))) (node (node (lf 127555698237606) (lf 1008922875233206300) (lf 127555698237606) (lf 127555698237606)) (node (lf 1728595) (lf 1135020364117164096) (lf 1728595) (lf 1728595)) (node (lf 68727597867061) (lf 747678904554258440) (lf 68727597867061) (lf 68727597867061)) (node (lf 3359103) (lf 9002956965054864048184) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138823) (lf 981891931620196380) (lf 9002947960054632546364) (lf 1138823)) (node (lf 131403384971431) (lf 9297942731852075089960) (lf 131403384971431) (lf 131403384971431)) (node (lf 5973385299) (lf 1135039055815114816) (lf 5973385299) (lf 5973385299)) (node (lf 8121147479) (lf 93465736462344) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214731785) (lf 136354475827320) (lf 2214731785) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 1135002771930906670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 103360468844552) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105000128700) (lf 7305739392490930634764) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 14698111123) (lf 1116992771199516688) (lf 14698111123) (lf 14698111123)) (node (lf 696393) (lf 963870381587218484) (lf 696393) (lf 696393)) (node (lf 7852630117) (lf 105013293449236) (lf 7852630117) (lf 7852630117)) (node (lf 3162411) (lf 7674692292762348781588) (lf 3162411) (lf 3162411))) (node (node (lf 4362346513) (lf 9297915703657241051164) (lf 4362346513) (lf 4362346513)) (node (lf 893009) (lf 1008923976489680950) (lf 893009) (lf 893009)) (node (lf 1957999) (lf 122609103372362) (lf 1957999) (lf 1957999)) (node (lf 3342681) (lf 7305757427780161077298) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4764803079) (lf 15033983028) (lf 8560226107782356140102) (lf 4764803079)) (node (lf 1369155862459121680) (lf 7822257249148155150376) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 121510330785941) (lf 9298122893429356281928) (lf 121510330785941) (lf 121510330785941)) (node (lf 66528306077753) (lf 936852081955274760) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161436819) (lf 783718697226534928) (lf 14161436819) (lf 14161436819)) (node (lf 136351858475176) (lf 8855274920576303972398) (lf 136351858475176) (lf 136351858475176)) (node (lf 8389369885) (lf 860278797688422412) (lf 8389369885) (lf 8389369885)) (node (lf 2056383) (lf 846753703007846412) (lf 2056383) (lf 2056383))) (node (node (lf 86322065875085) (lf 131948912050192) (lf 86322065875085) (lf 86322065875085)) (node (lf 7896134315035445444742) (lf 117653516058676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781927) (lf 860288695306485802) (lf 16577781927) (lf 16577781927)) (node (lf 3506487) (lf 8117513229723985657876) (lf 3506487) (lf 3506487))) (node (node (lf 88859811084653856798556166) (lf 1080949679992504348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858267791) (lf 1008916280176607290) (lf 114912858267791) (lf 114912858267791)) (node (lf 1974385) (lf 120952655151192) (lf 1974385) (lf 1974385)) (node (lf 3195245) (lf 97863783350322) (lf 3195245) (lf 3195245)))) (node (node (node (lf 10403029131) (lf 131954482479168) (lf 1098989367538319434) (lf 10403029131)) (node (lf 33538930286643) (lf 1008916278968647720) (lf 33538930286643) (lf 33538930286643)) (node (lf 103367511432038389123694614) (lf 1117015866715603022) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905574121656) (lf 114355115524104) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 14295408773) (lf 837765192095219728) (lf 14295408773) (lf 14295408773)) (node (lf 9224227823600260169882) (lf 1008916279371300910) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232471708) (lf 909804096918732812) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3260675) (lf 8560226075896518934540) (lf 3260675) (lf 3260675))) (node (node (lf 8117414157133615939732) (lf 1117005965339246608) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 5436416009) (lf 981901273039798324) (lf 5436416009) (lf 5436416009)) (node (lf 132506789404841) (lf 1044932977064927282) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178821) (lf 9002839861568947552294) (lf 3178821) (lf 3178821))) (node (node (lf 2751782921) (lf 981870486714056732) (lf 2751782921) (lf 2751782921)) (node (lf 7583965257) (lf 963880277192015936) (lf 7583965257) (lf 7583965257)) (node (lf 16577896691) (lf 134148204101727) (lf 16577896691) (lf 16577896691)) (node (lf 3449251) (lf 8560181064089500958776) (lf 3449251) (lf 3449251)))) (node (node (node (lf 85771370446980) (lf 981901280086278228) (lf 134148204101720) (lf 85771370446980)) (node (lf 1499191) (lf 1117015864165466152) (lf 1499191) (lf 1499191)) (node (lf 1549304248486510664) (lf 1080987070501879898) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 9298289549712696230074) (lf 7674512144379207122956) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10738647188) (lf 116553870114832) (lf 10738647188) (lf 10738647188)) (node (lf 16980091037) (lf 1008923975952810030) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 1098983321835044876) (lf 876647) (lf 876647)) (node (lf 3227925) (lf 747678907909849108) (lf 3227925) (lf 3227925))) (node (node (lf 1319055) (lf 1135026961187029008) (lf 1319055) (lf 1319055)) (node (lf 129207314800843) (lf 9150422830154240180278) (lf 129207314800843) (lf 129207314800843)) (node (lf 9150634525732254580904) (lf 122608163848252) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440975) (lf 1044926380263669798) (lf 3440975) (lf 3440975))) (node (node (lf 10994736881380117200906) (lf 1008926173768138780) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12470512451469814947858) (lf 1080980466318344256) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 112434528969722038816768052) (lf 81369766199304) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3473791) (lf 1098979471933505592) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597587) (lf 107213658521640) (lf 1044938474623008828) (lf 1597587)) (node (lf 1071961176664260750) (lf 954855485616848936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852433491) (lf 8043708267617806041160) (lf 7852433491) (lf 7852433491)) (node (lf 16712130791) (lf 97862440861704) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 783712100156669968) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136309) (lf 7600878309163263246382) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 115455096930312) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056891) (lf 828739303156154380) (lf 1056891) (lf 1056891))) (node (node (lf 8043618171440365453450) (lf 927843783054671888) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027736550504854519879) (lf 1116992771199516724) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 1908965) (lf 1004406082137194534) (lf 1908965) (lf 1908965)) (node (lf 3211569) (lf 846758101054357524) (lf 3211569) (lf 3211569))) (node (node (lf 319523) (lf 7379481341585722294300) (lf 319523) (lf 319523)) (node (lf 892941) (lf 9150666024534118629430) (lf 892941) (lf 892941)) (node (lf 7449927759) (lf 990906273606893648) (lf 7449927759) (lf 7449927759)) (node (lf 3473755) (lf 846774592386596914) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11208417415) (lf 1080971125167358006) (lf 9003056051943247773766) (lf 11208417415)) (node (lf 63225610018867) (lf 900812289283194920) (lf 63225610018867) (lf 63225610018867)) (node (lf 120960574963860) (lf 1080987069293920328) (lf 120960574963860) (lf 120960574963860)) (node (lf 113643749955258445950812216) (lf 103361341259784) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29139004465157) (lf 92363272028176) (lf 29139004465157) (lf 29139004465157)) (node (lf 94902964506261946789871642) (lf 927837185984954414) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103053766869) (lf 1004396184787566604) (lf 139103053766869) (lf 139103053766869)) (node (lf 1958111) (lf 8560181039900245147660) (lf 1958111) (lf 1958111))) (node (node (lf 121508719730843) (lf 954873077803057168) (lf 121508719730843) (lf 121508719730843)) (node (lf 1646665) (lf 136347495432244) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 93464864423978) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440955) (lf 81371108933652) (lf 3440955) (lf 3440955))) (node (node (lf 127005338443943) (lf 7896026204447548293148) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532684431) (lf 8855392020763685584954) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584161873) (lf 14966161496) (lf 7584161873) (lf 7584161873)) (node (lf 3408241) (lf 9003056040948131495986) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13624270987) (lf 963880284506996808) (lf 1044949470007853136) (lf 13624270987)) (node (lf 64325524299827) (lf 8043708250025619996712) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553951430) (lf 9150548947436481200212) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615707) (lf 115455969345544) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237139) (lf 954858784151683088) (lf 1237139) (lf 1237139)) (node (lf 68723839311931) (lf 7822347324439237607470) (lf 68723839311931) (lf 68723839311931)) (node (lf 778319) (lf 1004418175020449804) (lf 778319) (lf 778319)) (node (lf 3178761) (lf 945832894810177548) (lf 3178761) (lf 3178761))) (node (node (lf 270363) (lf 123159530078224) (lf 270363) (lf 270363)) (node (lf 57730333810761) (lf 123159664312372) (lf 57730333810761) (lf 57730333810761)) (node (lf 136905372803301) (lf 860290895269298232) (lf 136905372803301) (lf 136905372803301)) (node (lf 3293509) (lf 846767996659007526) (lf 3293509) (lf 3293509))) (node (node (lf 57727112241161) (lf 1134992876326354972) (lf 57727112241161) (lf 57727112241161)) (node (lf 132505178595529) (lf 1117002666804314176) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577880275) (lf 846753699786227720) (lf 16577880275) (lf 16577880275)) (node (lf 3187075) (lf 8117477220718175928376) (lf 3187075) (lf 3187075)))) (node (node (node (lf 5301985295) (lf 1135023667417153620) (lf 5301985295) (lf 5301985295)) (node (lf 93696104730989123407855638) (lf 9298275998224501112872) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626072694859) (lf 1135039062526099568) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329235005) (lf 9002677717688710758412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12349341844) (lf 131948911951888) (lf 12349341844) (lf 12349341844)) (node (lf 516151) (lf 1008926174976098350) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 860288693830090772) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 765693306419363860) (lf 3375389) (lf 3375389))) (node (node (lf 1269903) (lf 1117024657037197328) (lf 1269903) (lf 1269903)) (node (lf 1053962173398212802) (lf 963870381587300406) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7315742795) (lf 990900776048754758) (lf 7315742795) (lf 7315742795)) (node (lf 3162451) (lf 9002812842170206535722) (lf 3162451) (lf 3162451))) (node (node (lf 12550758539) (lf 9298275991627431346204) (lf 12550758539) (lf 12550758539)) (node (lf 133605092925651) (lf 123159664312384) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104664576213) (lf 828753594659684360) (lf 139104664576213) (lf 139104664576213)) (node (lf 107214061027344) (lf 7674737350748855124028) (lf 107214061027344) (lf 107214061027344)))))) (node (node (node (node (node (lf 155655) (lf 117660831105040) (lf 909830484728037436) (lf 155655)) (node (lf 1548459) (lf 7600842277067709333544) (lf 1548459) (lf 1548459)) (node (lf 133605361344659) (lf 1080983764853276736) (lf 133605361344659) (lf 133605361344659)) (node (lf 9298276040563618513108) (lf 91265370996744) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13892968591) (lf 1117010368419266646) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669491) (lf 927837185984856110) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 105012755791880) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852565098911132447113276) (lf 7674611223571009454092) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6107144219) (lf 900819985864507408) (lf 6107144219) (lf 6107144219)) (node (lf 4362575929) (lf 1135030263077634094) (lf 4362575929) (lf 4362575929)) (node (lf 1990891) (lf 936830092729516052) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 9002812830075578630164) (lf 3522845) (lf 3522845))) (node (node (lf 1826967) (lf 756690503600504860) (lf 1826967) (lf 1826967)) (node (lf 663627) (lf 1135007169977516086) (lf 663627) (lf 663627)) (node (lf 16846250187) (lf 111063492919370) (lf 16846250187) (lf 16846250187)) (node (lf 3408215) (lf 93465736839210) (lf 3408215) (lf 3408215)))) (node (node (node (lf 73733) (lf 900815587817930787) (lf 9003002003250161090620) (lf 73733)) (node (lf 4362461201) (lf 819747495453573160) (lf 4362461201) (lf 4362461201)) (node (lf 7852466261) (lf 1008922878185996360) (lf 7852466261) (lf 7852466261)) (node (lf 16577781975) (lf 936849882931986440) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 900805692213133328) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023605) (lf 9150404811357684154414) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398294557) (lf 12818677768) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007711) (lf 7305757406889440149516) (lf 1007711) (lf 1007711))) (node (node (lf 51131384569869) (lf 1135009369000722448) (lf 51131384569869) (lf 51131384569869)) (node (lf 127007486189767) (lf 123157785034804) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040927463) (lf 990883183862710310) (lf 16040927463) (lf 16040927463)) (node (lf 3391797) (lf 7748542319452104507412) (lf 3391797) (lf 3391797))) (node (node (lf 1876101) (lf 9150368772665060474908) (lf 1876101) (lf 1876101)) (node (lf 100948774286038799349235726) (lf 963872580610555962) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175194287) (lf 990907373118521426) (lf 16175194287) (lf 16175194287)) (node (lf 3162467) (lf 891810590002561074) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9740205138888510980100) (lf 109964249595968) (lf 945866979670638666) (lf 9740205138888510980100)) (node (lf 133602945163411) (lf 1080956277062369320) (lf 133602945163411) (lf 133602945163411)) (node (lf 65426915254355) (lf 7896161339924160348238) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775554745) (lf 1044943972181000200) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 83418980840616371454885892) (lf 981877083783626768) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001394393267) (lf 1080959575597252654) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218653) (lf 1004403881369075724) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067521) (lf 8117477196528920117260) (lf 8658067521) (lf 8658067521))) (node (node (lf 121508719763613) (lf 1117002666804314128) (lf 121508719763613) (lf 121508719763613)) (node (lf 48933703852103) (lf 1080973869248479284) (lf 48933703852103) (lf 48933703852103)) (node (lf 108807751488355205487820872) (lf 122606955888682) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375425) (lf 1098959680724369428) (lf 3375425) (lf 3375425))) (node (node (lf 819750800968704134) (lf 8855274910680699322396) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8781650092016033906830) (lf 8855419042361449857082) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175186128) (lf 1098999263142862940) (lf 16175186128) (lf 16175186128)) (node (lf 3178869) (lf 7748479288848530505784) (lf 3178869) (lf 3178869)))) (node (node (node (lf 1155085) (lf 1135017070347386952) (lf 9003002015344788996178) (lf 1155085)) (node (lf 64325524299797) (lf 9298113868637915480104) (lf 64325524299797) (lf 64325524299797)) (node (lf 48934106603593) (lf 1135030265627770964) (lf 48934106603593) (lf 48934106603593)) (node (lf 16980599003) (lf 1044956066809085960) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 1116988373152940048) (lf 14429642899) (lf 14429642899)) (node (lf 68723839311925) (lf 9298086850338686091310) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890896033) (lf 1004423672578670604) (lf 123709890896033) (lf 123709890896033)) (node (lf 3178765) (lf 1098955282677694476) (lf 3178765) (lf 3178765))) (node (node (lf 221199) (lf 123159664312336) (lf 221199) (lf 221199)) (node (lf 128107132035271) (lf 131956428636212) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803273) (lf 1098983324787834936) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342663) (lf 909818391442309158) (lf 3342663) (lf 3342663))) (node (node (lf 15637749927) (lf 9298059818845317169180) (lf 15637749927) (lf 15637749927)) (node (lf 131956429430990) (lf 123159127375936) (lf 131956429430990) (lf 131956429430990)) (node (lf 9224480056519836713138) (lf 1044912086343319560) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3441021) (lf 936849884811231288) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1138821) (lf 900827138327379996) (lf 9002920938456868274236) (lf 1138821)) (node (lf 12617859212) (lf 1008901985317273640) (lf 12617859212) (lf 12617859212)) (node (lf 8929206032956583854226) (lf 136354475212864) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135041812513980628) (lf 1098969576328445960) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 44531361882121) (lf 1117012567442522202) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 123156979679278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139083) (lf 105015306240008) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067049149) (lf 801717706734059532) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 12550643867) (lf 981884780365135888) (lf 12550643867) (lf 12550643867)) (node (lf 1630403) (lf 100059853537332) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1004423673115541524) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 9002839851673342902292) (lf 3522847) (lf 3522847))) (node (node (lf 1318945) (lf 1008898685977034780) (lf 1318945) (lf 1318945)) (node (lf 7315628107) (lf 1008919578443104310) (lf 7315628107) (lf 7315628107)) (node (lf 7584194661) (lf 1044957722653294666) (lf 7584194661) (lf 7584194661)) (node (lf 3178841) (lf 7674674294856513683506) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1155205) (lf 1080971124630487086) (lf 909835982286176326) (lf 1155205)) (node (lf 7583834153) (lf 9150404808059149271080) (lf 7583834153) (lf 7583834153)) (node (lf 6241820693) (lf 8043744296414825070664) (lf 6241820693) (lf 6241820693)) (node (lf 2039929) (lf 1098979471933243400) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 1080949679992307728) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297257) (lf 7600896323561772761134) (lf 136901614297257) (lf 136901614297257)) (node (lf 8389369941) (lf 860268902083624972) (lf 8389369941) (lf 8389369941)) (node (lf 2056439) (lf 846753701665669132) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280076) (lf 117653516058640) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127007083520135) (lf 109955995140148) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040911047) (lf 91266713640998) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 8560226080294565445652) (lf 3359031) (lf 3359031))) (node (node (lf 30239724199943) (lf 900805692213329948) (lf 30239724199943) (lf 30239724199943)) (node (lf 131405666967755) (lf 1116994970222854202) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040911023) (lf 1098993770618060882) (lf 16040911023) (lf 16040911023)) (node (lf 3178857) (lf 9002947954557074407474) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2885787659) (lf 119859854393408) (lf 1098989367538155594) (lf 2885787659)) (node (lf 133053122240658) (lf 7822320299542938452008) (lf 133053122240658) (lf 133053122240658)) (node (lf 103367511432038939215151174) (lf 1008923978100293710) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1121531563521933496) (lf 111056580591624) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 117108525670547) (lf 1134999473395925008) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224227824150620029098) (lf 7822320302841473335342) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9298167940976811344028) (lf 891789698409218060) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3162371) (lf 7748569336651822268428) (lf 3162371) (lf 3162371))) (node (node (lf 121508719730829) (lf 981897974504865808) (lf 121508719730829) (lf 121508719730829)) (node (lf 57729259986953) (lf 123159127375924) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205353373736) (lf 97862910935090) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3506497) (lf 9002812839971183280166) (lf 3506497) (lf 3506497))) (node (node (lf 1035927981531652230) (lf 927827290380304412) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465169) (lf 9298276008120105762874) (lf 5436465169) (lf 5436465169)) (node (lf 7852679251) (lf 127558314983528) (lf 7852679251) (lf 7852679251)) (node (lf 3375481) (lf 9002857885863061717048) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9887580933094851559428) (lf 1080977173353726030) (lf 1098999263142838360) (lf 9887580933094851559428)) (node (lf 11363716797751741530132) (lf 8855419032465845207080) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12691900403601495457864) (lf 1080987070233444438) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16846250203) (lf 134148204101640) (lf 16846250203) (lf 16846250203))) (node (node (lf 12416376981) (lf 4295393296) (lf 12416376981) (lf 12416376981)) (node (lf 12685107357) (lf 8855392014166615818286) (lf 12685107357) (lf 12685107357)) (node (lf 123709957996704) (lf 105012756578316) (lf 123709957996704) (lf 123709957996704)) (node (lf 3457297) (lf 9003056020057410568204) (lf 3457297) (lf 3457297))) (node (node (lf 86441664369572614215221262) (lf 123159932780560) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15570960585) (lf 1135039055815114804) (lf 15570960585) (lf 15570960585)) (node (lf 9150666052579048063176) (lf 1044940129527726140) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490125) (lf 91266713583654) (lf 3490125) (lf 3490125))) (node (node (lf 1400875) (lf 8855392004271011168284) (lf 1400875) (lf 1400875)) (node (lf 50033618231379) (lf 963886874261880896) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305913909) (lf 801722100888010760) (lf 66528305913909) (lf 66528305913909)) (node (lf 3383707) (lf 990893079266000952) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 123155771580444) (lf 8560235109484052758588) (lf 1204359)) (node (lf 131403384938639) (lf 819747494782468136) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610195) (lf 1135043453861691456) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147447) (lf 846774590507466760) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 138553499082876) (lf 5435957257) (lf 5435957257)) (node (lf 1515577) (lf 6863008546213539004462) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 108858027065352) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139548161054572732) (lf 7453313345080875483148) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12550627467) (lf 1135007169977434128) (lf 12550627467) (lf 12550627467)) (node (lf 1459221260487163908) (lf 981884780365135924) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 893029) (lf 81371108990996) (lf 893029) (lf 893029)) (node (lf 3195179) (lf 846758099712180244) (lf 3195179) (lf 3195179))) (node (node (lf 1319069) (lf 6715398554930970476572) (lf 1319069) (lf 1319069)) (node (lf 663565) (lf 9150548930943806783542) (lf 663565) (lf 663565)) (node (lf 7584211023) (lf 1098989367538212938) (lf 7584211023) (lf 7584211023)) (node (lf 3359067) (lf 7453331380370105925682) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4765048839) (lf 136352529055796) (lf 1044943972181147718) (lf 4765048839)) (node (lf 1466419) (lf 1008908582387138600) (lf 1466419) (lf 1466419)) (node (lf 134704470319253) (lf 1008926176720928840) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528305946681) (lf 103359999082504) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 7748434236364146507923) (lf 92362466721808) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 9150422825756193669166) (lf 1531963) (lf 1531963)) (node (lf 123709890978005) (lf 747674510333100044) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023663) (lf 9002857861673805905932) (lf 2023663) (lf 2023663))) (node (node (lf 103914386186389) (lf 136347495432208) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486430125394151096454) (lf 119852807749684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 860290894329774122) (lf 15503777959) (lf 15503777959)) (node (lf 3522871) (lf 945837292856688660) (lf 3522871) (lf 3522871))) (node (node (lf 88859811120682653817520134) (lf 1116978477548339228) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131405666967695) (lf 8855337977568157040698) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722695761) (lf 127550328922200) (lf 62129722695761) (lf 62129722695761)) (node (lf 3244397) (lf 1098976173398622258) (lf 3244397) (lf 3244397)))) (node (node (node (lf 11476770955) (lf 138551552344128) (lf 1044949469739286608) (lf 11476770955)) (node (lf 31339638579221) (lf 8855337967672552390696) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116164807) (lf 1135030265225117774) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 1044949469739221000) (lf 2056315) (lf 2056315))) (node (node (lf 954848892909928580) (lf 95661806960656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548349) (lf 8855337970971087274030) (lf 1548349) (lf 1548349)) (node (lf 1826911) (lf 1004413776973873164) (lf 1826911) (lf 1826911)) (node (lf 3285391) (lf 936825695555420172) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615939724) (lf 1135020364117164048) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7047159881) (lf 1080980466318344244) (lf 7047159881) (lf 7047159881)) (node (lf 136904835915977) (lf 105015306715186) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195205) (lf 7305757421183091310630) (lf 3195205) (lf 3195205))) (node (node (lf 7046766631) (lf 123155771818012) (lf 7046766631) (lf 7046766631)) (node (lf 5436416017) (lf 981894675969933376) (lf 5436416017) (lf 5436416017)) (node (lf 16846332147) (lf 134155384815724) (lf 16846332147) (lf 16846332147)) (node (lf 3473785) (lf 9002902921859335503928) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1171471) (lf 123159530987604) (lf 1044956067077619804) (lf 1171471)) (node (lf 31339772796967) (lf 1135030262674980904) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248486494280) (lf 1117015867520909402) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 2072701) (lf 666609716570521612) (lf 2072701) (lf 2072701))) (node (node (lf 101165808402580) (lf 117653515960336) (lf 101165808402580) (lf 101165808402580)) (node (lf 138551150198940) (lf 8855401021365870575662) (lf 138551150198940) (lf 138551150198940)) (node (lf 942187) (lf 1098955282677751820) (lf 942187) (lf 942187)) (node (lf 3277077) (lf 8560036929110215540756) (lf 3277077) (lf 3277077))) (node (node (lf 1564833) (lf 131956428636176) (lf 1564833) (lf 1564833)) (node (lf 120410416439435) (lf 900819985864589366) (lf 120410416439435) (lf 120410416439435)) (node (lf 9150666052579047833768) (lf 1098983325056270396) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3457359) (lf 9003056034351061729318) (lf 3457359) (lf 3457359))) (node (node (lf 12550791339) (lf 1080987066341130268) (lf 12550791339) (lf 12550791339)) (node (lf 12470512453668838203410) (lf 1117009263874179136) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 112434676543674628493180980) (lf 1044916484389896200) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3506559) (lf 990893080339775544) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 873778601320824964) (lf 954870334661230632) (lf 103361341489212) (lf 873778601320824964)) (node (lf 1071961176664227982) (lf 123156577026088) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704933397) (lf 1008919579651063880) (lf 5704933397) (lf 5704933397)) (node (lf 16712130775) (lf 97863783038984) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570207763) (lf 85765396856848) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558569) (lf 7822239238048180518958) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956382669815962) (lf 6376062984) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 8117396131735627300876) (lf 1056887) (lf 1056887))) (node (node (lf 1286173) (lf 963872580610506768) (lf 1286173) (lf 1286173)) (node (lf 12027664488512367419398) (lf 1135007169977434164) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 2007269) (lf 909832139229970470) (lf 2007269) (lf 2007269)) (node (lf 3162419) (lf 9002857866071852417044) (lf 3162419) (lf 3162419))) (node (node (lf 352291) (lf 7822203199355556839452) (lf 352291) (lf 352291)) (node (lf 12249124504285802479628) (lf 9298276005921082507318) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7449731119) (lf 1044949469739343952) (lf 7449731119) (lf 7449731119)) (node (lf 3490139) (lf 8560136024794692288562) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355901063) (lf 107214866481210) (lf 7748569370736682729546) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 954855485616947240) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134154714497172) (lf 1117015866312949832) (lf 134154714497172) (lf 134154714497172)) (node (lf 113643491687329514818043960) (lf 1098981670956531720) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 46732801187861) (lf 900812289282998288) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665770) (lf 954858784151830574) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733455517) (lf 860285394758287372) (lf 121510733455517) (lf 121510733455517)) (node (lf 1958079) (lf 891789699281633292) (lf 1958079) (lf 1958079))) (node (node (lf 88521223348365) (lf 963880277192015888) (lf 88521223348365) (lf 88521223348365)) (node (lf 5436416071) (lf 138546787123252) (lf 5436416071) (lf 5436416071)) (node (lf 66527500738633) (lf 1004423674591936554) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506491) (lf 1098959680724205588) (lf 3506491) (lf 3506491))) (node (node (lf 100616656707719) (lf 837755296893321244) (lf 100616656707719) (lf 100616656707719)) (node (lf 8781650092566125297862) (lf 9298113878533520130106) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225898279995991999184976) (lf 134148203995224) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3441009) (lf 1098976173398786098) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11476885643) (lf 981894683016511560) (lf 1098992666073202768) (lf 11476885643)) (node (lf 64324987412501) (lf 8855364989270316662824) (lf 64324987412501) (lf 64324987412501)) (node (lf 999917328870719638) (lf 1008926177526235220) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615675) (lf 1098993765584617480) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237127) (lf 963865983540641808) (lf 1237127) (lf 1237127)) (node (lf 33539064504349) (lf 7896134300734210031662) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843423) (lf 105012756414476) (lf 1843423) (lf 1843423)) (node (lf 3211529) (lf 9002956940865608237068) (lf 3211529) (lf 3211529))) (node (node (lf 270359) (lf 1080980466318344208) (lf 270359) (lf 270359)) (node (lf 48933703852041) (lf 1080981565829988404) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789388489) (lf 909828286174543928) (lf 132506789388489) (lf 132506789388489)) (node (lf 3342661) (lf 9002857875967457067046) (lf 3342661) (lf 3342661))) (node (node (lf 3825541129) (lf 7822320292945868685340) (lf 3825541129) (lf 3825541129)) (node (lf 132506252353743) (lf 1135017065582231616) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577880243) (lf 909804095508938760) (lf 16577880243) (lf 16577880243)) (node (lf 3219847) (lf 909828287046959160) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11745222795) (lf 981902379597906006) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 819750793317351470) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 50033349713947) (lf 9298276037806919712880) (lf 50033349713947) (lf 50033349713947)) (node (lf 68726792364093) (lf 6936723446222775697420) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269787) (lf 136347495333904) (lf 1269787) (lf 1269787)) (node (lf 516143) (lf 8855419035764380090414) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 860290892853379092) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 765693307761541140) (lf 3391773) (lf 3391773))) (node (node (lf 1564827) (lf 1135039055815114768) (lf 1564827) (lf 1564827)) (node (lf 981897982089117834) (lf 981884780365217846) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315742763) (lf 108858899685446) (lf 7315742763) (lf 7315742763)) (node (lf 3195219) (lf 828755795830571050) (lf 3195219) (lf 3195219))) (node (node (lf 15772115115) (lf 783718697629237288) (lf 15772115115) (lf 15772115115)) (node (lf 133605361361107) (lf 1080981565829988416) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028069) (lf 846767993437601800) (lf 139104933028069) (lf 139104933028069)) (node (lf 13086654480) (lf 891816086218522684) (lf 13086654480) (lf 13086654480)))))))
set_option maxRecDepth 524288 in
private def p32074 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46f447f51bf8a36182288bc09d047e445c06351bd89de08c45b651bb815602948989106a37300ac18b51b7a2f2031a37cc7a30df203128dac51b0ae246ce2828608a363038c07a51af8e6a1e2e3d2878a8e671f5439951ad8b4e17128d5c1f7059946a607082b501f1469e0cb80f4a34b043c0a851a3824237a28d0c1c70392003427d81a8a2f702748bd519fa2461f2a8cec039232a072a8cdc5350a5a193a8ccc19b01f5085e36082170319465e020853706754656041807f003d464e181862101c20a428c8c4c309d53cce213841d08623cca206c3130819463e0c982db020a04b2383c7530e0d4636084866107de12128c5c669059d46262348bfca30f11a453451858a5a15d28c1c5a30b42142a146c30301c20a323e9c7d50fa546065fa8bff07de301a8bfc52d0ae13b361c5839d1d9945f67a1841f20cd45ee01580c522f31bec18b440d8bca10328bbc313087d45d6086807102a145ce0cd80f6881b02d42065171a1be457c285516f86da0dbc1d6833aa2db0c442c5850aa2cf137c8b342d186020b428b5c17122d305ec0795167833613aa8b2c57f009e13e40f987ad0e371d1438d5163832e05ec0aa51618156103a8afc5350a621b028aec1f7059d08fe0d0823ea2b708ac5645159862602ac20651578cd20b428aac3130819454e0708292a2a314b40e442d386020b4a8a7c3010cd20b4a8a6c10f02ad452e36185ed0d05087e182821ea293144c2a55147843645162d785ab0a1511ce2228472a287067c02781f489df0f84277514186de0db41d9833aa06f0d6c1a290369d8f3b1c8a0838b1dd545061c48ec6a27f0d6c89ec513062d3b1e76583991d8d44ee56c8bdd044e251a89cc093012e376a89bc6af0ca53a0e0f081d51d0544d670681d71cd544ce3628682a263038c230512f8602175c2ed82d4a25b05c40bd80f4a2570c042eb85db059d01460cf805103e944a630585d908791d763d1875ca24f05c40bd80faa24b147c30451238f461be237dc75f0e8a1bea890c399073637a288fc5030a0a19d284fc537213d447605f812ca2371f8c3f287bca2331b1c186508380e2420c01c801ea22f1c7c3785115a1f61b02889c6490d81444621580c4a21f07e40fd83828e3f1f7438f510d806206a207ec225045e235a07cc0f902e603f2885c0b5082109f617e827ca2131b7c3ab5107861e00ec043833aa20b0a0c84f4247803e03941238290a2070e74768510180b20dfa87fc111021a0dfa37fc7e50dfd43f607180faa1f71994331850aa1f301641c050f7a1ee0e341c58ed6a1ef410c1ce8ec0a1eb161c1be866b0a15393672c838b1c9943ce28d864b0ae143c633384c10d3143be08384868787139404383c2a1db01641c150eb9cb20e746f050e987320e6c76b4ed39da60e7482d50e78cc2042416050e5860219c486fc5a10d81436e26f84c509d5436627083010ce61b02869c5e5016a093a0adc5d50a161874306415982b205c40ad50c984be10c404e80c69fdf149401b83228dbf1f7c36f4fe38b4e171a368c6d10a3a3fc2786c02d00e91ede00a80748ec319a436046d19fe638a401386d107163f6a368c7b71fde147c7fa90db1c520d6c86987550da21d8428084fd070243641c98fe28f6f147c7fa87b721b638a41ad90d30eaa1b443be87610a0213f486f90c91e1a0e0486c8fe3072e3a74871c02d21c3052c03a50dfa1b6140427e83828f6f10c4216841d1e1a3fbc7f580ab0f6d434e286850109fa0c5c216841d21a60e0a86dd0db1fe5433e85587548f6f140427f8413083a433a37bc19701ed1b5e3ad86d70dee03023acc7590f9a1eda86ec67b0bed436e1c5839d1fb6016474e50d987420eb47e9852121af00d419050d586b638a2869cfef09123faa868c62b01da0a42867cfeb0912103a866c5e30ce60942865c62b01da1182864c47909123fac2e7809f07ed431e3dd86f6a18b191436050c38b4a171a860c5a7043d42fe39787ef0f9d42f6333849aa177137c27750a78622429a85cc52d03d20a2614490b7807a073285ac0f1216703bc0c650a78b16018c1c040a5814e02940c64711a14e1c421e1c5b107850876182821ca16313942d883c6a10704d409f8071031a029403a801f026a04fc84150af89ca0f0a856c7130ecb1e8c3b250ab8da21d82854c761214f1f743d7476d8f861db238ac7dd0e291ec6071818c8f031b5c3c046d38da61ec23b1c6d30ec508661828218a14b1f7438846ef8f861bba073c0e701d6007a072c0e901ca007a851c0df01ba007a850c6670222126a84fc04103991846054824e8c17184427f860a945f427c1538299054a28ba84fd09f170a0a6c524509f853a0aa45134ff98b7a16ec7fc509d8152426e2ed824ea133065c80ac0e101f53f16086811107053ebe1c6839d1fbd3e667cc8faf1f1e09747f44faf84c609547d74f999f323f1412c9014a12f05d40be81569d633ac475a839b20493ac61ce83991d6142561a1835b06ae3912843d08710aa2096400822b1049421e843882f044e202a849c0a9003e142412850918452423e11988d4a11b16ec2de9028a113422461e908b87ae0f2c4a8508987aa0f3460f5087845208cc3fe50858072420e01e818ca10308a483fc23311cd41f615680e101f141ee01680d6a0f310542118f349dc33b84772839b20d93b861ce83991dc1) (ReplayFast.packedGroup 6 0x2da608580cf02a92d6618c83aa96931abc34c427984f223fc5b48199167a08cc5b683e109d62d645a4522f83ce4702916c6230d8148561b991fb8b3e0ea25b8c66d05a22d962ef86c096a7043c9164b2b8b120812511c67105a526de0cb80fa906f199c25c869884f32da44db88ff16ca20dc59e921516da08b41138a2315262cac5b884b504f12cae2d3830509be46b42b0855521f61a6434a86c109862c762ea860c84f323fc4db8b69242a2db459e83df16a6089c54985a7045a288c03d84dd00da064413c91fb165509e617482f9020a197c91786fd0dfe1ce436d874905820b0c3e1827903de2c740dc821aa46307dc8fc817d229d48be08282db025d48b60fb922ba3f21ac41695229820a489e32f82c2a3ef127c86982d08f63138c3d84b6596ca2da40cc91f72175489634292238f921d228fbcb65033213ac8fb83e116922d945acc4c5062a2d62910c0d10196007a90fd16b02a548760dc82930306430290dc1a3214548660a680f8a42f1e24229521584662cf2909c0d301f147f61b883a8a2cb0a5c07c4b6591fe2da426f91fd23ee26dc59e819305e22cac8b282d7106e089c54983050b4e3f8c8d685610aaa43ec3609213094212c4255869316b22d942ea850b03f6087410d817d037242f41fd862ca42701b41ef8b53020a04bc37e87970336483c5b29211897213aa907c66106e6121a906c1fb0b19482e072829281e70a5c079520980fa0eaa903c673093d0406080812ca40b127c24e83fb09a9480e0ba818301e5480618d861901b6114a8ffc0e10521472e2cb91caa3fb47dc8b28b3d05ee23fc1138a9323f707dc2d3821b03ce46b2124c66d0226092416a51f983ee08728fbcb6d167a08cc47f51dd8b221b1425a81070cba0dcc34291dd090d47d608d849ca3e71a148f8c7070fd547be0848486a3db05d40c180f4a3d714b40e551e98332131c27651e7833242ea8f2c1110939478e2cb83a8a3c314dc19c51df8cba121a8eec7450fd1476e0cb80d302a5476608d86730939475e35b8462a3ab0b0c0f7821ca3a7131c8e351d1817203d28e7c0e10569473607080f6a39701ec1d451c98cce12728e3c19909d54716083865d07de12128e1c7710dd946f62d3821ca37716c410e5165a2ca0cf447f8a23044608c45498b6d0b4e081c2e2821b0a3a46128d5c7810eb5464632e8484a31b034c07a516f8f921fb28b2cb691692288c0cd91bc8e1b1d74386471b8e361c3a8aec03122a714740d4514782de1eb289fc32508c5446632e87a28b9316942e45111843e43042d78570a21f169c10d50f58e720b02877c0b50bca0942874c00d002e035a86fc7c90d11432618291baa10700b48414217860a085a769c31122dd1fe60cf9164848f0c0c12347f78606454a3fac305228d1fce01291108fdf43a476947e5860246aa3f1c4df23211f7e26c918c8fbb009c89f47d58cca437a3e6c30522b903f611880fc8f870be488c47a58622443a3d1c4d921dd1e7e18890f48ea700ac86441f5833e07d20f9c19f03e509fe17e827e836f06740db41b3833a06ca0dac19d036906c60ce81b085030bf4140427b85fa09ea15fc2fb057d07c60cf81f084830684120430d85f20c32241c4d90905121e26c8486875313741d4448189b21202385c7530e151d463a987508e831d4c3a047378ea61cda396c7530e5905be3d2816e8e0b1e94382476f8f4a1dba3bcc7a50ef11d163d2879e80171d1400546e58e8a1b92391c7450e451b663d186d88f831f0c3e047778f861dda3b4c7c30ed11ca63ea87288f131f543c447c98fca1f8a3ccc7e50f311dae3f2876a8e771f9439d47278fca1c9a3d4c7ef0f511b6e3f786da8f2f1fbc3cb47858fde1e123b8c7ef0ee11ce63f787388e5f1fbc39747bb8f761f223c9c7bb0f251d0e3e687428dd31f3437447918fbe1e4238ec7df0e391e9e3ee87a68d9f1f74367477d8fba1df2356c7f50d591fc63fc86ac8fdb1fc435647ad8fee1ab23d5c7f30d591ea63f686ac89f31ea427c47a78f4e13e2387c7ad09f11c363d584f882df1c340b7470b8e1e05ba384c70b02dd1b6e384816e80171b6c00546d98db2002a36ac6d500151b3e367800a857b0bec15e42c185f60b02161c2fb0585121626c8484889f136c227445189b6114222ac4db08a9114e26d8452874f13741d343ab89ba0eaa83cc42920f1462e180918aa17b138485e44ef89be13ba898c4e32261455e1809156a2c30c4c8b051058a6e4412028c58100a143fe18890fea2030c44880510b8bca442a876c31121d9436e0cc90daa1cf0bec87350f9862243e2860c3052181428626090a084370c1410d43c789ca0f1a24bc4e1092d0e16188838486ff0c441bf437d86220df21e0c4e507810efe27283be878b13941e2428f86060a3a149c30305250a56181829488130c4c20442d586020b52167c301059d0b3618082cc88230c4c208440b8626102a19cc30f06711196271846488c7138c231446189c61182148c30305210cee187833a866f0c3c19b4333861e0cca19ac30f06690e06188838087070c441c1440f8626103a22ec4e308b9117e271845e89d7137c275449f89c2127a24dc4e1093512662708498893b138424e4fc586223f12274c4df09d113b626f84eca32f0c3c8cb51938562464a8e0c51f2219432e27190caa1a30c0c86851bd89be)) (q (ReplayFast.packedGroup 6 0x35ae33384969acf17cc2c885469acb162c1c14d5d8996044426a4d498222127a69dc521069e435a69bc2830399346e141824e9a23038c22f4cff80c2018c1694cfd8c564a8267dc015070133d60fe8117059933be2449160998709dc6614caf8d960c34655c70f0c79324e1c58cee965b09dc6b247cb8146174c1fb424180120902391c22b03691c3e3a887da8e1b0904391870e8beb010c00f423f813a00ac11f442186ce15ba04dd31f233e1c6c0ce830106060c1498c92f71ba6092c12692d10032173428382050136346c67a8daf1a92083420f857f1aee084c2108d6703d632ac3868dd088430c14130932081370c04181824b049a141c1828019040a173404d8dd325ee4c6498f871b0f962cb4210820d0bea32ea210d31925ee374c1818301049a141c182824b003208143e58b2d0b9a026c98f919f0d6a1a546498d3b084234da649c71b0beb084c218802b04ca0c0c1828a7f0bea2a0a596c71b0d6a0c146578cfb041a1a5467f826316591f2e1808303049609342838305003208149688dd325ee4c6438d86b50d7e1f2c6578cfd19f608340f5869519fe34442e2867b042616e458547cb86020c0c125824d0a0e0c1400c82050b9a026c9688dd325ee4c7c8cf87ca965b19ec1098a948f971c6c35a830508622cb410686950f9635ac69d821304ce19ec54a4b2d8e3606746618cbb03d615fc643870d19d11f2e218871b033a1ad434a84211aba34dc0f5857f192635bc386c7dd0a461c32210c43100560c04133867b08422cb459f87cb05b6448a6e9d2f71ba64c6468a8cef08624c946b282650e360c041818305049a141c981820d1a864c8c6b853258e360c04181824d25a2141c0e881eb2606329c6e58d4300661f7429182130eaa42940da532384264c861838a82a63f146418083030a2e34b46e9531d8022006403a531b8b9a093286ec3551969108621085cf21b94c66180830324d54c0e180830526054c5e2908548a62b17648aa53138bb2142a96cc303060a45440f492d8a61f442418b4cb5804e0c5c88480488e3732d498781e525b9160688680f480a3160438d8050a6230c0418188fd124608e4489530f86060c148d0530d8062035a985c23304562afa8bdc43122f54c262838608a60f1764055843722a94b7e18192dea60b00d4025530380ae0812980c58b00c6081297fc5b90a914bf6372804aa5f715fc3d35123a246031a97cc1e522194bde18083031a594bd626e807d02dd4bce8458c1f079e250a978c5370082073a977c5670c994bb61d690a6a5d7148418e52e9891243b28cfc3010606094e05a85e504a517d615080c5233e17d265accb525ad2a4659d8227152134b62ed824c9a4b0b6c5964d1f8566194a65acd2d00620e741cc838b196a349468f92e782964b9602c8074a5c7146c30649b9829641ea4d5c9ad13560b744dc52e1869e148401a8322a2930d0c29091488e4314ac19c46f98d76194211fc23f0df21c8296fd2d505694b760c2817701f54b6e2ec9160a5b306140bb80f6a5af06140bb80f4a5ab1aec32652d38a3e06a2968c3010606093412584ff002206a2967c3df21754b3617387c2a5970bec32f87a8a5934b2459782dd16454b2617082e717414b1e16e80db0c3208e414c827d0f864b163978746a58715a42e24b658bc62d92960c61704720a7413d5255803e465492a52bf80da064409752bd8bfa18148a252bb843a087c0fd81bd0a154ae60bd849ea3f701f48fd52b787ce0dba95ac6b70b89040e08d8673093501ae0358103025d4ace082865f05814ac6178914ea55f18a414a52ad87ca42ea955c61901b609fa954c7330e794a9e25a91f2a54b1cec3f651f385c647ca951c433093d4a860768464a53f185431e529d9d8e0e341ce9050815f02cc057818ca53710042685229947229ec9148990a53341341c68ee4a52f0fec22e4bc78cbe19745e352958602043c0c65293821e0b4a948c5b1010e0f1292ec0db24b94a3e39d8748a4670bcc919528d8cc247ba945c10f22ad4a2614c8914a50f176c3064579820e129c88e45778aee13ec2bc523b821e48ea942c1f705a51e962d88101010e087c3d281bb037a0ce41e3528381b618640b7873504f94a0604181c3043d49fe06680d5003d49f61fd8460a4e749cc08a824aa4bf16c492f527b83060a52939d0d324e6093293cc0d302a949de32e8684a4eb1cfc09652738bc6126a938c23921cd49be75b926d811a38fa933c0db24cd49ae054824aa4d303b4231526789b60bec30c823904fa1cdc3f8526580f601e45725263a32a087a930c3130622126292fc087043d497630c827ca4b703ec07c80d52145485e90b8774a4b31c2c3bd5257a3e204ba39fc7050e7d47ce082865f23e604ba8fec59723f949560fc821c89f31b4c27c52538372086c10c86b703060a4a928c3fb219546ee0fb8101810e46ea05dc0bb0201493e08580cb02a9493635a869896e30c045b8524ba04210c478b52498a660ce2923c745020e19740b784490909491608884bb02ad490e85180fa96db13f4283860c848707f41214b3d825e2a4e382874e91ff065c0a84279967a23fc13c8233044e2db47f18a92a4831ac48fc523f8386090e121801ea47b14742ba523b83ee453a913c105244d48e6085810d003d48de0718462a44f0b8c91352358f321dca919c10f229d) (ReplayFast.packedGroup 6 0x35462c18382848f14241234d478a1e4b42671c42719c511ee289847a8ec30c043b04d3f85fe4bd269cc07d24292d4e1778b529a63042490744a7894e4712379c0e90de534a607092f69a3b169497f4d1985c64aca687c2f1247534160cc924499f3066c87e4cf3886e4b6a270c4e1214133b6027857f03e5339e1ac8429062d338e28c8359062d3376244838299af00c4668c14d01ad333605280d6998f18ac9344cc18a4e14a43604c81897e320265ec61704f932e61778cb383ee4c7a645c05700a60872640c3fb18f531f600c8011028a01d263dc111093531760cb918c979b1adc35885e723052c5e01f8334867f0d5419f8e44962b160c1c24ae38a5e0cda442c6bf0d6e138c07584630f6b00ec0c647a787ae0f544bb46f3837e0a4a36fcbe707a22f6235cc6b906aa1b7a0dac52303691b7e1ad834520691ae635c8e570686390a35cc353067e391a359d1c1221a147496f467f96ca094233ec3990716402233cc4db18e115f616c82db136509b611c826c8a97162c03184c10705151e2d4850a89eb1ac485744cf80c212441c1447f8d621a4a23ec0ff02fa475223dc3432371112e2ec8410882f176c30443a3840e08721c7c7850f9d0c8e28f81e5035100060008316864307dc95841798152035a028c18702f24744028430b8dbe1bca184c0b900a1076e85286dc833b052483d418b8dca1d9a028c0510316346427084e522020e2c682405180a2062c0a584df09c21334028819d031506ce1068694833b10e40a586b309be1384106869509a1062e0288d8119da1ae46598cf30a1e0674668818b19f24ca40d9864d19c618cc2dc83208367062c67c8ced033a334492c8cdd09c61ae43268ce30c66111420b8c5c8317067466881b319e6496466e8c8119da1af40c584e309ae1384272851f0872112c97c8ccd0b8a087c10785b923024c9426783090616089c66b8ae315ee2bfc23f847d07450676679925919ba33b435e818b09c613842729197197206742e2821f0b724604992822715ee2bbc1f78afe833b148c28784130872338c67c93210c664ca40ce87af0f8e359a0cec523033a143c1c741b399da33cc28781870d72331c0d982931972067429181db064633e431a93290a961ebc1c7c7a7030215f465e84cf19ad0c8e92c8cdd09c6138421c844b213a3334660825504ee2c5c58a83ef16250c86290925919ba138c2098ce3264211142a388850f5e42ac3be84f50f4d06ce27284e3232e33446798ced0a42143c92c8cdd191600d41a792d10f5e42ac191844519c506060cf850f25f501466c08ced0d66138c0c084e5071e014433b86930d32147c8e08207041a07449588cbd19e64d0c2bf850f0b7233042c987b30f6a42943698321198e06cc65c919719a2322c290834f25a106ce291821304ee06ca190c50f041a4be465c8c8b19c6148c1b192d080a30e3c6c08ced0d7a1acc0c584df0302014499b8679041a08242e2821d05a60c8423d851f26864be433e8d311aea351c6ad821305722aca33ec1810d660b4c0c586bd043a19f46a88d6d1a7e34a42dc82b904262ad233ec18b0d7a087426f867f1a3a19f469c467999da1af40c584df19ce33cc33c867f19f2333428f820725f2087465e85c5197219f610985b9160511ee6eb8dc90cfe35e2190c3210cf219f4679820d1ae90c866738dc50cf608346b64051871e360467686bd0d6606042e2832100a2339c6e2820d041216e46b682d3182a2f3416c8b6e86431af40c584e118f616e46798209043a4cf4605405189c6138463e85b919e6450c1068209064235d46a38d9508f6067c189910b264e356c2e682b90a26014263ec4df18f911ee6ca847b1b590e3e6878d191b0232cc27084e522020e3c6824dcf844e2ad26c0c39d1b0136f62f78c6a9b0333b42898ced1b9e346499f8dad099e351c6c0914300ce1384272837d0af600a46de8755062e0e6c20e8dc51bae112c1074dbd833e36f299dc01901ad450e27184e50a4614849a24dbd8e2a1e9c8a185d30b9e0adc6ad93431bad360619e933b1b020d2c6de532589c6138499253478a4600cc0ee81b4a64b257c4b883ef12d1112e0a684df09c210e42255259886a4c926d7c6910c1d13de92c83a889eb13dc27a8daea68b34c48cb8d80a64f138c2709326a687176c9a0c0a904a1373e1ce838d1b290c8627084e5220100de01b852506411b563c086d49b1f1e243844ced99da363c1c58dcea67f138c27084e506fe0df400c850708214cf61148b00a28f0b5417b44cf89c21394226c0630b160e12225c691099d0e962ed82508747113422583a50746451a99dc4e309c2139419983350a0600541c253398526093299bc18702f203ea99ac47126671e443ab5331830e05e407a4ced89c213948808ced073a373a997c2f50d314a9633092a524e14cb6083819305ca1b2c186874f0e0a12ac096532b842606d2994c4e309c217342e78cdd264f02ac208532589c61384991c0ab08154526189910a8e47152439180488a97144c27184e5229233448cb8cb90a46152c990c35b19154c7e339811b05a54c0e2788316a3c301048f052ff87ba0f1297bc2ad05254b460f092fea54300dc0da519f8ae615d42d29112a24714b469b50d78e760b026e9c52b066d1bae86386ea87ef031c1fb877d0de1374632686b70b8536be1fa80070645))) (q (q (ReplayFast.packedGroup 6 0xb441024bc1981a0f345f34b758d7e1ac435e8cc1274e13f42d945f5822617d24f8cbfd25562e024e1c2f90326270c09794391ace1bf434e90f516e9270e0838105179126f636582f9178226f44e189e9284627c25e0d439020e04145e0543b97a62fbc5bd921717c111fe302847e9c8b0b9c722543983260b9459e93e8a86f064c963543585ca0b644e45429958a2ff45f3807d285150ce17282d91331271e4e389b505b62ca24e3c2e505b2271a4fdc9fb045250baa18cbdd18022fac90b8b84a85f0b9417389a893f70b9417389faa8271afc35886bd282550b62c18380a85704146b3542997b22f9c90b8b80a84f211c40782e5106150962ed9124a847185c33054218d7e1af4a0fc05500a60632a0ec00d001e0222a0dc0b1058a092a95dc03b066d114e30a831b2576114aa0cc23924b947562358161a42e4f040b091d50f19221635b9237110a13aaa0bcbdd08ce2fdaa0acc0117aa11b45f748858a5e2212a09d15f039d504626e86152799503e2d283e2a81b197c9338bfca817185c9e6540984a20a523d5d3ab0f55501e0c980bf23e15016189843aa8070d6c6f15401a25e18229ffd2a9057947c632e84ad020e47c29fec23925964fee392826aa7f34edc44153f78a8241c29fac4b723ba24c27a2c1050bde02fc1368f4502514fce3059074a7e3170485d53ef8d6e4bba9f6c6b707fa4edc8c153eb8c2e4f029b2c19b09de168c2d286b7246e13ac442d36511094fa60c982e506194f9e2019130a7cb064c17487c30e1e4f0a9f1c3cb1a714f862b593df87c2172a8b7d16f0d054f2628285070b65198626e8d310cc24f229eec49f214e0b528f8c12d23e2452a9e5c65f25964f2a9edc40309c14f66965874681d30a4414780e903954f5e2b585caa71712cc9c553d5839e07b2804c6c90bda1644804863aa7a7041416f911ca7a317f434953cfa1de432a9e6d2cb0cbe0b8c9e5c7e10d05129e26d84a70cba4f263cc87eca78f149c2b852759a320b8c0829274a74f149c2b745ad864a4e9a2a3c5ad0a8d4f161e483aaa7771adc9dd5353a6a61d3a9e1c6c30bd618f279bc3d1242d37266e4900c9e43105479b4df59e420d146fa53c181b63a329dfcff3073a3a729d5c7d3275617a494f53bd8376010a9ddc2b30bf619429d9c2b327654ee69db850a81d7118422e80eb066d4ede189830f08b94ed618985e50a154ece35b93b18ada194a9d5c61901b61ac435b87890e664eaa9d7c661021212129d6c3d100f6485a9d5c45124ba0fb4321c2370bcd0ff61fe91308c7f190c34f863ea7531a4430553a787fa11729d2c19b09dd221635b8333066e44c48d88017110a10d409c80d6a74711ac90b53a18bd61a0a9cfc08903194e763f387e90fa61de431e863b069648229cdc5ef0bda299a9ccc6a322954e5e5e88d3917ad4e566228c2d0bde2d2a9c9cd31246a34e29c8c49f02f611929c7c3cb271b01f490bc0db242d4e2e3419389a3e204b29c3c37320094e069c08af1270b17c413c53838bda17ac50e53818bda17ac544537f8f921dca90bc31b0c32485a9bec2970ca546063029180a6f713048f25361a6c218f2161c69d05854de626c92a4a6ef0f3c5705375954608e455951c3a38602629b9c019002e02229b8c0ed05294dbe06d8450a54b0bf4952536d820e1c2a9b5c18b00914da66f0835b1da91efe2df87bf0c851d963b292a0a6cf05c424d5217a42e0eaa9b2c00d066d4d8e24e8497022a45529b0c7c90fa14d7e3309266a6bb12e424e52bb82d60eaa81bd03725754d6e19285b2a1bf02c40c64fafa1be1d2274bcfaf1d460e2c74b5033868a40ca9acc7af214a4a829abc0ed05254d561a28ebea543149495053538ef20eaa9a8d053071a3bb29a7c0b125654d360c982e90f854d2e3cc8748a69302bc2075347820e495c93b534582ba398c1a08e4882bb0d141ac9038826304c40ae8132a67f17b436287010e0a1f4c3f4914b0d121a8c993533d879242ea994c31908c54c9e2dc863aa64b10d44dc5321a32e441c10c52ff866e020c10c4ff9a5be01042d88ae29fcb241414e88ee9ea73fe47f385b91fc937f67a98e2b03ae37f27a9c1e103aa3d4a97dca2d0532288297bd0ef05294bd608d82d4a5bf01040e552db8e4e1cc28e2c07f23891c460f08523268e1c442a452d1861a1c3c32051818d6246026dec5ed1b794aee84a8e609c97392c1a18e6c8e5b1cb43f852b3858a09427a2c7290e013cbe32f92668b7b3cbc2de85bb1e893cbe79885b91e5d4a0e35b8652a4d31b0c2f6863ca4b342e40c652458ef21f623b2c7130eca3fba91dc3e5242b066c85d520f98ba182a86ec09721b91f5e3e787db0e5e1d4413f815f06191da63b487d69ddf3bbc0468e6ca3ab1d4418651d18d7e1af4127824d058a02b40c651c580ae0862746c31b08a539e67778e7904be3a328c6c3571cc9402680487d6a303130c349517b8b620f9a8a1c4c507cd44d60578410a2171adc32650a183c244d282ac1b91a5140d630b86409eef3ddc0ea8e6c8f7f1f4c3df50098f8216fa754cf7503aa39aa722c5ed054e3f3a6ebc38b1d5137261c68eb49b8b41541c68ef09b5b02b41274d95804e0d6c019934703b601226c0c3af21f135e612f917a8e4700cc3aa875f0eae429437286d30e4535d608580b69adb451495d4d6789b64a0a6adc6b10b8d) (ReplayFast.packedGroup 6 0x456c85d83db20ea4f2489247bd8b2217b42a087bf0b7e0a9c3de88a50f920bac25a8688a9ab0f6c8ad54d3a616533ea678bf4a8171374361940aa9a352bc1138b0aa99f089c577540b8bda502aa66c92d12be08a446e54cb967e0a745c34ba98cba2ea2a64cacb15060b845554a8195020b7454a54c795322de469c8b7ea98b0f242e554c38b9652a60d194a92979530635b91ff0d62083410481b30bb65302a55c07300e2428c35f86bd2955530683e912705a64d02a5fc2ef05a15266a4c893883671ac40d9549b85c22eb29d3d3a70466526aa55d4ab0dee07b400b9082a1bf1adc37991ff0112437c00f54bd8b423604358820d0346069434a869900ea460c02a94470bb2127c26649a793b6089c4d346d1961a089c60b463f83d618fc2b590810da22a44a5e829d054e4e9c9f8947ea97b18fc2b586d1152242040f5947f2332459c07c80dd029626e42618439041a52f4a5a94af0bda0bac7e754bd8466089c7228b0aa977022486f46d18d6e52ec3688fe4a97718fc2b58999210207ac29d859528fe46648b3819b19f203e406e89b9098642eca4784390792185410694bb126a402449c54bb9c8a5262a55c07124421bdaa53c2291139528e1928cc6a92724a41e5892aa903251c1e58954a7e303848cc53ed816a103a5bac3451c5d18fe35b863f0da3079c694463f8c7e2b540cd90bb0b822dd4a49463f8c7e066c9f886d0a75b2aeca538a98a513528c5874a7f950a2a1c54593ad14fd1b4694481eb0a4e42042b78a9129561b4231fd28903d614eca3f85610b8218fca4093eb9fd22ce49bbc29d17013fa61138f8f854e0a8453f4f09844e2d6614c8aa68c7f1694a408f090dbe169459c85950d6e50a49f680e317ce214c5f9918300f617bc7f48b590c7d3c263588195044e2a3ca5d93eb05ae0b9434a86991346052ca3493770bb63c2412d8f8ea97706541138a8f160e0b9ca568aa2a9570a9c14e93a7a9562e0a944d28903364fc47f281eb274d4a267f281eb28fe1704a5d4fe5a5123f9449b5289a5120a9c15088eaa5134a2413c54bb8b4a168487c92f31fb20e2c7f354b9879623caa5bc9cf242e274aa53cabd275a2b025f6cb8715962fb4a538c0295532aa45738adb275a2beaa5ac9d9296708ac4cd54b1845626a49538aaaa95f30541158acaa95b185c15092d0935308aca484913920a26a448954ab84562a629f1c4dd2799258e2f685ef12c5259649f88df129a4f8c4b250bf8c2e2f8c5f6925d217e49a2a51ca83165e2cc4a538b3496b31f642ec877916b211929f5d2d10c2e2a8a81ac6cb294640d40c987d9114e22ac45488a10f164faa9c7c94711ce24544aa938f12d522ce45982e705d2227a459c8b305ca2402a54c01b00e9529e03e8f36a94b185c5505431a4ca5294113943117d60f445ee54a5a4ca2a9c56c8ae51e6e2be2a51c6cb28c21c3c81a44ed82e213b2a50c7b7066d527e4049182905320a41138846a93b1b2c3648934a937089c55249a98452234a4ccd49b11a1265e4cb899913523cbc4d04a91952208cc1158a82a93723f411488ee96eb2dd4a3f549991d208a44bf5497829603d2a46c345207551f61ed921496eb42045ba948d15af51f456b548d8d6e11aca46819b292b48dc1d990ba91c308a484888d311a2237c9af88e0a927420435b8b7522b611ac0cd90bb29170ecc91b948aa9231644565515b9252456c4a2548fa91a522ea4588dea91b5234115822717fd5236560823315ed522e497822912d12b56a3f8561290e522ca468bd9044e2b52a46c46d08d652341138bf327da2ff2a46caf527da2bb2a45c94308da11ac4ae93ed12cd521e4bc9481960a089c607547fa8fe52046068227160552061199486a8ff52044bb515b84522362840d47f2102304c1138b08a10342048ad547fa8fe25f2a44c93511fa4fa4457548784562b1281ac641206a1854486548592a2250c18d8966a85f520c113942f151d520e47d82e5115952064718229126551fe84089368b5b1adc2d685468417434c105547d846608ac55d547b815610eaa3cc3290085517635b8247052251748c1547795aa089c4a147b7801a1edaa3ad31d04a12b5e56b822717b54f4635893d0a7231ac435b9390a8e70d0c98b5471847249d2a37c6c3182151b67e983431fe14ace35f86bd0d6e0a540c690df256551ae16f8ba0a1bf1afc35e80ad21bd51a635882f50d321a54264860ca65f1ac4263932ea8cf07f403254658d621a5434c84c30c191b36366830ca8c7017c72a54618d960c323dfc5410d921efaa2fceaf071a401aa2ec01d04a1516e297833aa8a3404c2dc9010a8831ac434a94410c19513ea2889fb289d51664e38b3b175a0b7c4ec52d18d964b42105c6b104160b4472a4d478a42351aa2bc03d282551264e39448a74f1b449d3545582ba398aa29c35706b238eaa28c9b516760ba45b7544f982a0bac4ec5033a03a0d6c71b4e558b0a081219fc33f2066395282bce5506b6415aa26c52f0665512e00a800d037e03940215449982a27641718baca88f1ac42fe869482c3185c0b042478de6091aa22c6150cc1272e16c82e505ce272aa21d27f01e9510635884bd0d3150fe87a8894971b0a9c5c654178d961b346205415a82a505c235846917a545068a0852f06d950f60c98f44a8472a4c09950f5910211ac4304bc9841e)) (q (ReplayFast.packedGroup 6 0x4e4a55bd46f18224b2c17093fa841718fc02b94db0ede1694a55829700e201cc8518c5d032e22842d090f90d62165410492930416525c34c420ba90e1b2c305820b299e536411381950c2e2b845598b07259a13749ec420b91f624844b182d9201e0e2c81640578416038402b819b2845015e106876f29b6082c35b82ad23fe1ac447085db0d2a015a470c1a52305015ea43863f0ede536c55b8b39182217b44eb82eb28de16945f384dd04160ab435b802f114205c48ff86b10b2a2384a45805705a650945d58fcf205618c49e64ab784160ab435b948723fe2adca6c8227298250947228b06956f521c3b7863f0b96536c35b820b055a47fc47d94bd284a39144bd48a181c20ab4a1090de8417083431f88a103361dbca438171031e16842e58d810b4a165410594cf29b20bf430b829d298651bc55b89d717ce304426e82eb0bda4ff445081710d620b4c02b88e0956f1ac42ca8227285e0c345708b070e8e13743d489978cbe197455991f715f9082e31f88a103361dbca43818f1266520c4888fe528c21b2c30b820b0e8d228610691e50c7e1dbc2e588e109d6128400d805500ae1edca09931d0b4a4f849b2944d0b4236041e480670d62165416981a50496460c4508997156e1f8c83d941525124eb403c943b1dea02fc5c389ba9deb3bd41098efc970f52dc4e64ab792ea26f455b89bb170e2de45b98b7d0d8617b4a084ab78c2e2adc7ca89d318062e9c5f186c30bda4f8a7caca9704723e5c1c58fa0952f2aac03c8a96956f532403c8aa7152e2e9a553c2df05c2277254bcba127462e8a4decb2f251211ac59a497584f21b445c28c0117ba2fac5d78975063608e47ca49978d6216540ca8227132e1f8c34a935d0bd229fc3658fe9138650cc4de94610e961f4c94f8a8b88d611a45674a7fa8622b6457c846715e1265e113859512b61b2c7f489c3132e50e49f481050e962a5c5568ab108d64eaa4e1ca8b150a11ac53f495b844e065413c86d1154e2adc9638af8914313ac25086b10b2a3f949e587e326ba228449488d7125624144979415271922864e186cb281652a44de86151146228426e86cb23aa08e49528f9d128211b44ad48a385ca0b64451540b913e23b416d944e938709e4458895511ce2454a1a892512d601f411c89c2a7973f949e58937127224ac47789051232502c45253cb916650dc3658917289e17b4a5493cb11432284a528902a797137436586172796475630b86cb123e475448d54a991522474a52c1052871513e36588f111d623cca2788f6922f1b2c48b895712da2524a27c61723a950de13c88b113022454492943712d54796106876f0c7e172ca54876f23ca5364a4394cf053a185c2d2859528de0824a2789d717ce304426e82eb0bda52949fed3fd1755529610486b105a60154470544f8d6216540ca8227285e51845708b070e961d1c26e85ed25961ca41358ab3046e0b3a8f2c63f0ede521c49988ad12223f9447d86cb0c2e4fa43a3820d0417165449982f90b4a254426e87a90b42172c6c0820b295225ea105c6b10b2a4b2c32e892112de4c7c08d849f00ae082a580c4a927252b9e30b82e10d864de255cc4bb23c92a3611386cb253e529431e4a87844e2a1c173867d1f992a1e5738b0115720dcc16c867d20192a065408b3f16622a0c5908b0f289e2cda540c227150e2a3454083731f85537e7e6838b1f8525d617382e1175d249e365891712ae249c4ba861709ba0b6495246618d960be448088eb11e623b433088f8a88b12a4a2254dd84722f0aa6dc809105a089c42954d99672089c547546f8d9651baa6bc07b00f22b82a67cb81044e2a8a8f8c2eb23e140cea299032a9630f84274548b896a3042a27c2ff0d86198630b84a90cc14606261918127a2460aa1ec2dd05d2228a3b7c76f07924854a3f5423a84223823dec3cf18a51dbea3f876f23a651fc31f819b0ede1f8c84086bf0d6216543db88e100b2015c02a805328424ac49ae87b101c2523c3de8a91274e4c2c9af8469299d4d7e0cd90872176450456b83e5076640da985c29d04661b241158ac326be2aaa3dec19b2842038402a805725621f8c840806713321ef47f28913115e24d4a2c895f287a248a470c02f00e91ef64cc9081293a066c35f86b10b2a016402b805500a650849ae92b10f620384a478fe512262384498935f12311dbe843947f0ede01c403990a30f7926a62f686c3032a0a9c966870f253d1ef60cd949722cd1dbe31f908728fe066c3de8a912102019c35f86b10f6e1dbc017807500aa014ca1087b101c2523c9d3829d135211ac8a08ad69353420431f908728fe066c54894d10bda513c3db9423135213ac985843923624502a11d081152253442f6944f0c164c2e1069020935317b4361819b0d6e13ac85d84a1096e0f941d99237291e4a7c3e887c922961974603822715fd1dbe11986c9045626a4a5794b50bda064417584b529624d1c3448ac30fd21c143b78133073e02fc1b8930b096e47d29ccc999293a5264457944f126a257c153819327d202fc25994228f7b420431f908728fe066c35f87b70f7a1efc0d1807500aa014c3d891408f7f066c85d86b722b60f94235948a8f7b2664840949d29321ef4457944f126a12d415394890e961d243e987c9273249a23ded08128fe066c4cc94990bda52742ca85910f7a) (q (ReplayFast.packedGroup 6 0x248211ec0e1047a521c9f586608fa30a74a67466182da015c11e80e128ae19840f685c115c908f635880570e4e0b5c070818302e605ec0b685a51fca068c10382d523a214244898371290e23ec71385a50d6208f2393c1a30e4d198607080570d62068c39382d7040e1984a6c9487299e1f442f6895a8cc3015c35881a30e4e081c0708173030605ec16a91d10a12244c1b882d702da07ac2e583c9052e1694330472781c203740bd820f05a207f4127850921451986a4388fb047b24440bd82d5046e036465e87d10e6a17b43bc88e923f6255a0b6d47f047a066c3f180570e4e05b48fb81a3041e4cbc3f3416da8fe08f40cd908700ae1984007816d122642ec27584b9114105b6a3f823d02da2a4484080e104160a7402b80e3291e05ec393932f0d621654980935d261651641038bc71d263f341c88fc2978f038c06f908703d64d7c8a0945315ad1c9ea3f819b047a1f8c997908700ae1afc35886bd05e23e5a11ec16d152251fc0cd908700ae475411e90d70e4e47dc107819b238e053407a4727a102165407180e1291e082c77a84db0d864c2c4928bc723ca373c5d6423da10205b454891d50bda51fc0cd8057096608f417b820f23ee038c070948f04161c9c305926e8e4f0bf430a84db0bda1b0c0cd859509d6128425b930b178e45ba11ec16d152212cc84091d50bda51fc02b86b112a6082c11e860b0e4e083c0d187d10fcd27ee752808d1c5d1f9e0cd86bf0d7a42ec27580f519ae333400c8017076e02223e8c29d01b205ec16a8237197a4b6c135472782da015c103926e8cc3421c90d423d82da2a44840829d0c2e17b4361947f0336421c02b81d10d6e42ec27584a1096e19840d188a1122603ec0f580f5017210e421a82731dde118439287290e4e523c39787e70fa2036c92e827f0d061a247d781a1047a148c32d85b90a1e11ac27c8548922705ec0c18065214522862c183af06f91986a3f819b09d605b4843805703fa068c10390a301ea10e493744b3a3aa27ec17594b482db51fc0cd80570d7e1af42ca86b7133212cc4508913265e5264170865f02da0ab407091ff0de647dc10781a30dee04dc9a09093031a02049e4416da10252744cc8fe5041608e48f2816d02d2198465e491389662284a3f819b00ae244c80487e3299a12c43df8999017e42042f782df020a3f94105861704da08e439587250e0a1cbc88e815f04f940264509081293a26642ca949905ee197c10791f701c60384a478fe524ce082a259d47f0336421c02b86bf0d621af486b895309660bc43f18f978d2a083c0d181a503fa519485185db05a22aa60be8ccd01e9254e0cd87bf855a4052259d081133252642f68057210e435c4898aa9293a51fc7f2820b0c2e1efca4493e912a6533405f84b304e61ca439387e70fa24c9c34449538336165485d84eb07924fd4804892b0a8253523dfd0810416185c7f28999293217b44898aa9293a066c3a5874f0e921f4c3bc87c91f2e18ec85d84eb0792128434186890cba16e44b888e5096e4e643df839107b647ec4a951f78d7e1af42c2820528c6016c0c651e585f6185c14e82390fe21cdc3a082c1997a0594160516b8d621a5435f86bd288e176c168817102fa33348b550d78d621af435b8197021e0bbc949815105a207f406880cb2442428c86b9294a3ab534411994aea27312f434950df817203e286bc039010a34a49e4824e9f2f42047f28f969f5f0a5c1568f978c7a185c1054f958d620bc434a928b0bb651a2489c913115d228645089229dfb3b9c1c8904e9d8f3b1c1cd929c9deb12ec8e34e2787924f5c9794bed897a4f425c3c0570d62069434a820f2882518c2ec849e95f712d47d74a9789ba2a5a540c31b08d62a0494f4ae78e1e49a2487c24b0032243a572d1391d3202347134ab986e63b0255bc06d079e3aaa554c8b3153724e417588ee92ab2554572822717d51b463688980952f197c36186170fdb08e43f6873b1a312a1e35b84609503491490449758b2a0eac1d4831906e24e424b9c11b27b9256e6088227160d2496173949a9227529c45248a1a12224623b7d43d114a0b8c48c4661a1ae1cc231fc23701fe0b42105d3a71225015e35e86b70ede169402b807300e2065c10582ad01c21bcc86f80890a024a54a2e420b841a1dbc31f85cb0792169402b8197041613bc9b2944d0d62168487c8ab9265e01c42ca82092526243c33088a1124a26f44938973053a256a4b9c6c3298e2dcc5bf8b7d0eee0bec32f84d90c2a1ab24adc5ed0d860bf430b89730472197c170895a92e72a5c5d3492797be300c2358bec924b241449c893111de2b9c48c48a192ea24da330c8a1124a19847f48a81044e2a1c48184c50c163912330cfe50cc1249636582970cc2089c0ca89c312060b9c2f692cd0e961ca43e9826b124a2a34a298a9a924b185c31e823928a62ab2481cadb155211ac57d46618d960be43308927124a240a487c24b002e52ea481c9031212243ca22890c924b17b417386cb05f2185c49282390cbe256e6a6872d8e5a09aa492d1d51239228613c895b12e63f9448a8981124a25ac32e86c724cd082e3b785a529b6015c0cb8073114201c4851863f290e168487c86b10b2a172c1e48c5d29560a5c106820b04122f9c5628b3917022fcc94984dd0c2e17bc5d58239156e4dec34c8c050942) (ReplayFast.packedGroup 6 0x1b2c0b08095121a22ac30b8cab27d102563658a81253e229c04a87da82c31b2c46988df02c223620d7c6cb05f2255c4a68909127617b426d861501b611ac94f87d90f9e1f6c3c587a90ea2114432e93e907da253c45484bb020504ce47988eb11a223dc478807d274502460b6806b27c24d940cd85a50b2a255413c8091286249941e784eb035e089c0998b0d0fc629fa0d7c4dd0b2a2b245c28c0117ba505417f80db0636436c25b83ab134e30240c7c77b03224db2099c227032a3c2457c8ad9259a0c6c9a9409182da01ac9f09365033616942ca894712d602443f1896108ce4e3a048c16d0b4a2554473807d00d64d944b5893727c2251c48a8fe504f21b443639481063616541d592170ef6119c3a8896127d2436c458406b82da169402b86b10d6e01ac0d782ad01c247fc11b818f034609c48778455290e0694a2e8019074a1a5434982d709425364a6b86df17562f9c4eb87cb0dfa024409947cb820a128495f41338d62165439c877121ce0ea40998c048dbf089c36582a71566268c082806d2871115602b806b035e03840c7827102da0ab435b91ff046e34a435f86b10d7a521ca6d893311f624844569483034a45c436582a70326176c18686930e9e1d1c25087050e724f4c873895d17da25ba0d7c16d0b4a063c0d79487034a536ca6c94cf2306115404881af299e53640c7816d0b4a01aca438057034a536c8c18455175608e45f3829d29ae168c2d086b70dbe2ff407180bd17e617bc3e58c0504e2275c0c887d084e3065c17a82708fa30b7c873873f0af11f2e9ed840313ae25d416f80bf0eea1cb6394826c8dbf06bca6794d9031e05b42d2806b290e0694a6d918308aa2eac11c8ac517ce0a74358925d0e6a1de48fd83711a7230145f6937b170e2fcc4eb82d7032218c60368f4488ab0a7430b85950d6e089c0ca86cb15662b849ba82d909ba0c34952874b15fa1ccc92e93e715e909c68fb820e84d70bd487841af831e01ac0b685a50b2a3f94a4394db12a224cc471891111f6248426e86cb0c2e08e416c92a512de06bc0d2918317da25742f7823d0c7a11a44b38403150d08f630b86cb0f9e1f5c3978739042632f40b282bc835f185c49986cb01b2038c0d28cbd12ce460c3978bed0f9e25742f784690c79063e035816d00ae1afc35886bd05e2069434a87271f2a068ca6d9183288e176c8ab8171155102563a893e880d7015c2ca86b7047a063c0358095055a34a48ff81e7046e43bca1290cb290e51bc4ad94d90bda3bbc4fd82a70c622eac5fe82fb05c2197c26d87a90fe21c943a082711a3202e437b89d682670dc408c849e812b08f4035818f02da16942ca948728de256ca6c94cf0c2e0a74099809517562f9c1708a968267533c14e895b28de16545e3940d175502f61fe93b881772e9c3f38b7c80d705b435b806b055a47fca6d866080d7063c11e816d0b4a521ca37895b29b2533c17e8617053a01ac04a8ac5012216945f384dd28de1ac42ca86b7150e434c231831924121ddc356865d180a046c39640958bda1694a6b85950d6e089c0ca92cd15c21d2c3a787d30ef218ec29d84630b960c649e2406b831e05b42d2826b00d602461e493d70dbd01ae1358ac502da16945f38bfd031e5364a4394cf053a256c2f694d728de08f402b859515022f642b5806b0322024404a89d7241e37aa035c59528de0a745fe85ed1502036c26d88510c2e0bf435887d123122fcc62e89d705d6522c03688e124121dd43b9877b0f121ccc37f870b08aa27c492e80bb00d604cc08387cb035e02f436a48e197b20c641b647d189b649a43ec878b0ef205bc22891fb1a7203fc1f68371093e3012135c18f29b2521ca67829d0c2e0bf40b685a529ae256ca3786b10b2a089c0ca82e7259a2bd45708ad50e961d3c3a384db01b6172c39987790f521b6c65e83c9075203fc11b837104d6265a396c26b05a1063e0b685a50b2a1adc0c787d1055a47fc11b90ef2196521c4a8946f12f624cc47d892112ce137417c82a705ce17b432f86150e591f463e889328fcf0b843f347d1831e521c0b685a50b2a1b2c4a8897b122223ec49084dd0c7f0b9c3f3418f82da1adc0c782ad23fe09140d2949e831f24cc0c78fe5290e08f40b685a512f6238c71388fb0b4a254436585950d6e2a1c869863f05de22b49f4874f0ef24ca4904463f85ce1ac435b81a505a2527c087811b07fa22b44b7940712b9063e4998fe5290e05b42d286b10d9623ec4a888e312ce244406d818f05de22b49f481930e961d3c3998d3f24ba03fc11b826b840e0b520c7c9671222036c0b685a5047a521c47d897b0bda238c4a88fe500ae1ac4107826b031e064c456914d021e0b4486990a718ba3524265426b85ce4b343a5874f0e5234fc31f826a8cc30914470423d81c21984a4394d90fa208f43308dcf290d2b562d285950a7615ac56a8e2f0dbe50a2717c227032a2c1c4d494ad1541373e07080e30b2a53645e3946f1756256ca0694ce978f089c0ca895b299e2bd49638ab28cc308f4070816d0b4a1654a4388fb0cc20b5c49986cb12a225ec4888921152f13743f3c65f23c9198607180e11fca521c47d816d0b46169406f833b28ae05cc0bd80570cc2054406980ef0c16258c0f68fd70ad65212330c0e1047a521c0b689330b2a23ec2d282f912a222b44bd8911152e))))) (q (q (q (ReplayFast.packedGroup 6 0x25568f0821f0b6251324a7c27914ca17c453e494b949223341198a7888971104225843c924f0ab484c491f85c20b9c5d2491d97be0b645dc49178a0a15ba48ac5410c8121ee233887a921f18542358e8c921b141495d490b8b0e0df2484c4c90d35240e35885c491c3154c2af90fa91634f3c86848ab81da331c86587bf25ed22a6357864c90a315742a890fa8f8b038414a40c98aaa158487d40c38192000c061448786e6165c3628591095219742df87c50e8a1de4243816707511c9e1878726904f261c52582e314611ffe0128ce68fe3199c9ae47e783361f8a3edc59f24111f5e0138ce28fa3199c9bd43fd8c460ff23e5c62b26ad1efe29b92de8f57160c6c0470d85e64a2a27bc4dd09ed06860d0870c8ef713948cf477584de4502318c631187d14c62988ff88beb17d452a43b387662b8a393c52f0a151b7e87b83950dbd1c963928395073a3a62392cfe7072e3a8a318c631184d1bce2c1837c8dbf0e5c1c38eca8da33ccc21484151e71198603084950239149e293851d0ae5196e1ad834520791966787841d1e1518fe7268387072a394a0eec1dd1b2918f6218841f1fd918c62348c308beb29d42358a688bcb10542138e5e8a43148420a842720d1148683a841d20c513e601a80331ec111562f293ec889f31041508b8a881702bc205438f883a3cd2138c61704f504a6382812884df0c3c1b6423d861e0daa0d7c1f7021e0bbc169418fa7121a120b6c0ab0bcd058693e84d082bf057c16e82e91391057e4fe82db179d04ce5978227150902ee0cd86b7292902561ff84d481230b9c57d93e880d714bc9ad405780d6066c3df816d00ae063c03593e126ca066c2d281d10b2a243c0d28091012a04cc4de80bb053a2ddc5b9883915322de45be83d1063611ac03c861507561dd43b987890dfe3a3422780d902be0fb48fb8bcd041e058499787e313762dec25893d282c3182c86d82f6817716940cd85950176249c99787e3282a4eb417f8079035e08f45be8ba713a605845f7423d847a2ddc18a8b7a847b3cdc5d089cd04720644a1541af97462de44e78be102c3064403682df1e8902ee36185ed02c2137405d81af08d62e847978b76835f185426e86c3253e1f643e7878b25962e849e08b7282c32e8c5bc8f2f17c504ce0cd85a50b6a165411381951fd20e3c4e1932f0fc650cca30874b0f121ccc3e9813302c22a8455889a10c622ba20b0c227151618541138a8d0bde2b3c9e08a9e82672b7c54e9419155d02562d28fe5012a2464477892b120a24bc49482390c2e036c235925d235e3a3204ac19b0b4a16540d7932f0fc604cc451823d02c224fc4ac85ef08da0f2c04a416189f240d40b0853b2989058604a81610bde01f449e9217121508f6365891d11b62534484893b129608e430a846b0bde08f431e413391e252e409941af8d9616942ca81af09ba09bc138896d123e18fc486427183364cf42ca85a50d9606bc0cd827121b6258c22a84f988d611a449e44558c2a137436582f90c7a1f643e7878b0ef21ea422989490cbe246a137c5950b4a1b2c0d784dd05f2240447588ed0ffe23dc478865f0c2e460c23587aa835f23cc4ab891d129a3cbc484418f80d6066c0b685a500ae1afc35e86b7031e0ab407091ff0de6198400d8089031a0b24162820e831f09bc0b6806b27c24d940cd85a50b6a07442ca8091035e0e3c49389bd08aa0f3c0d7816d0b4a01ac9b293e104de02440e885b503360e3c2ca8927137a115403d84dd0bda1b0c2d18333031e0a745bb8a9916fa0c6c17f861508d60eac3ba87770f121ab4227865d07da2dfc08184b70c1640ea0c7c1af02da1694035936527c209bc04881d10b6a066c1c78595124e26f422a807b09ba17b436184f9282a13ac86d84a1096e063c5be8ac117aa274c5fd8617273a0bac32e8682831f11ac55d8b77139a2f5c9cb82ff01b6063a27cc16d0b4a01ac9b293e104de02440e885b5033606bc1c78595124e26f422a85ed0b42015c9d684f921b60bbc8a684bb0c160df477e907489f30bfc26e85ed0d861ac42ca84f916fa2f544e98617273a0bac31e87d90f9e1de43d491fb0cba0dc45fd91f509420e2c34444f985fe01ec26e86c30d62165430a8a81253e2ddc4e687d90f9e036c0c8878b0ef21ea436d845123f6197407f83ed06e2127c5eb44558bda1b0c3588595157a2de45f18bd105fe185c14e80db09b611ac85f863d046e1f643e7878b0f52114432e83ed12e62f921c7c595044e06547f486cb1386240c96685ed05ce1d2c3a787490fa61de43e48a8d217613ac1e484a10d061a2435186590cb618ec287838f00f60eac290834b262e209c27c438f95be11ac56641af812209bc035816d00ae3f940d7426f82da01ac9b285a30b4a4f8419980570d624cbc17881a50d2a083ca328727034607f428485db22d6455c0f2817d0be906be9f093650b4a06bc49c88ef1256241449789290c2e036c2358e8d071e49a20d7c19b267a4f849b2819b0b4a1afc35886bd0b2a04cc0d7827121b60bbc8a6810f0976258c393815105a2063405c823700ee09bc39587250ef21cbc1d589650636497448342718b2a169409986cb1166245c2f6809509d609c4455893f27d211b43a789590ef212dc4b242718942137436582f908d211ac49e88a711b212dc0c993e900fa2504923874e812b) (ReplayFast.packedGroup 6 0xdc404b83c906ba176435b93b70a8d0dc628f809686bf0e546a7435d8d6e34bc23083b909e9025e57e8096869314141988eee812f16b41ae8be509b60f246b2834906ee0d7c2028a8b064a025c857837118e217bc5ae4371864a10141e185a50ada136c6378af5044a29a204bc4db069235945458325064e0f041898377082614345f284d703120ef404b91590bba2d742f8911518e5025e1e4850d0b5a35941a483c10626100c1bb8be5012e0dc21e0cbe50b5a0ddc202834907920f041e48be50b5a0ddc20283491aca143426d830f064a0c9c3378e8d215e169470e4377869235942d6850d09b60f241ff8a8b061e0c94194832718b219bc21d843f1d1a128425e84bf017231cc4f9864306ee49fa321c4db02c61fc48578bc30d6e151c321927495170f241b58d6487ff35941e4836b06260d246b285ad0a1a136c1e4832506520c9c62c83ff0a8e142c1ba90af02ea060c0408a8a8807136c4b3832508063bba22cc115003d0d2626e8d650b5a14345f283c906de0dac2958b8f18920d24202c427083a10b46d284891b690d2626e8be50a1a16b46b283c906de0dac2958b8f1892320420284dd0a1a16b46b283c906de0dac29584db189e21b41a484030a16115c22c84d701ea05dc752440589ba35941e4836b06de14ac28684db189e16b41a4840517ca2e3c5dd800f169e315c3e880d69d4b25443ea83d918a52d3e26e8b4f1891320662b8b4f8be22d3a5ddc4db09ba313c2d68349080a21b46b283c906d60cb400f802d0dbd0d2626e8be50a1a16b46b283c906de0dac29584db189e2e3c624886d0cde127c0bd84610c3e0d225c7c4dd10da19bc26d8c4f02c649441fd843b087e32045c784a1097a02e44f58c571d4a1fc45dd927504722d3a752c4dd097a315c436866f09b6313c64089eb017212849288b8f07f6058c85384911d4a0e042838efd00222d3c12782d528e22eea77ec4dd10da136c62780e708c2187c5a785ed18a93a9626e886d09b6313c1bd8dcf87fa142a1afc4271b6d0d2662a85ef169d0d1e1a4834706be325a1a4cd7b0692327a6b2c4dd1b9e359460f4dcf8b5a143426b83c91d4a0c4c6e784030a8e3bbc22b83310cde142c1ba90af03121b02777c547077e0f141ba8183161a142a752cea51b9d13d60bd818309ea127a752c5ad079234bc75286b70d620ee495c84609d4b038c1e48d2f06620c3c2d6850d08c21abc3118e8d215e0dd42854e8d82fa0eec24f45ad89ba136426d83c90b5a2bf46368c511a5e11544fd4d2f88be11740c186b7078931d626c84db18da1adc8984b99a44a0c3257ec3c924292a4e549830c8b5b0f2490a85ac92e325c457e8c3892e30f5c1ea897096c30f240ba90ba95fb0f644a049fb9d1a30da2d6c4d90b5a30dc2e1c4d91d1916b626c84dd18a2136c63683130a1a0f2422a8cc725222e6457e89fb18be16b41e28183010a2c344b781cf07b231d42e1856b14da06b41ca8d2e93f713641e48be513f631d41ec896e93f7137426c8c5109b631b42d289fb18ee17bc5b04e8d87ae25ba1e0c3bf07821ac40be849e9cbf0f644b347f18236481a276c4b909da1fc2717d391077d19be335866f0a1538764b383d918dd37ae28c8dea9b9f136c61883d712cd365629486230a150d761ca835c8f2300bc0d44371993e10ac646435d872e0d745f28371083a36543bf87911c5e36ea1b8c3711a9f0e1c6c9437187260dc46d585111b86373c24485071c32345c0158e1d1b75115626e84d909b631b41928c5080130024037436188aa353a1aec35d06c2327a726c4dd09b617246274e2f8c66136c23a450d8a1a389e1c983951b85387626d84270c66387418b450d872e2f946b2850d1c4e37ac01383951951389e25084fd072a0e1c6e74e1da66611ba70cc43522c133be21a8cee9bd7107418b91ab1b29373e6e18cf11b264ba46d54d9589b2136c2e783f09b030d4c1a88db69acb0d541a88c9e9a7f11c401a878f21560c7a694c77d0f1d339e26e84db25d5338e26c84db013e0fca65ec61f226132ae01a831e97db00b49734be5872a37525f1c2d911ad2f3e0118048978f07ac07c4bb98cf614542c94ba38bf217fc2a34b87860618843604b858c261adc13f81ab043d2dfe0318d6496e701045b94b798aba15442854b75a10a073a5b9c537066d2c36313846295f7140c27e857492c72d94126496191ea258c4b0473f820a489c39f92be95f34e5456b8b410bda30aa570ce1d0682386256fd25921812b5e2f5938495ab17842ee86c0959b188c36085e108c92ac603f821c955f374c29592bb00824302554c52d03992a862eb85d50d812a760f49184952f192c9d44a918a3e183a546d0ed0ce2162c1694a8b9102510a15fd28f057d2a1e30e861b0a152a062d392c294ff3fac20e8ff494f30a4c146862526812846070819b0c42464c15880f726861942455c62b115527f615887f693f7187c192913f03060f124f8c5670ca5274e3109054939f0f7c2e449c98d6a4b5c0a581490d31270e2fc864c937b116401f8338934f187c23149a3880e127a4abc9571422232c1138a469343534ca664999866651344cbc5330d8125d6660856e929f4e6c4a74973853a082a48ed2c9123925b6896815292d75234732496595ae456a4adcb751fad2566548899892af255c11982291169255e501822b1179)) (q (ReplayFast.packedGroup 6 0x42da061d1790185337e3159370999707ec3fa4c7585c208e493892a924b9076601981d88d3f1a7c8cb41d983b2012a38ec43318e91c5e1d68b16846b1c5c38e8234891f161c247838297770eb45b9471996fe04041bf46d98db21c645dd4c9580ba0ec41bf4c8583164c12641c50509fe15ba640c48f121531de0e69151007208723c1c3ad066d002e01a844500161e0c1fa4c758bb212242074c73830605d406a80f493fb18844fe49158c2a11ac48a4c6f85d617b43444c57820a0b8c0974c55895a4d1a26bc4fd09ad314ea299036983f307c4678233149530f683585b920d9307e1178231127126fe8948608935726ac4e58aa7137d2f961718b20972b2e546dc4bc3891233ca5ddc21319d92e5696b839d07160e6466f8d8717da36ca5c7c50509fe15d25b0c2391f152d3e271922c857b041415e4b1d8882337421f4afd88b60cea1fbc4f307ed2bd627d85050c1d0b0617082c09517021c56a93488d7b1ac435e8cc121e527ee31086528cb3122c204463d8c7a19624e4d383144925c64b88ef1072a3b624b8c397073a417a3e8c397073a41723d3c5590aca142a1c9c39507251e1e20a84271dbd1cb61ca91028e1f140c27e85708d3f432c84f4679998e1efc3e54643860a169c36045c9a30617122a4c5230a910e4e3f7839707263baa2e1c5c31e7a107c83145c388523c82185c19f009e1b3a062c0c50616012a2ddc44525c116de2db8f07083a3c022dbc431083e3eca160c29d0472197c2f682c127f516b60cd80f485831cbc39c82c089eb08e468c80bf09371cb439e44938222066425d815488a312943ef43718c3e11721a4c69f0d3a0fbc2288485068f1e643c341638c0617ec2854119860a16bc36040978a560cca047c3c9242a023c04b84dd09b6313c1b8849313d60d1c27a832d065616b408c80e302c611842ea861f25c5058e26d84dd011e313c04b8371092613d41a3832b0b5a27ac19681190bb24b8c26e808f09ea16b42b38c5307b2254208cc4dd09b23144436866f09b6313c35381630d420fec43685e92262187c62a81190936128421c84bd01f2315c14b834917cd046608c927f225916b627a83c906dd116608c845889eb023c26e908b183d0d1e26e808f09ea0d1c60f44f587920daa249c4f50a0a124a27ac4f509ba023c1b8886d09b6313c04b850b0bb2175489844f5811e137426c8c511c4e130425f8371012e135e283860e89271374047809709b2314471384c106e212fc307440580ba0e021dcc0e3234d0dde088819702a50da6855831c86bf495c341435d8f4e124a1a4c2e903131a0c9119460811f025c1e48afd06ba023c2ec85d503120d2427a84608693025c2ec84d718ea0f0a0c4c097011e17641ae84d707920f0c1dc8d2e811f0d7c1e480970312146c2e48369011e389c1ae8afd091234bc192849283130f241ae808f0692135c0c4434986260c441878e2e8313151c1a48eef0cde142c1ba90af03121014360408f9c4e0d7457e808f012e13641e48c5f08660ddc697436986d2025a1bbc32513f50da628d8d8086bb2bf426d8e1d0792430a047c3c9242a023a0b4c2a127c9023e0b4808f0c5e104c305809682d30d7c26d835d0792025c0b4851b0b9238720b4c4d909b60d746368097011e18bc209816906d2124426089f30cce4a1c1688bc316ba0b7c1ca8d7286d3136426d8c6d02ff199c34c4169812e1a44713408f86ba104c04b85e90d4e136426b816902c61a8426d8afd18da220433c836913e62d7405f808f05ae4e2c6398667174617e42ff869102fe4d8c983837519060dda0bfc667174617e42ff8691217a4d8c0bf837506ef056c360408f95fa136c1ae836913e62d7405f86790826025c1bb8d010b5a464c054907b12ce32540478cca8b5b136426d8c6d172a42746a6823917860eee08d867305a10dde1728bfc86d32bf41ae84db09ae025c20984d918da220433c8197077631cc0888b5d06d216b42db860f06ee0b9c5fe45b789b6176c2eb919305a22e545e182e1047235322d6c41306ba2bf426d84d7012e136463688810cf2065c1dd836905ae0ddc30785d709b62bf41ae8679012e104c26b84d918da22040cb83bb06d20b5c1bb860f0bb6464c5ca8b5d1a920dd40ad85ad18de169455090d929ba32122d6c4db1cbd0dde04b84db0792146c1bb8e4d18de16ec201c41f1b550da626c84db18da044433c809707921764206860f2326146c7268c6f06d219cca5f43bb8222199c5d185ff0fa213842608375260e056c0a989c90d810dde04b84db0792146c7268c6f0b76345c6b99307029a36ac20d8dc286d3136c5e18b5d172a093411c8d550b6e35621aec3c906ba05d40c1837706d242ec26c896f18ee0eec1eb8c368777187c89f436986ee0d740c18413012e13641e4862f0776100c61b832506d22c7489f440386ee170c1ddcb6106b90dde1ae840307920eec2028377077d0da628d83688a1b1c3c31d449392860f6461e44058d5e115c74643bb8312060c26b83c90d8210141dd835e880b119424983be88070d740c186b7077a118a1e2c51b0c0d0d7604b835d0d6e0f141ffc5d922610f1635b93b7012e147c2a3435d86ba0f241e2832509b20f24861897087872a842ec83c286bb0d741e48377215d0f0e2ea818508c10f060cd92ce86ef0e546dd8415084636ac2448dc286bb) (ReplayFast.packedGroup 6 0x206c1df882b100e08ac4414483871a4122224c37305fe34e42cf807d0ee613dc3cc8449090520a61b99118904b19743638682900310e4400428f8c420a3a411c10f0599207611982fa87f3136c26c83f8901b034c21e480b9a4a272a401c5090a02436c3074801803a004c66846db8036004c870423d8036004c03a4049847a012436d880110620bec414942705ce0b644338d0f10812006024823d10051b6e36d83110e07401c1c5901e8db70834188858fa5320e2c1ce8ec4847b0c3c188858f068a08f4817458f8622393c187823d87165152114c1e70399036621f86910879012640e82fb01b20cf4187836d0e0608cc2b680490b1e1424280830f06220c4c1c58e4f208a40bc01a8cb508261074306904e8093036419e830f06da1c0c11482331cc640e401a802700921b7485292a103ce3dba07fd0cf062d0366187836d0e0615ac2b6853b047a202c44983db10de01ec44c8801105e04240ca80d90542254c41e40d982121b2c17c83db10de1374406864125a21f3c16b872f01b2220c4a9883d01b6497436d8237057603fc3f2884481b30c3c1898cfd276e117c41e80d903062e12406c6130c2a4fe2400c211210d1fee35786508e0708f438183e110411c0e41182fb04661fea277c0e105624662276cf3f083e4192242c6af0d290bee084908710a6121417d8857077e13b44244485a2ce214a23ec14d087d0bee17d8852888f111c24242fb8e0620340cc847d098a212c40084ef05f52006381880d08fa131442a8591109619dc28485010626183c290470390a6047c00d80130622209442a8ab9077e212408f801b00260c441e483e1100201d4423806d1d8e1c0c1b9884f096e0c5442543bf861e0c442d283df077d20960848824898f131c44b481d83a22072698c28b0399213644a86c9112520fe1c5904090730c441898d6a903b140400981a8898f2064256888a821304242d384c68e17478c91a87a28213206c42488010a120074280801306220c4c26383cf10a6042441f87f1109e0dcc385870300da20340cc81af05de043c0fb8f450d5e0b3410d92f903524874127470b903621242638853021220fc23e831306221fc4427837310020f3c00d8013061e01d48fc84c5035e060c42586af08ca21341f7903f062a0f844234703861e0c447608eb907c2211c1a08ec488fb40d400d8013238e01d2084c85322ce214c400881b1092131c27688570212064440684c5274a11f2276c801079e13b426183e108fb212c17dc315108d042625082fb103621241e7807b09ba0c3c18883130cbe0424406806d020a0b8c39f8c5703de1bf438187390f2e1b6c3778d3101b20264427847d0436127c3578465109a036c41c81b9274a207402288468213128417d881b10920f3c03d84dd061e0c4c7f6884f06e634c4084879d0f421c2c3bb80d9074e3f8c1f0884708be0c6c4264c5780da315a81ac3111d8d3b2e05f85f12715131e40d84c710a52ae603a86de898f2004424885506220c4c91d90611572131c42786670972125a55cc801109221541e988570d8a164455c903d1002006c00983110626203403a84b500da47cc765883f06e640d281ec8550b221b14400884907a601ec1888fed109e19741b984a923c641443b991430f92413442584270d012ae600d801306221b7c821807506e60e2481e884e89db200400d8013062247a4276880d00ea213c0368ab8a0c30c3c0c8880d06da474c29d8857090e213c7f6c4bb1fd9417e2b6826ea07b12ec82d44c79002006c009831106261f9c8b3884b098e01d4406837300da3b0c20a8ec4a0771804a02481b8b62206a81ac7f1109d206e1878311010e0f1a3fec81b045a08843fe481b8ff6089c40d5015a0c210748375009861e0c4c6884ff9862611b42338895197a22027f6c11124c13fae11988789fd3021c8584fd9832e13ac43b4fd7874a43bc05890bc9f8713ec28285510b913ece15891cc81e7038c0794faf832e4a52692c2e91355272e4d589cb1a490afe32f82be8ed30e34805416182c213521b2c76906c93e5e56a840e9f2b28f41138a049ec3283c1138a449e8b0bbc8d24f37822e519a6e5cdcb073a33a26c8c39d071a3642587c30f06564c4c5874f35a83e4e7a790ca19116e089c4ff497d9e422cec4be88fc9e433c84797c8ef04622862790c22f046622da4bfc97f045a3052496c22f125930361168c0c9e3f12241c24efda4be50b477e4f0f89fa4c22785c8af044e2692780c38b1fb13bf6853821a9ddf17642074d4d8102353276fc5f90bfe142a4bec22d1441252e4a5897d046208bc49b497d92fa08b46094ed592be3b545314edba49610a42138f1e9dab08b45fa4ea5846208cc51f4e8d860a01fc030818c97630bac5d84e5fa11a5142726c2f7041d38be358821a9c4f389c79e84271e8d389e214843120e9387677284151db91e1e3c38edb083a3b9a6e7c5330c3e0cea0dac2130afe06d400281f28fa31f4477687d1072a3b526dccdb9044608844964db9957e08b446e4db389aa13446c0c489087d359694d84d49997141c66540fd81fa36046b24d87861e0cac6e74d818446088449a4d6591ca08b45634d559ea2084c7bf4d4f8b4e015a120c2b9048207d26a6c379215d35263df909f020243448cb4d2f8b4a516a587c61f08c1121e1e6848685470a8c5874d0181c2))) (q (q (ReplayFast.packedGroup 6 0x138c1e1482d8cce44e2415c08327791ff60cd87fc8cb314cc57e46438bc2196226fc4df0c85208608a89a2903f186c4e1481d8b52353240dc08f1a0d20660478c9a902b023c6cf4813811e3672408c08f19b1203e0478da0901b023c6c14809811e3662403c08f1b4520160478d9a9007004c8ca40918d8e0242229c46b08a51ff605d8884848f189412347ed85fa359a39ec2d9154d1c2e04294788db715a468f46d782024c82368c4b922cd1a7616c829916c10a3e157828e8d2f023c6b44689822212fc8ed46878222065c93c467d820a3b2a301c0e3134d17ee32f84a906e647ba1a3c3470fbd04b630c812c8b030dcc385450d895a2092284c6890d3a1a1a280c5b1285913b602c8f0c898f461c53044978056125a24cc02b013e125e36b831688a330945d98c2d184631d45c444499e661b442764447965e2f545bb8bd717be31d45d0433f867e0fd61ac83510682390a1dfcf0d23610e9e009866d0ce22de2189c18302ea1602188c2e3167d03f607e8956861f127c24c866709a90bee76a8ea5125a230a137c0130bf6180c6b6426d8a320c5a024c619009108f63588696844b19a41788694830f3b346e2412d80920d1c22841098cfa40341c4902480930fbc9b7401d8b4a171200dcd4f0b89004e024900900360c4c11e810922ce2064009843b087a1b6c2f480b9106a225c175801d098e222c09687050fd2209417d412d820e04b40c88808803b006c0849167030e224c00986db112e08f440c883505d60c4c21e80b9087617a4284801d06221fc424b884304a2464c41d82391a321cf4394826d052e0a6c89b85691041061e00d810922ce004c36d8897106a215411e8819030e136c284801d06220c4c40d86c5044a1fc424b884304a2195c8c9883b0c321fb2112c01b0212459c00986db112e1b1440d823d103220d41758313087617a442a818709b6131c44581070cba44cc3f487e10e8a111c3d440138036459c43b823d003a004c1d3410982120fd441a4109830e1ff423483bf0212061c3fe8615047a006c189843b07ea17a440c943f04de14ec2b5884d05f6064c17282a70a1a5182084c7fd047a006c28485010626200c21d843d07ea182405c8819104220e44028109105a0c3c1128892861f14242808609003620e4445943f061e0dac11e881910120644083818707920f7443684ab0891201644582a92659200e0c38469077f0efc40f47fd87ea225236dc01b20750fd600d9166874f035c00d831320f108f61d3823d0036471c1fa8813105513de158909887eb006c8e383f50a02004c233880710c10fd611e801b1fb10e9e11e8187103e0e9c1dfc877100a4e947f582fa874f006c2349167112908f600d83131019061e00d91671101006e80483a7003643d4a1f84f70a1200744308ff910ee20d417d823d029e20bc264883b049e212414c83f480370e9c27b81872012200c44983bf112a11a443b801b002620c403a43bfa0be217c410418789ee006c0098075077e052c09d814505f6317413792d701f2061c0c1856b15be1ff21dfc3a710ee0e9c8048803061e11a44238894874f203c9d284f7101e0efc80488030036004c36d8075023e3fb440a83a710a620cc42c43a7a012200c233880f077e13dc033801b002601d408f84c51fda479c40a8811100a0f2417d837300f60c6c0ca83a706b2470a407c01b09ee004c03a883d101e402440184f70a121404189814b098a474c303881d0da2216a41ec841101e402440184f70a12140400d8013062601d408f814b098a474c30386d110f221f42c8883d06e651f44084841901e402440184f70036004c03a84c51fda223c2348874903f2074432846910b52076235887a901f13dc00d8013101e131403a480f89ee006c00980752012200c40f84f7023e052c7f68815103a119c419880e903b21e440e8804903f402440184f70036004c03a814b1fda474c8f383db108221e482f82fb045e207a420c3130b86211441988910b222232419c31106260fbc1b984291e4d08f611e84f69007200c44048318a1214040a584c9106120be0a581451f65200e27b8313105e08f40a584c510061b44439482f89ee006c00991d300e911ce0cb916902a10fd6280801303520acc18783131f163f047e3880108e6111405185d31a520fd2415c8731ff22172409c5010026201e82f81a890030d041ac8e3089ef219c43184c50986210427b90091026222417d82e9100e20bc119888289ef210426185010026402441981a9110e20ac90a82b309ee03e41f288010ad21952433c863108240244398867062a2172433d0091055218e42090091101217e11782fa90af0acc07c485585f20bfc084882c9037165c2cc886d103620b2420c841061e0c4c41e838d1dba111475f484590e216444374841873a0e2c42a481190d21314408480f90a6203c42c91d3077e21044334815902a13144224855861e0c441898eb9088a3b0a429c85b098a203a415d3a5110620ac403483391121b0c16b84a1098a12dc409887f0cba041c403819100da0d7c2f68832909f0e34807484b8fe21342424c897106a0b9c17d48478ace0db2420c31308ce2104431484590ea119c42f48418b22200c290483d861e0c441899047088a40c2418c60922ed20ae1158233021220aa417c06d077e21ac1878ab71d4e0f841a0885c89ef) (ReplayFast.packedGroup 6 0x238481b504d9cc60d6c83850498f921422823c5a7060a21ac360504580a20732820c19111910e3e217838ea07f0e3c218917c969f19b42854627969e189c285503da6ee303a470c35711c112962528c04a0770db41b783dd232d40d60c1817501f5220e0098882a06319c4285502f860a14bc883501d815e4552795c38d1e5539ce73d838b1ce53c8e29783368c5318a46fb83451e4518a61ad83431be5189631486250a15403e2d785ab02c6442a804c5870d81401e32386c09fff434c68840b7816e200a7fed3551bd13fb65bb829d17b90aee01f82ba8c6b3fb431a902b0c6e407231ac6350c7240827fcc6bf0b8905760ae90371cd60d2c7244ee3a8063b8a7f7d28325853fb67e78fcb0c663f227f5c1eb06dd3f6685386de9f8f219434a4d318a6a34c27e1d19706d93f0618784cc9f5f06ac38d818d01ca2dd27cbc17d02ea055279cc1450276063279ac1e922fd2bf621487ff092e1d7c0038afc8eaf065c3d8445b8fae18cc22d87569e673ff41a28e349e4f21ac41a4edf9542142a76ec051039d21b6436818c9dab02a400f435f820e19741af4ecd8e321bda761c2a104f13b06032801e9d7f07fc2c64ebd8d6e171a753d081291e11ac4b24ea5844608b45414e8d91c608844994e37927e089c5ea446f8f2611ba075c61f01d5166e2cd827898af058c62b4d8f91b224a411088be990b2d941274b5d8b0e0e125a2c2cb041d1b4e111822d158119063378c84874f0c041d386c08b3b43bc8ec91488b372d142358b5c8a9b045c089801e8a7f194430d824e88b71b4c2a642bb88b649220d0ce37068a3ffa050c6150d96485c6c792010542036c2ce859b0f1a1e1439b87510f9e09f4a30929f0c82174405082bb0a7e068272ac30301c20632727c2af24a5080e10181172455390e42480749b8b108c2384da388ae122c24686c106120eca6c7c4dd05fa11ac06d8d8f2401368607180f69b3f0eb48cb4d9d807a00e40c64d9b886a4c8a6ccc51923711c8e0f085230e451bee21887530df609b26cacccd026a06326c1c43913710e3e1c7841b085a3ce21c7c38f1e8534760438d1c9af3017c0c64d6d842a39523f8c11b05a60b4485393b50fe1245e30389170baa175c50bc5c10d81245e48b86068f6b28bc50b827905422862184c3090f6921f6184887c8a5f0c242974831861220c24b1c30912c535ae1848e8c9ad30c2479a4d6786123e5a6a6c3091f5d0466184811888170c242054acd86122b3233fc3090cfd25d6184897495bf0c2456f4d298612507a56ac30915a92a861848aa093330c244cc4b7586122dd25c3c309170d33361848ccc99830c24660476186121d825b2c30916c902be18480ae96e30c245b84d258612432210bc309042d1f5618487d490730c2441c4d1f8612444a41ac3091069346618490c49a1f0c248724d07861242d2676c3092165029618480a48d830c24360418d8612063266cc6c327413346082865f06bd2a4e0c982db1526463a665c197243d326e1108223125d32161848ad52269315e4358650979b0c243da83369747141427f8572970b0dac295857096f313fc2b84b618a3235e257ec6e5004906062e7818095cf14143064ab783ae2ada55cc1e922452ade1ad87230fb90c2699b830926611b66027819f00661b62558c5f701e92a9e8848024951714740f3910c845314b41144a8783aa43724fec52b0675272e2968572861317dc18440c38056030a222c4451fdd270e2358c5893471de439a49978d6e4b0a4abc2b10c4227f4329852d039603e484c90e889cb16c427283051515223641d85c681230a9c2f6859101211f1e113822d141d1c7e3df8cc68bef147444642418ba2145433d857f0bee1f1c38a871f048124b60408085108d105e28d864b082d245630f8650911f12b44474913832212d462b48e186823af244cc71901e9225e28d860e8f6b00fc3da45638ac6155c28548958706161c34c4893844e282a028d15f0a5a014224dc49b24e12246042801e8cfb197c33e4687897e1a1a447c10723224d2c9a6488d83d64432445c51b086e1764325860c846b08d467648899cc60d5482c40438a5a14ac021801e910f0d6465a48858d8a164493b48838d6e193a440c4b709d605cc93e487f85ea056243ec52d0a36431455085890a1521ee2ed851f074a093400881b90351153e0138c8525c115362a784f10a990096012804a8a5f14bc4cb4879a15a4a821a3c347009121de1538ae72599004e0098ede90eb004c7e148738026498a438c01319951e9e00987a682c7004c0b1466f802619ba437c0131b29172600985c888b3004c22c486d802648e2064c01301912146009885090d7004c54348698026482a433c0131745219600988e090c7004c5bc48618026490a42fc0131225217600991808487004c121485b8026512a2a3c0130a8d21660098bcc90ab004c95e485380264952426c0131ad921260099220908f004c93f484580264512421c013247d2106009925a907b004c8ce483b8026460a3fac0130fe920e60099082906b004c88a415b8026056a419c01321f5039600980e48e33004c85140e78026039a00fc013003d142e009850a8de7429c38c86f3156117862f0848b082120c600990c50b12058a286c2e90a1920a62548828905f0bc4918439387920e4a35ec6bf0d79138e36489148787)) (q (ReplayFast.packedGroup 6 0x3192524cf95117d284e52482271425080602c82010b1928f601791528cf3423426845938a2e164c18b45f58b4e21ca155c2ab147a286c1538a588b370a8c33c859b0bea0aa41528c0ea2b729d452282a7143d2d3e1808b4f0d5e45e45b282ce82bf057c8f34acd917e28f41198a568ceb162433a472780a2456a149cb7305250ffe0718627159a1adc1ff8726a41710e421b8b492261415e891836c85770aec1e34e618a56381a155c2ab17ba0aa45974831906214d23e5ccc10a150a4e3e58333162e14cc14943558c3e0ce21a9d05706aa0d4c73052099446142a63bc52d18ed481e1b6836f07ba0cea8fdc027008d47de2b191f58b0a162468c50b78f7e0daa164c2c9023911be3ad863308dd14d632288351542225a22ed0cb213e117422f8535216d38961ac83411c4947be61f8250a3d31adc93d4b6b87b223ea593cb2705ba2daa8f3d1e9175e0b8c60b49e793ce2f7c17589cc98132a848f749e785ce0b944f34b4ba3ce0ce248ecbab05c230423f7d2c9123a2d2a1c9c3930fdd1ef61ec87bc97d72fac5648c0927262eba8f9c64d15aa158a8f7c675200d47a60af89daa3cf447c29751e58b62516a849c17b2125478e0a3813d031946de22c849ea36713ec8d9503f805646da61fc0ad187d0e3e1c7903ea3b70e0474b4e739ce63cae1ce8f2aa3af2c541be51d1a136176c517c0b1015a28bc1265009962a0e0a2c1c5830b0e347c3874d819b0211025aed3c915412c562c190088f3f50b43cf421796ba2c545c3411982320a2410b5045970e41128e5c1f705ed025604a843ea38716242c29006959b475c5664fd5a8da0d5c1a08fd4a0c30c0c83051a59dfa46923cfc79f0d8146e68aa8448a35f50b424786c0838b07ec0e24933846224ca226c44d260146965bf83bb260111361dd844c96f314145bc5065883641922f0c5e11a3d28d651a8a3f05ba299a499c22f1265467e422821ea33b4a0442941c5838a142a8cac62510d14646220843f096e10428a3c7bf0a6e1b5a849c17302a12bf61ac8afc88b70d5c22d4a8780662a1a845c0e12811090612e82408cfb0b8433e4499883e126227ac5f109e93f9e2d1908a9f93061484946fb80561bea442c4a9110921c627e88708e7f12d439f4b0f80624642101c07f040520ae1e991ca9043037c4154659807e1962335c66b104101460d58050934f2c3c4d34ecb85d63b2a27ac2e309e92b7e1828ade98df1b0c637473f85c61cfa4b6c19712d91cb63968ee5072e4162780cfc9072a3c027e4cfdf070e3f9a7bfcff31fea3f247c882411efd36e62118db8a167065c8ba8ecc9b73109c8594a099b7228227f6c43f088212fc2084a09947e230c1138a089b1f363c111822d157526ce7f6914705ce0ba44d948ff909223fa367c6cf0eaa0c5a862d0c50ae946469a084ff0351463e00a81caa28f2ce417589d69fdb27e460882e516d52e3671c81e12045123626a84d1091a10fa0c4c6c30311036617890ef01b11d667f682991719164e3ac8592846b355411a8f7e9fbb2b542304f63840e451a559c1fd05a927b655989f9095e27b2716c38b1fb931967a881d51c5130fe058818c976b3d8c7b649c3938631925ccc5db15212c161ce8e2c938b4ad4329457d938a15f459c82df175515f62be82e5164d27164eb857d13892ace25884b518cd28de5158a77143e29d41608a3695471b1c5cc4a9393c630fc5ec8bb50d962a4a547cb0715462c1454782c11565462636185ed0c75461e302883a976315a4889431186222c8239ec73d1761460e59f8829166d46062838589222a1b028bec0e708c145e641d90d6a2ef21443258694a22721d42e285a12225377e7298ddf071637a2729c39d071a394a2f0c5e108812f961758be4904f202c413517189aa122c21f445188a22d028b7c61f0ca545ae2ed80e88c4f189c360516990a2347a8afc06106fd456e6ce81caa28b157c2855143858e19fa8a0caa125c50aae15282ab04f144e6358869888ff11fc89c513f83560724028c71b00a144e69e8883aa26b14bc703471f8e3e337a899ca6d0956263a586c4b5131d2b365668b0d0a1511f6268847d0995101e20390bc945f0c040c642a3945e0a8a894c0130d29448e01f80e30675447605280af087d181e27d85050c0d3d8e1c58f629eaf00d40198f56a2330e0436f4dd7873a375a7e6ce3d06b640a23dacfcd073a3a4a151c7b504f20aac15145e18bc210fa88ac5290c59444e009910aa213480c10c51038c4a0a4287dc62523fd43de0c190b9043d43d693d90c0a1cb01fc42050e18c4a0a5286ec4570d81435e2c6850a812b025426850d18ce219b42b150c9998243ca862d185255d42fe51b865f14ed25d628d868d12e942ee16a866d206142d628d8aa10c1142ce2148f429377276c4d6829d13753aee5508ad5087d378e6f183451d75190632086c0a1631adc32850ad8cda19c43d34d0f8a562c325a7c3010d82343c5a7488991120d641a88e58a14719b416a5093815a3212846c67325e9422e2d0816327dd421e184833aa10b2f7c59785ed17b922c64589196a1072a848924e0786120ce20e9c1df03a6381a83cc019011141c6550860d09f618b2263c4c714e9071e6ce81c6a0d701445ba41698c2e05a2834c68f0d81418631286c0a0bf0c1410d821d00724112828c0390399413e42380f491c3) (q (ReplayFast.packedGroup 6 0xc4640583111355224604083c68f7b1ef44a883cd12ed0206040889093830b644e04be1a3164ac4089909a90bf217c07a47c58f8a0ad25e5c46d08ce31c25dfcb9506b20d5c6514b93899e3fca5b8c87908c12dae59380f489071e1c20a84270905213e4278eb6964f050c09c818c87ab0f541eb88ca93ef386424590dd13ed2c665f88abf174a4e4c5f04b1386520ed41d68ec0962318cc6b74a93a4d618442f19292876f092c4b1824d187e0edc9e44a2f802e34da4fbcad522b1270e25884af1329256e4e1895a923f247c5fc82d9177d270e216842320c924764e1891d05ce0b645e548b1832e22c24e4ccbd21960ad24e1cb271671256e80a8427082a419a252c4a51821253e308824f01ba03d2458c159229a4d02330c9c30c6102ce059866087a727dc45683d313d521e635786b70d76189a42dca2f049d1fde5b58b668cb70e341ce90528c6f051409d8d688ac313ec2818505268243ea239cb1108e5007600e85ca8aab196c72544df8cde127a064ce2d1ea20322226c94f139209e2100c20116260a9c14c8b92878739543ac4235a996305a100cb1316f60a745fb401d803a0f8a0afc98700da22f2064ce2d0192065c6008ddb0b8203e481a909901f643f406880d321823f2438c807102be0f7c275814d041e113474b858f0eb2505418391a482bf032407c80d1032e03ec38c807125ba034c87e90991bb6449c73081d318ca4efa064c0c901c2466460085c101920c0c07c828d015219fc26f85610fee18940ff86af0b1a068c06b8ddb206a0f8c1bc83ad10b6211a064c0f91802137c0d185550ac20324100910f19f2376c1ef80970b82066c1e492dd224e40d427580fb199a12847e484130fce10e425b90bb05ee083c27682350eb23f941e1815f03410f0e17b815f078618dc13c8f0917d50f0e71f834d200508d643c94df1c4a256c7c8825d1efd080660080c907be170426f8207041233e46ed8097033603e40d185550ac24b74893903516e233343f382010eb2057c8d281a0840330041ef90a704123a5a064c0c903a72e6c13c8b3905422c62064c3c3180203240e98235041d032681a912725ba08041e180f90172300426f85550ac2376c2e088b11d72321485d82f701921b0488a85d50d2612841f18ff7075a38945494ff7980203e410083c3206a22c41068e969d73005c066833918cb389431848b19bb617041078ffd07c613b41e34201878603e460084df0402083407185550ac2376c2e092dd224e343c283861121760bdc064858d18f633bc7fb8d10840303e460084df034615542b082008b174c7483d4201841e038c2e092dd1a1e141c1009131162a1b043378e1911610f0e600858b1fca376c3ac83c309be081c10485550ac2170496e9127206a46045b890c10a164c041028aa1002a476c19c8c6502be1c0a632c9b31d720d04718458b9802137c10382090aaa15842e09127206a2dc486093011d2d0f0e6008ddb18ca1d641e180e309be08242b085c125ba343c2c5858e8787300426f8207041203e42aa85610b820f0c4d991a586b23a4e6ee839d1c79388e711808d1d2531960718c0109be08242b085c125ba343c2c58e968787476c90583c2962709e459982a116250806357820096e32dc463291a4a413284c4664ffd8f6e1c8275cc08d068a3ff41c58eb8a40f00ac0138df0a3b720cc34a4c0197ca137a5cbcb970532300281ec309031a2f34040801e80b70c240c6805b003d2e6e81e8299054e2e6a5f2cd4f0b8d057e18389ab02be2f94a654b1180e601c476647598eb22c426bcc05b1af12c4613c8b1105422cba8d2cb7124114356054867ea00b05741ce88e099f70ccc19a850319f53b8e771835906ae379a1a3c34714650f0e1e192e295373894528ca9b1c510d1e5148a51068e294a7fbc3ad07c50d5630e83549fe70ec40c64fdf948a0b9c53b4675859619d27edc3a70cfd3d462b484de9d3f40141c590129d3b38341098e149aab018c8d24b4f84261c4254dc3451fa521e6a6f8b4f0fdd074e6ed8e291ea23fcc0e982091aaa0e2c7ed83e307420eb47e9834510f200da459c8b3153622926edc56b09bd08d62da8e291fe6074c74e808d040e08d2582cb051bb538b60f684de9c571abc4344d2f87ae232263dcc7b07360e747fb4c7b9d460e6474f490ba5264c7c48548b191620e6471648b19fee0e247ef4401880231ea3abc3091a5d166e50c8a3105c2292a26fc4df1f2a22c43ab91ad0f7e40dc52444df9f2a240c95a875703561c6c89384df1c563e5495a8653116246b42cd44df8336137c3934e2b9f2a22c48d68e2b149122c63ab8f9506de0db41ee87bf213e169c81a91f911611d5e7ca92b50ca61fdc1518757206a43047ca8a491bfb38ac86a8ff08eaf3e5495a87f70ca60a8c7ca833d0b6a48747ca8dfd0b960f741f080f9256a194c3ab84c701a6443427d84fd240e00543db91da8eaf3e546fe9035256a1fdc07c91271ff244c43ab80ab21a64c3495a913101c6172c1ee890324fa10d421b8693221a3d8c27e82d106fa209ca6f521d9fe24efc7148ff31ea2143c1048d550e21486e2fe86050a1538ae1ab83591c553f7669480749b1f01740444a499b1e2922449c8931481343e687850b10de3f72907c95d12ce11a44bc51e78b4e46727cad15d01f10806100807498cb07fc28541d383a6) (ReplayFast.packedGroup 6 0x2ce04a80b30bee0dba112d3d70919070e15a8ebd1ab61f142f387bf0d3e070c285881d108d02ce04a83e107ba034c07780f101aa03340598225055a434c125824f0876141428384ff0fe21342112d31907c245e415a8287044a134421d90ef2292331c1968367003e240c08b805b05a508968668a1706da2c3c08d805b263d02ce04a82250ad60db40e887690876033406a80f101de034c1ee83e10b6a3fe44818fdd01660fec19689f9003e116c1888cff1d8d116e80d90271c72116c81140b38ad6240c7fc836d1f2217d405982d1022e125476340b39d8e02cc62e4225812a03bc8bc82b512f60d9c66382248ed3025406680d501e203bc06983dd07c210d426883bb13460acc156856b06da13447fc92b51fba05847c885f50ed2124462ecd070612363a4d1c0ef139208968bc82b50bee08924bdc225235a1c7a488c8651205025604a891127ae123421f49118ace3742391ce791add12362e5855f0aa63af42e38fe30b424ed485b87c4882300343ba4225a56a40ec14a4095887e02544169179044a15ac2e08367056a4b5c75d8cc7082200448a94225a2f210fc11290ef256a46b42e28d4f056a1f14455903a812b11041f09179091a15ac2a9855f0b820ad496b8ebb01c2142c62e8db3012a07ec51e897a891b0f747fc8723091a45e421f844107ba0f841e4829709a235941fd8e0918e60ab41b690d3063208248468ea512222a3c11389a29d4b2a3c47d8227167138263db85a7005e214a639c7b707ba0db419d84fb0f2112367fc83dd091a1c8e0cb83b923da421c88e85051fd912368bc843f08820f8420984d11b66359424683fb0e460ad44bd91e718e640ec8604723920645e41f0833d055a40ec8698f6305a20c447528723122125ee0c391a51e4238244bd88e723ab088449b497b8bda25ea8d2cd6f1c12287a8bcc56722f1462e1ca8de8a2f34ad49774495892a0dfa04ac5530abe025255bce6303aa3dba04ac09509a22adc8bc4e09844608b45624b7396e607840eb8e089fff331c7ff51818ada0dba7e1c1b924bd3e460f48fc2990b3e446425171a37a414410d502fa05e087a8a6c6bf050a4d3c9598309077a516a33cc67905ed313e26d84dd189d450e1118ac89fbf03848d34f618c9646d25f3c051039d1b6628986d893472eac59c8b8104722b145fe8be717021f6c4d1925c9c773f7c50f4b0d961a29da605ce3b03aa3d6a4fccc0b13f212a44fa4f219ec2232204ac09509a9237e64d88de92f3065c44c476986221da44bc8c0f044e2a3a752c76904f139e67528f209adf22dc477822111a11c8e3918e7f1cf2148c6b74723a40e49b404687231be14456065883893fb27f41b5490b8ada195236cc0270db106d60eb81b4817b21e405e4407a14e242a08ac115080d100625f84009b2b10e49d440a188d6028255bc66722e10d7e256835e8fe319cc3f84917805a365244ac51b122d1b662918ab68047008c36c454f80b222521a5c34b0a9d44163589142a10f4b5c896836d2362421a058c24f049a02c48a75079855a47326a6d3410c2203846a65067a126469a832c80320af211410e50538456246241cc1ab0e3620e2827c367078d2e165c2836e96e3039c5b8497392b225cc840502186da0dbc1ed833a93ef10d44fb5015a0ae03ea666c031199931e661f824a981712d463c49dd80ea01540298d0693ab302c4ea89dc9097212c17b4215842a47aa801c2332965302e25584b51815275625489d49ffb066c8d8497f983e25fc53d4ff7a3da0872448c89107cd3fce05487c49e1306ec7844fe98376214a7e4c6232261189631282b49f4b0b1417b4f9d802234de68d85051a6d0b1e14382c70d813e46180824a9eff07e47a54e4195c20d147d2434386b239041a18e509ee342044ac85ed1ccf4754a4c490d820224324aac9550106021c19a42498fea09247a54b739cce07547b8490d921a2dcc27d92fe9ccb05dc275486f90de48da63cc4ab18f1022601d80889cb751ec220441d9cca107472d4f5182964b5a79fd1eb001a454a490c92120423cfc12d8fb69e97200c10c4f09842a214a707c1d703c2383a781c90d0f7d385e03689828e47097c13685191e963e7c3918e1692432484133825f1f392486781825d1e2d24464bc897b12220b0449049e1a23a3fb24efc00f0351128e2518c250956277a251c4a309622782760c0731131213e0cd904e8ed3517c42786330ed23aca75cd0e9199a41e406b49f795aa27da63fd1ed0431260663f8c1704662602259c959096622ca39ec73d06dd2b360cc81548907120ca2f4827959a209c4a2822f12513ade0808b7f1fd1395e0de82151e4d30a65e98c29046624f26aecb3904662d9a47fcd5d11fe1352725d25f01f938fe0388e2d80e6007a4d7c07100e626ba591cb47165e08cc47849af832e212444c42db96462cbc16d89ae9bb7478486592f093a32e9416f89d09adf3adc6ee8eb31cfe14440138ab68c4b18943e246d7a28e1b5a413c231045a2f6a3b7d449104e307c118876e921b04045b987f5121a0862638c03125f205b2632c1e522091b5e3fa85050dad3006264887e816f08640be8183016d2fae0be817502a105b610d87f504321adc3588803015205b24d5d00f1017200c10e4353a63e33d41c1435186a60d5c1a883591cad1cf61ed8fc286230c444d5880b0e79)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x388474882cf1f7a28f41048f7d03ce3d3c109851d1f460d4c7c983071f7e00bc2db8e37150516de1a9816d22110b3e7108e911f7e0d4c29d8fa3041200bc72d89030d2a0b3c18880710e3216dc37b4e5b9f7e16e41a98f93060e2cec71bc2610b6e3c1a710c39d1f7d28d60f38f3e86a738841a983591f6d0d4e7df83530b6f0e741cc838b1d223eec5f68faa86a73efc1a98fa3041a38da1a9ce47005e13841a98fbc89c307ac8a943539f7e145c7238e2106a607947a785b90e2208241098f7c86a700bc16b8791041213f40f0839907163eec7d5805925d20d4c87680750b6e12fc2708a349c8f3efc71bc39d1d21030e21483590185383e707918d1cd9383e1ac835b20e5382670482eb05d22862704c98505ce261a6bace0f1eed2aa66ce8aa89803402400c8d6682b72db4306815b0bb245f25f2cb21251a2cda332c66524192b9e2ed8d4c81671a6c0598b269347285c2e2497980e23b023e5c5590aca476a135d04f215d010e02187cb05ea09ac8e981e7041e224492f947e91230f9c7ec47cb808601c4039819703d621820aac0cb1ae9033e2fc87a680871f2c038807304d60bd48e989790a36010c0a5813f2272055438785770ae214ac06789a3086e13845c290ed1121268e3e58043027e09ac039897900e2055457340cf819e2b9a0aac6010e32268a021c7cb00e625e403880430c963b32021c2f504d61f2c039897917ca146c03891d30e1e15dc9e3857122fe153c2959163170a0f9c021870b02aa007c0ba83c721da199c2008ae697cb3d44926497985ea1f2c039869b029601c44bc47cb85ea4574833454f8d162a843e5426b9c120bd413588650d32132434a855f0aa615ac2b3854f0a16176c8a98a3d001a424c5f2862525b247ac3d68fe297cb440c0e680c88a9f0bd413588650d2a1a64264856716d909ae8e9826b07c6153c2b48be48a9f38242a78a3d1801153e2a791d304d60f8c7f18f3e8a9f0bd40649177171e4b8c13582f523a60f8c6ad869484d7382417a851d0cc209ac3c88bea84d70bd470485a50a9e13248618e370a3a09ac2ba8afb0a560f1c2a590ed041d38de42891770d2a1eb496c80c88a9f169413582f50d361a6443f851b1066153c2958f97078d3826330915c808705f408580429b9346140644db38bf217226c8c8511205346e3ab851f1dbd0aee0c182ba99a7118c22f86af093a359a4adc41322aa256a649c4e7088128be27f84fb145e346a557d0d3020649ca4fed25f155d255e1ac8dde9187436c1f1427f84fe06ac92f482b86e620aa45fc9fd06dd16761ac8de888770d9c6e9437b887616748a4837b276907d62bf81f4907f36446498cd28d0b1b1c34247fd873220fa3d6c5c11a32450203ec8c90b8a4f7c03e87fd118901f603e88c927be171445f87ad10ba0c54461407d919236cc8d688b50b8a1694460807d0b2a172c1e493df21b622fc4618467242e255c45c4db3a22617142d288c1235a22d42e583c91b66226c46792b5117a4df49a647ad8b4e22d417f8595119e172c70487ad1b92226a704c8cd0b4a23042ca83c90f161de422988bf07c223223d6c8cd0c2a1b0c26d87ad0cba231c77a88c89b93233445e85a7116a16944608dc9054e22da6e4c5cb07924d346d9c74f0ef21f6c464831b27be22fa6c7c52b06ce1e0a6b7c5c113ed1c76057871c910312dc1fd888109d61abc9b34b9784f2119c5cb4bcba63a0672330c1eb1add18c63308bcb0c6135be0f380c899db33b45244d6da14a4caa580c931127224644958b0111ad317684a835918b9359656d8227129133fe71b8ad099db0c545044cc785fa0be45bb4c73a25a066c18483df033646c419a4c5d8682391a095c19100da04aa605cd9d1a612f868508ea896cb302c0f081d71bfd27861ac8e3c8ceb455c1dd84d08c5b40447ac86d91c69039e2208f3901ce27822eecb650cea1b0222bc4570a6617743164b9d826e33b2573cb7925c513e627c82c8942f1ac434a49f9830e10c473949c188da05a24d1c0fb0c961d5c879497b8cd21a52488c8970d16346219cc52f067117866b6862485b70b6c2f082e51381212e01982c8903b079410482188fe32f4c5c482a118551da6020801e8eaf13ec573446590f21192058c5db01611bae4aa8eb68d3f1bac060467984be40aa2face6f04ce37e22f0d46b139912565f0912b0c1112361a88721067d116e14c82a717390cb67618b1a859347ec013930e858b03e48ae910d09f64052112c49122bd070e6eb8dc882c3058477683991dd105861ce839b20ed047632585e081ef19ec0ae40d58e32211c07b405f8606395461f805f059102ce35a8694812b02cc416809522f2244434a8693086a03c406680d5263204742b582ad256a17141b6941b22621d5a08ed31901e205344e482b5050e41a42fb828306da1dd48a680150612091408e40d5a2f203542b5801a81ab0254077917908b502ce04a80d50386034c98c80b305ee0b14683892d01e203bc9d28fdd0bee0db495a83091daa01740b082ad21a6212c21d416181a6443427d833b02c23b1a0e1c09522f20cb49eb85cb0aa6157c11281c306d50cb61f0809501a602cc1ee832d1cb603bc07880d505ee45e41808fdd091a15ac1b6849512063d8c8af8ec6892b0c0408d805b21191236077845b856a17dc4bd432d886a053433c90a71095) (ReplayFast.packedGroup 6 0x12bc0c485e70cba250233ed47702660b9c36390db0e0219f41138195144a2674569806d06bd1c0652489650bd217b489d89970ad2193233ec96514922c4436d8946878729244b286db1dea44ec3618677210a25945248d4f125204cc4f389cd096a01b40c8819b172a182c5e9867d017e2e8409886650602436408d87010c261f4c00d83c10a763ae48c4941d078528961138a85044e25945248a250db62b62512c2270d960a9c5128adb23a620dc4ce8aad00da0414a1c84b10fce2b3a512c965149218bc0ca82270bda3bd44ce84b5144920de17888368bcf25940cd84eb0942484477a8a490b6a44ec5df82270bce2b3c56d85eb144a2a125dfd13b12ca066c27584a124223bd4524893d114e25242f58a2511e11a8e17486cb0d464d32512c2e90d960a9c96686a383121d2c35187d3144a006a588d477162225045cac4b722cd2c4609985ed05ce0a9ca3b865d095206240c990db114d2a4e32e8188944b14ec31d49dd9492259436dc9970db51e8e14c8906826704cc47842fd85fa1b0c30b86ac8ee301ec083837302561bf43b8879707521a943d149d7856619524c0c9030d2617f42e443bf81c634a41df495b9c12292c51282e513291186230845f0a660cda48bc4132371208697484890a0e32542078c7d015d1ae628e8bce8ccb3d1c332839d1cf919967a3866507163cb2332c02f00b23d1c03a83991e86051444c46358a26078469d90a928e518b61088dda807b19842e5403983561c6c3db8039007a3ce22f3c9d7044e2672148c1830522414224fd1eb0191093e1bd85e7093e021412781e5034a08241068c710436471487191390b670acc305449f849e156c24f456182961a6a276c5ab0cc9093e042837b0bce093c98e84ed0cee02141bd85e7049e08249298101034a083401680d7101641947a593bb07fa079c0dd884700b2080c188877520660f943ac8f0089db02141bd85e7049e0694104820d005a13b400c8059238a080c64580d720ca079c9dd94470622260431a8439021113b6042837b0bce3c34127c55b026a04fc038884906122082042c55b005a093c88680ef01e213ec2768917010a445498e883c810b093c04282b10ab603c407784ed122e0dec104802d0bce086c40186b71fe50216106824f01de00b42ad80f11a5208241bd91c10bee443427d84fd09fe13b4308891720a2390c2ad891702fa0b346948017010a00ec04189b90b660db434d84eb07020fac1ae8cd30d72256c5d98c2d16820b8431644ed8ab6093c24fc0f1005a03bc0698fdc849f0dec104820d005a127c0548b0f0f2213fc12784ed05a61ac48ce85e689db127c01680a9041a0824587879109fe093c27680e10ab605c47ee44ed805a01c494991151c55127e01691532382195424f425584aa098c167449f841a47041bd8209224e40d416685e71296086410e8635222a285c3b7437b893e0dec27692b523fe240c10480c9222a156c3db9035237a3b72276c661005a454a24fc5f70b96156c01680ef01e234a48718f0d026a2124065818d061202041b684eb07c50dee104820d0ab600b4054837b0bee240c07780f113ba34a4587801f25261eda1bdc0c9224e40d410680a9041200b45458839120605e427682d32686094412590ef0ac22c3c34a84ff07fa395424f8247033613441bd49dd805a03bc2ad80f1041208341568a931fb9179e2f3916728fd1be64ec900311491ace2ad802d13b9179e0a58d5302963d44106820901fa0694a3f8bed0296156c26190e31cce12cc02980550336395468385e72162194443587fb0b19179e4ac908112e617b47e7455b80ce0c1435d86bf06021ad40c28bbf1e0e026c104820d0df239945f68d770d2a163421a80fd0bce2e543598461034a142c75390810622156c5884d778d6a0c0418286951cce268418889590be235da732ce651e9d1be60bb8f4f029613aa359c6f925aa07ac3594f5981564c927a7cf071e9d3d4698e89b89e9f0c14a3f4b11962235da783c6bf0b8a17dc38d81ab01912efe35f91c1177e3bb633085c49aa74c746c14bbfa3822efc0f592dc977f2efc1048303213a1c4638d830106060c1410589590e22084c6a18d331a8216e411c8bad044e4c42388c303060a082c38d8ee90472323c6ab8d530a1e16e43884ee986020c1455a908f1555275e4ec89d7274a273258fc279163e0a8459f4edf860205c40be810f19993b361d090f89c97065c95644119c96065c7d9885708223b348f68edf043e403c17d4edf90ae03f2766d09f06d9104642b8e4b1d820bd420992d315224b5c1dc841115413b0e0cb89789d83065c8ba8ec120cd392e76191a701f242e442b8e4b234e155c891819723da4b5c1dc885706d60f9c86d91c70976102c22482fa9d87192c07c4ea9895229da2efc5df129f469c06f8197135e3d122efcea91d22043c06982ef0bbe1c34168866d152222a22efc2b1032e253c84e85df0c993aa67488ea581a21382748ce9121320bbc73c4e91832e03440fe88609cf3043c54982cc9cdb427429f4e5b95ea466a723c54d229d38de224843f1855388628e85b6881310248b091b0990b0a1c6424977926625da6e4d2410f9927f618289fd12aa2b5422e4d99886236625e7c1e713951bde21d81e9020247aa2dbcdc90aed07661ac81d886a700d41a28bce859f0b3c1068e46859f)) (q (ReplayFast.packedGroup 6 0x47ac1088a3d1cf637e40058021001e3bfc0278101011a01bc3738f2b0e2a0e042bd81f2818b049c2fb80c50cca07ac51e8e7b09c2004410786cf1e7a0e6c15b41278bee37e40f58a3d1cf61384007800d0a3a00de046839b006e3d02062c5f703d614642f48df9006628f473d8f3d1c4e02340ea8886801707ac51e85f7001637e473d808d0189048628e81eb0c960482062c5f7001607ac51e8e7b018a3c740938f411bf21384007800d0a3a076c77f80379a2a3cac1cb90a7091e3cc41d083af25da347c79280371df247ac8bf8d1d230900de1a281d5006e062c1a941db83d628f406281ef041d03160f58a3d0bee002c73d8df91a2a1384007800d040e3bfc795839707363cc47a08d8f1e4a031477c8d3123d604048d740c5811a075429281db06a5002e270800d03d628f421d800b018a11146f48b61268a22246c78e52888b097c04e87f3218e048e3ad87d6818b07ac51e8123018a1112090d1b50d7a1c3c2a740c583d6138400685f700424b5c21d800b147a048428e820f018a08a410a91eb15420712090d1a31c79031611b80c5024235540e140c5813a3ad42ce8e8504b610a401981d50189048e00582370bee07ac96b84e1001a28f410381231de237a40f886910d1a43248f69167237a47ac74281d51e41048e103851d001608dc21d85f703d64b5c2708021001e003451e8123056e39bc1ac84f90a5a34c48f581010f3e061a15bc2070a3a17dc0f592d709c2003432581f10d221a3415a90c923da46f48f58f731cd202340ea8359155a52c446441f18c96081c28e85f703d64b5c3048f611e1e17645c7812506d618940cfc45d228d04962e090b4801710ec270802103d628f428e81f1024a0b3c70f8e8f15b2192c2148123040e3ee47bd8691152e067c0278609086617345c78fb1013e002c7d38367072e3eb2092c43b0bee07ac96b84e1004200440068a3d0a3a34dc3568125040e19f415b86cf1de213e473746cf874a0bc420b44f99ef23e242148033011a0754425804709e235b436e4125824a10ac222d02d02423bc2215c6ad0bb6105c34586c1107643220f8c43b03d61384008800d147a07c416b812115b237a42ce87d71a6e1d7c74286e50066075401241f1887607ac2708011001a28f40f8842b15b238f475a89e10a3234dc7ae808d109507c621d81eb09c2003451e820703e20b262158e1f1d1e0d6428c808d072e0b2427c8fad006a1bdc7d341f1840e10ec2fb81eb25ae1384008800d147a19f469b86ad0d9e37a470a8e0d1d3a07c415bc33d268a22241d986c083e3013c6cc83970eaa396472987152156363c0f88e49056e11148778e5c8d9f1384006801103d634dc51e877b011a1b3a3bdc59d1d0a1f5c01981d5154d1b3e21584f90b3a3a1428c884a89f310ac1ac851909f210ac1ac8519072e212c559838d1b1e3d9a21dc5f703d64b5c2708011001a28f428e8e631dca0484091901f20da02343678fb50cfa34dc7b78ab70066302c83a8e270a320e5c65a9059067a4d1421d852b0ef5302e34884168d9f07ac51e8ee50242407c1038f87009e067c731851d024641b408f84e1004200342fb82370d9e41d4348864b0c12175c8968f628d9f0274772851908621b3c1cb903920b2363c2c74c01867a15cc29593448d9f00d41a286ce979f040487c4bbf80b20eb403a83e309260dfa5c2c3ad21f12c460f5923c8a4b00d429281d526552b6e1f1809507cd039e0a2805909124ba44108c950a0e039a092cadb024a04847754adb9d6a048c8124ad99f4204847474ad38ba2445a559ce5910963db2321c4130c861122556cb8f230a43140998183233d2a165e98a4f045a24f2524cacb1496088c49c4a25886236e4217906e93cf12244508c0093bb0d6478b499d970a14741b7432b86560db2314cc530aaa099c3144997853208e41344965860618ac3ea48d98a5a1fd2418c8330d31196e2ed8dae880f0174040838083eb02a40bc9341029a101c0408d4c838f052c6a9404d8716013432d8ec8809b363428b824f1e52412c01782091f0a15fc3fe8e51225a1ffc3aa871503ea05cc38c80e1009a07cc10882131eca07940e341f59e52145c8258e510ffe1d5438a835904123e142bf802f234e01d4106804d201607d40f982b70572084c16d8fa91eca31941b647fd849e03e2245d31d1dde4c5424583bf02ea139c1f583e30b4a43741e347eb86b212622f2c6b70bc91c06289947283b3009c0ec46bb872a1ff235ac6bb18151ab635b8c8482ab03740aa42bb8d6e0aea08bc117156519f635a91048a6b146c29a45e7860a395a2f2c6bb20e110762f2841c8947146c418448187b20f3c61043c38c021a4a17fc4b709d504ce4b28a4902660bfc5d885e71ac90bfe4b28a4905fb198400d413393ba24a4099896505fe2f6417e8bdf07822f448e989cd03361f9c9088bd317ae128c05f877085ff25945248d4f0792171a17eca4912ca1b6c2f3913b0d8625941e18bd70952197426c8abb05fe48541e083c917a2167c69c83730ee61ddc3cc82fd0d5a12045bb861507da432c67f45e7826629244b282e728ee19f438085e7044e06545128acf15a612bc41287eb0ea21b6c96682a72275179e099896528ee19f438082e711b224f425789dd22760a9c90a83c1079224ec2f38193114e3bd44a0882526fe34e22f3d13b127a) (ReplayFast.packedGroup 6 0x8cc50140f78aaa03dc629442d885a0b3c1338def06b63c12216c25b04ba1992181c00f0605105e1778126871307940d281a30315044e334811286a7215450b430b8372494c0fc886882b30664262917516d238b40ac43058046065c436430380323dfa180c19b10810bb67f4887285931bac1f142b78ad64ad213bc5691fdd09061d68cfa83af049c188408583360faa037c06f073a2f82037c1d100de021412081d7056e3764218802f25a635d2120c08500de07446f3802f25a635d412784311bed021603781d11d0607840ea802f25a635d412784311ded01be0e8824104ee2d9403782b71bce02146fb42b783a2075c6ec80851bd909de13b81d7041a376213bc20d1bcd01be12081d104ee075c6ec802f04121e445f092d31bf613f42dc838b073235d42bf8bb91c022dcc33d806f00b233747024277848207447058de7005e2f84969804d073235d4104879100b22dcc33d82671c2613f477e821321da2a5425e8a888483008c0e88e8303c20754017820d1eb63dd40d492d3041213f427f8d751e9209047a683951ed601341cc90f921da2dcc1d8931f23de31f4128424983ca28bc0d4424382fa0ec426f41bf848606fc0c0423b8d76410c1c4905a83e7008c604860a83e322c40bc41a1900206820e0d19f01f904ee09d8df0836b1c5485281b48277277478e851703e63c6c1ce85b91ce20e641c582091e323c4c77d813b169e3bcc01c81e5042904ee78e81f3073a39c41c58f1300b204ec0f681f08277008c78e839d1ce20e6478c838b1e260e5478a802f0f56016403a813b028a082401c8215047609240e080e51f5e0ec431b42499e3a07cc78d83991e320e74738803907163c4c2dc92f1039e3c442818ecd0c6908ee901821c842b1e4427d84fd179e072a0f9cf1d073a39c401784e101f107c677e809283bb10b433241db83ce45fa0e2c8a1075e12e41f141b7a6b21c020c5c1f704910616256865d020e064c3a787490e0a1d143e4812f23be0e44342418183fe07f48ca417797f216445fa414789561602093c1f7059a05f46e4411383ee080c16981130346007c090c1bb1e95031e2d3917a818b503c1f5409d801a005444c409b894229345028a4f14b6286c5148a33272613d452984bb1311008e04e83050602008c980883e8127032407e4023804632ec1ce8d4280471afc011853b0b8a1c6c10985230a260c04181830512b23ba410582390126321c6538c8f26361fe2049c6bf004614ec2e2871b03ba0d6c046809b0e21008e38d8301060a008c049809d19d20e346c693011a82084c651808d11a22f8c46a409381264b72060c2df1231008e04e802319920e746b84023a5ae03142ad93190e360c0c182851d0bee443410386610416256406380c1004609dc14c8d33191e084c04688d680471c6c6a58d3500463242063c71b198632fa011c23b0045031606280671b95031604e8ce881831c6c5968d56813b156c96b4093830a05dc558406f8f721eec3d985110b9e060429e85f2809f1a2c02840378fce51fa012c7b71c8d002e3c8820e80130acc306400583d628f40028de90012002c012839b1cd1009627080110d9e013a005c1eb147a00146f48009040e329c01b800b09c20044007800d1cde10c48908e53072e39a472c802504be387c69b8e9d1dfa01bc1d8941c80df01bc44e81eb130608b44cd406f828e0bbc8f1828518f10096270800f03d6009477e8722801300140f58a3d006e002c2fb8e3d001239bc2fa8431004a01bc4c2889f045a26b2037cbeb12fa43043914025806e002c2708021001a08a455c827515a6387a004c1eb147a083c0028e3d1bd2329c01b800b09c2008400885f70a3a192c00480251c3e027412d80c70dea1d0c049906700de2612049c64b03d617dc28e917f02420302037cca7113e024c1168e5905da19dc092402588560e9420b82cb0d310026209841f0c1a176472e4005806e002c0f584e1004217dc004802500de0014093818b011a03120c5cf6f124202340ea88b6824f0024012806f000a00dc00581eb09c200840068a3d040e049c0c5809d088a1d4c7b78f870de200cc185418b85923ed2093d07506b213e2002c64b006e002c0f584e1004214743128b6d15f6104c19e808d000903064df8b490f8901be01285f703d64b5c01b800b09c20084008851d00de1ab404680c520ea10ac1d284170d9e44e43b0406f89c200443568025001217dc0f592d7006e002c010800d0a3a1464218808d018a3dbc55b8033150e32d482c833d268a300429583b31fb615d2012c00903d600dc00584e10042004451e8ee50b3a3a140ea80330852009457e86dd0dc613c428c90a5218e3bc40db80c104ea027484d8e8e801300dc00584e1001a07ac51e85f70a5a08a455c91eb04ea0024772859d1d1e10a437d809d092e3bc427990f3047e169c12d8eb5040e3fda004c4e1001a2ae401081eb001600dc04680c51f6a28f43968009041e01bc37b93450df503161ac8429000901be0f58a3d1dc241d4027c69103e1002604684e1001a08a40f591eb006e002c01085f70a3a08540e2804f018a00160048047000a001c34f806e80131b8c37090c70dd2002406040c5867a4d144fe8c00809f0314713403783d61384007800d147a17dc28e8df91cf600dc02740c58bb2170a027c4e1001a07ac2fb80c51df2))) (q (q (ReplayFast.packedGroup 6 0x12ec26284a123a630b4611893d184a065432e829318560c1c3f88af904ba2d02183c92715090a4e02484c5127a06548e98c2d0bbe11745d98b89258e2d02050c197098a12ec22384a123a6028414980f9234e0a5c07083070bbe0acc22883470892192c57a828900dd0c1e14980a1032e131425d84470092474c30584491c6e30b4611893d13522d02149c0a1032e032c068814b029a0a4c077887d100604ca149c4c523a6426414985df0fde3abc1ce901e85272be430587591fe902860cb80a1029604e414987b306a209042c742938142053402481a105260c1c2224293867e052c25d819701de126c43e40a1832e131425d84470092474c07c91a723da037c2468177206e42e4050864b089204b614990c107dd0286896903723da03e4096844912d60fbc56f80a1044e25821f7c3e524be26820bbd1a701be12ec8e9894f0fa901268e984c5097610641f783b901f20a5c8d380e10092037c0cb844702ee177c3ea90370c9611244db8b3282ef037c246912d025a11245fb859b112a1ecc0bb93f717e9166e5fc896b0bda2cca096c6070d761ba481b404997a62f545ef8bd716ee012409686190f0a2e843e785df27862f721f7c19723a612ec20c80d1029613142cd86a30c4603ec06f844721320fbc0e7860b0f1a2f4c3ac8a7e87df065c8e984bb083203440a584c50b361a8c311844707de1e369a2814b073a378a1f7cbd317aa2f7c5eb8bdb07de1644831462381f6037c43090350e5a090479b87d48b37065c077887d0296106425d9215093732542c74335832e03bc06580d10272212c04083090669111e6cd91ed081510260cb88dd0811106625d899f0832038c2318d110772188c70c44198f4e0a5c25d84c523a6065ca0a85df08ba0acc2cd8183081621b4223878d136e119c601892f17f62df45208ba70be2011417082390936106470d49b797f22fbc5f88ba518ea2dea2cdd21507920acc2ef84bb098a12848e98197234e21f406580d1029605349918803192a02045808b190b364b4c270864c8b37191c24187ef0b3601146ef499f897613148e98197133e50542ef87d501be00ec43e499f897623760718197234e21f406580d1027200ec04087f308c2141470c440981c6117c231862308111e9e07c84c50d46505490a91d308ba177c25d819701a2052c0a68861002a26dc0e783e50f4e1954441d2830be62a423d3d4150ea2070c6ef83590fdd1e3659a846716651d4645083790e6e17cc30d86508e6f1e9c8ae41cf8192396c0e78a811a010efea3e8367210d030645280c111dd0a4e5048569134109de0508293141202841df827715dd1a8e0cb90fc85270acc50440a1934202849d28aec81432bb40cd88dd15e22afc0ca84eb0942220c050899f23a612ec5798aeb0cba2a249c0825d85ce0622050caf113ba2afc5048acf11ba2b741e8819b134213ac250888301422ba4071825d15e6484457580f501721dc212ec19527021a8a050c6cb11ba065456e807b159e0f44235831b05262a7c90080a10f1a1e1439b87510f9e4974186825d253d0a4e15682931fa527861848dd293bb2bb41df83c115dd0efe1df8abe91070a9c54446bf91061afa3a1c54f0cce1d0a4ccc6c5254d262669d803526d526165a4853910610efe11988dc8047008c1df49758046279a245c0230915208601188208857008c215412580460492073c02301cd258e0118d789223008c68d490580462aa2458c0231add22560118c728673008c19c471d80461c723d6c0230f5922260118b9c910f008c66645dd8046177243ec02316d521ce011891090db008c63c42c780460b1a08ec023023921a601189f69097008c593484180463ae21dbc023076d20fe0118b92906b008c86a48018046343a3fcc0231e71016e011805a8fe7008c81e472780461c9a3eac02316950ffe01183fe8f77008c6044535804614d23dcc02323dd1ece0118e608947008c25147b1804647d23cfc023187d160e01185828ef7008c8e14761804640723a9c02316291d0e01191d68e37008c5ae471580464112388c02323e51c3e01191688c4f008c3134701804644d237bc02320d11bd601189748de3008c75d46e98046381a373c02321691b8e01190828c83008c32046e180463c8a36ec02320d51b3e01190068d83008c6d146bf80463c9a35ec0231b391aee01188948d3f008c5e6430980460c22342c02310f914be011852e8cff008c4b14637804635a231ac0231acd102e011840a8c13008c33f45f580462b522f9c0231541173e01189988b9b008c5ba45c380461ec22cec023198102be01180ae8b03008c3ea457f8046347a2b5c0231069156e0118d188aab008c68340a5804602922a7c0230d810636011818c8a7b008c3338cc0835b172c2b390c3035a524c1eb83cf17a106b60d692150b963f8c2b48525958a088c52241ad8b9615a47f185671252356c292849f11ae22f4158913f120a06b41ac8f688a4b172c2b48fe311ae22f46ad849f056244fc48281ad1c05127e8a9800d093d0f165c783c48a47008c8fb41dd885e0772288c02327922b5227cc0bf0bde199208ac01916da183408a838489eb008c6bc8204895b003c99d4497a68603e222ed193056218848b38a1103363ecc32889fb048a10e444b444583360cf471480fb19f2037c1ad83451fe21c847e9443b8456) (ReplayFast.packedGroup 6 0x1e3a136cce108ea339421184db082237143ca87930dca1d6c13683c519d509b6670826d1962030c91785f7191232dc0ec8cc488231044670447599c2104467084d909b611d4675851309061e3c3c9877d0eb611ec66d8415062e000c1f9447b84da32c423d80c28907030c1368cb119c2136c238841519b611ee2ec8cef19aa0e2c678447588f6333c670826d1962204406184db0a360d9c29584830f2a11c423a84150c5e336c458856e890711ec667852b10220d9c061851b04da32c464484830aea15cc32588b10b820324251819e8907009c37281d1009600cc0f38cb688f73224670834104da32c40618027058a1d9c372930507f307448e040a38ba6028c1fc446f86ae44f2213c51306ae4cd418b426d84da10a4670426d84da32221c8c39108f51066640854e84db136c670835908e21e4c3ad87ff0a2e33c2073c4dd09b632aa061c0c304da093c061842701ce111c20c84091b69111e68683991a2d109e0618ca1073232a2204c3991b7509b61368cf1073233920a7cd170716340a061c4090186039c0a78c9f004e11bc6858447084e37ac6cc8da50eaa12248559101058a0eb46bd4427867a0d141ad8d7b084e36da237cdbb07162fb46c4445d804e00ac6464427875a363c11283e309ce0c220a7c0e7029e32a41c580e70a32109c1fa814f192e102406184dd19322fb41d68b852202140c6c091230b5a31220a7c427029d0fd626e84db068211c43c7879321561d6c1fa44479b7611161c58d88883310c40a7c4db029d10461ac8c88881309b4670826d01ce136c2138c89029f1f5c1ac9334818710241368811101e039c40c80c3005e0e2c972880c8187145408f814b029e206c34b826701862012204c80f0732204a136c26d07f70e74407434d8156335a136c39d04d90d1e26e8c4f07f63122199c4dd09b60d3469f426d868e039c0148dbb084e10241c68dcd1b2609b46bf8333195236ac1ac8dea84db039c21384db06824cd4136433389ba136429583ad19520ccc1ac8c1d07f630621a3c39d00520d1c6bf8dbb067a039c213826d0eaa42ac1628ca8868f0d9c2088347073a3732208c0e7084e10421a3c0e700520d1c208c39d1b751026213834687eb000418f434789b60d1a1f7c39b1b6a0d046be43c790f24a5a1e2c7dd19110e468678ce6868f0d5c237826c86871f1c29240e781ce375219acce3013e1b52073c39d19ee0e2c0738d96858b137426d8035068a0c7a073ccad0732371c017851700b201d4403811f029619940738db10fd636fa144d131246e066c8b386c12429097632f8ba883fb01349a841f3809a41720e7c91f16662c9416e8b5a80933bd402481fd077101260e791c7029a47b48e384c523a601249d281cf029a07cc12e81970816112212ec049238e4e9426282fb009207f48d380df135e25b425d80f90772073c17791d304ba0b140f58288858b037c1ed865928b6448c88f854e85130dbc024425d83fa012414480f883fb073c0cb814d09d5073e02491d3032e07f40d1825d01a6032c1278d05238e04e41628015060e083c87e947d049e068c4a993a501362dfc0e7890b12e63a5a183c0ef12c6083a162c04903fa068c12e91c70272065c424886106120a260f5836c84bb065c8ba889883fb0124a3e8197058a07f406f80ef135e424a0fed1c70092065c2d680cb01a2093c09c915d06da016c10741f38822182a0e7c60b15ea1c6c29190208137200c0fc809a82ef473c2d64073832e26bc0388073061204d444c412d81be26ba050cc5d206d012602491c681371c640c64049898a12ec2048049129e065c02480d1029a026c84c886103fa39e204dc14b032e12ec05081770135012604d80a1032e12ec024814b025a05de077833510fa0fd464a8956825b04b4262804901a2026c05084bb23a6065c81a80fb2132218406f848d0faa38940f981cf02ee0f920f9c20108da2e5a0bbd0b10caa1d441e3412d898a01240a580d10136028425d91d3032e182c90a845d025a03ec43080df039e0f940bb875112ad05de8e984c51106182a096c4c523a6182c06882b325a5012604d80a1098a12ec02491d301f2469c06f848d04ba0f9409681770c1603e442b8af509ae0a240f985a700de01f4504822708ce282a0bbc6610c960f12096d1a701be026c0cb84c50976111c896848d04ba0f9407091ed01f211240bb8661120a04b415a4177a34e037c4d78197098a12ec050809b02ee469c06f848d04ba0f948f688e1060e0384223886d10b21712183c4fd06fa4d141c8834284bb09741e091a701be03e404d8197098a12ec22391d3091a0a4c305844903ca0fba149d1a9234d09761e091a701be12ec8e988570faa3adc07e409b85260c1c159809b0782209a04dc2930bbe0c1c0cb91d308ba0d1c8d382b3242a097426284bb088e392c22482970792192c57a84d70f760a242d3806f01350d1e8e982930bbe0c1c3f782b3242a09740cb84c50976111c068814b029a03bc43e8c9525a6120a183c29323a6177c12e80a1032e131425d844701f2052c0a687ef082a40641ce8eac8527097405080490976131425091d3032e2be4183892701c20aac8d3887d0526032c068880308d22b44113893e860f2be43ac829308d230d449f8b43185e06541738a92852709e461d8947188a0b9c0ca86c7061a488c412425d8092)) (q (ReplayFast.packedGroup 6 0x4fc3f9400389b6105423884d909b61e3c3c9877d0eb60fc427983168003030c26d8001000601a46d28c9d1b52053c1a583f91a1101a600183190142039c8558755006a030c0348805102a20640a787dd1036108c0558d83102501a60ce81f100d21284047814f01460e2c6dd408f833a07c4034800306320db407f406988ba000c18c80a101ce42ac3aa81c50a260c5c034808f1a15071600181c483e3117400183190142039c85587550186104c21983170a2607166db8d13194a0f146e0419d8156030c2ec843722b20c6401a8603246e1abc0ce8f590d32182a0a7c4dd09b60d04214847106d20fd2001c0031b7632a40768d1708520cca076c24f0069001e01a8d0310423432001c0ed000e145c1cc841300060004061814f08ba0c5c3aa90ab058a32742198ca0829f030c21c84371b4d03b600080c3100a202440c851707161764162880d21561d543ff8399103633bc409400780020e2c003839903e1001e1c58517000200d416290ab0eaa0e640e280ed058a42ac3aa803501461ffc00388211eb2053a003c007006903b60138003058a42ac3aa83170ece1b9401a80c303ea028c3ff826d104203b2136c2c521561d543ff87670dca030c0a78d21111607646af41f5858a42ac3aa8001006a030c6d28da70ffe071c68440ed9a1a349c44581d901d907c601a8c9d1942208464c41c59b4a36146d387ff17da3422003cd8b1a1a016400340ff806a030c410814f0296122a051c0351b6a20846c44007815620e47864003868a0d0464f400189ba136426d80a3082a0d0400083f307e2000c003400189ba136c3bf87810ec61d6c18e831f09e20002051c0350186028c20f841b1a16071c6da40a381461d5485581f08147136426d81f507e60fc400184f3062e0d1464f403581460a240e2803501fe342c20f8ce303eb1dfc3b181f1858a327a07fc03505120714136802909ba136426d8415068207c41f983f1000f001c27980ff063d07c614481c5068200d420a826d0052137426d877f0f021d8c3ad9303063900d614481c501860fec0f883ef006a139c0fa80a31a123694214833319390a261fd81f107de00d427380a3075a089464083090a5e0efc37041f58912325438e41c584da0e746bf408f885e36d2034c4290846343201ac035011e120c1364035806a023c1fd826d071a0e740368069038a0f74144894280d309b401a806d073a0fbc04780a307f6030c26d81c512ce0fac19e832503e2345c6bf848906ea100c1c8895d1b9a146c1e34035811e22b4136808f073a13744f5881709b627cc1f780a307f600a403481f507d607c419284891a2e36ac6bf8403066a00d465441f584da0e741c6808f09ba27ac1fd83dd0512278a0e2c4dd13d601b44a8408f87de071404782b9097e028c1fd826d071a0e746c98d17075a12246bf840303ea309a15cc3fb04da136461b838d073a0a266c983ad1afe07d61a08dba811f028c13680c309b2023c1ce81f11a2e2dfc6a281f5099248cc3488c5f178a35cc201842905720d820fac45509b2136c63680c3099610cc688408f83e2130425f81c507f60f7419e84a104da0eb4244839d0146030c2f4808f0d561a9c3508d171afe100c1c88c6318ce16fc88d8680838b028c13684dd09b231440e2839d07de122425f8c490806345a0e2c4d909ba3144051826d071a07d468184bf189210a46c440a384da028c0e242418c3e0a220fac26d071a0e6c6c541f184da07161c6839d1b25057602490e881db35842118d6281470fbc24d80c307f605741d781f10be60f6c5e1843901da071405141f181862f0c21c826d09b6118c1fd815d075a030c5e18d1082bb03b40618439178607c4688815c83e307d41fd826d07c60d9c0f841f587f6089413684e70612363c0f8c39d014709b40148dab1ab236ec6e680a3082a46ac237415d87f609b426e84d909b631346278c4709760c542088c1a81db0fec13680c309b642742ed934302ba09040768bc303ea003c0f882f3075a0f6c67e846398b20e746d584151b750bce1128381214e13f432d8a2283e3030c5e184dd09b607c48658c1a83e3030c5e184d909b60ec41d68cfd185e30c424884e71ca903b61fd80c3213a4d0c0ae84d909b607c4076810308c6148c61740ed818642749a1824101d907c606183fb213a4d0c0ae824103e2003c2ed82f322b218ac29280c3213a176c1fd934302ba090417994a322b10fbe136839d0736370a179c4d909b6040c23183ad07b615ca120c0c309ba136426d8439086e040c8658c6d189a0f6c617415d818642741fd826d067a14540ae8437219609041f7415d8936030c1fd85152686176c84e81f1001a003c0ae862105e6183c3348b870ea60ebc1c042f38186146c6e6835b1951057619e85db25c61d5c3c1815c83e34d0c2ed817903e20bcc2ef860a8b374d0c2ed909d0a3e47040188a911dbe4a1c15781bf256115ce67e8c6c88c7137426c84db21963132076c0ed001e0174573817881db176c84e91590c5603b429283ad08c514963a983808a470eb467e4515867a176c84e84391786071405090cb0481071644b92e3038a21ca1fdc3fb04d9126e1ce826c890713644fa806d12dd11ee346852e88eb146c2ad859d0ae9109602483ea8823137426d83db13d201b44a643c5884a0cca073cce701ce32921b4c4f106d2) (q (ReplayFast.packedGroup 6 0x14bc1b6423d8aea19842b742178cce07d61c18ec683e307c401880f883e319848a9415d8b4e46b433085510aba05740fa8c5703e218845c383a70ca216248de910f10f60a420fad1ad0b4e15fc32483a70e1e05747f180070cc207d4726858910c6457437841f5a35a169c2bf815d1fc6159c86d81f50b12040446141f5a35a15442ae85a70afe19bc87b8fe30ace2004164415da35a15742b385510cc2169c0fa829721ee1c3c324864b0afe0e9c337821722e2162443188010bea255411e85f702b908f617b831122ba11240d08450842f0ac40fad1ad0aba169c0f8862101862e1c32885d70c1d07c68d6855d0aa219842d3917109461fec0fd904683bb05d487241c986063bf20e3c647009e17e42ff8844838b0724037416f8d16153a09fc3dd218504d68569136818b0acc90a83e5276215b48cc865906d902f605e852b10dd026e1a18e8d119101ce0188a910012035a034c51b111900fe20987610891001e00386611fde0acc003ca3d235a001c07640358c4244fa00dc073263a1ff41b38007041200bc1068075256a240c0298055237a0b4c01a801b035213fc12887c4806b07943df4007800e00b401a83dd007e1edc03a8dcf00a601542aa89f0807f00d41ee8367000e04fc09a809b061227c407791ad0c6d00d600380350cc2170401f86b3006a001c2a8813f026a1ecc34f83b50b8500d600380350c9a194c0e386b3238e007201ac61d06aa01a43db4007806a001c1b38fe70b89001e43a8035000e436c1ef94a0800f21d401a80c507c6007496183b50aba00fc325870f0afe110421f866f137a001a01fc0c902de01043578714806b00d498e8017135d00d601f80350aa215741b385c10e420d542a7866f0c6a44c201ac03f038a07c41ee8dcf25de00d457a83b90675071601f81dd0b8a0f7401f8dcf25de00d457a833b07c2071435891311dde44b490241f1807e07761d985c4807f00fc8d387b6838b1d4c5c2419d86b20d5c735416f8aba198406486510d0a3c0a0aed0f7234d055611c82ce829f2b841ac8e40828737d41ac81428297013c4df4143868237ca08ad003294d0366509822d2285031e0fb895881470bc406385db01b217fc3468115170e151c34883c301463b1a06cc0d9022b0bc469640d981b2013c14382f1092d036608a85db028603643064143818e176c9a786910c0a103485e82f10bb6094400c8d511d8d0366178934301b1045686582f121dd028e34885db04a23f5c05140ff8ada4b8a063c2f10bb60024a3a405180a2072a051c019070a085c27e8114802b003400a886081370c246e7400180021c2204bc00102dd019600087a8809f1a342a7400980120bd4032804f238211ca027c0090346065c17a806521e2026c23980d30196093c2cd820f16fe3c24763868b009e04e436e809723262db204dc009008607b2004c0650136132428f80a30012028c0d181e500ca474c2ec85db0bf217cc02b83030a02031c36f815510062072051c0650a3e026c34584c900860bd488692d30f22003c1078beb01fe028c306928716da17cc38685e081ff141402785c90381028e3bd91288137019404d851f03ca4be43c8887e81370bd402191390b8a474ca3f82f52272086c10f8209212d025e06880cb01a6010c17a8065041e147c8e0859b0e1a025c4248719040a020c425913905d9025e1078197002a0c1c0fc90fb27a90196051809705ea068c032824f2165019617a80431346019448489a1012e2564242864f210217bc34d820f0a96061a032c19700ca028c17a81a3047a493c17640658982025c0518197034603fc0a58139019621841768803013616c4379806481ff028c04b81a301fe42ca096d197205d03fe90c809785ea03fc04b906681ff0bd434d80ff025a1fe207fc183012e469a059c70b0609025e17a869b0272050c04b80310086083c06580ef0166016e02d80ed81420db409940eb82822222073c6bd0399030e6c88b8681470bd402189a3014603f4059c0d10196200c17a8a170166037c42940a3832e0bd434d8ec317d6424c43e409782921582047cdb9144a077479d40358bfe36ca003c7f909a1000e28d85f30a15000600380010a56030c28d8003100a0d9c6dd803501ce19842ba4035800636ec01a8db5100a000400380c3011e028c21980ed012d028e00180c3100a0004003808f014603fc04bc001000e000c40283670a5603ac04b40ff800636ec402800101db0eb422240a3800600d46dd88050716028a073c00701860004001880506ce15a42e084750be6218c2c38444806b000c2044001800600046bd4007800e03b407c40078006327c01a80c3041200bc19180031b6e348c69e8dbb0a260d6c2dc8b4e800700d406184db000600ac214800701ce03fc6528359005e0c8c03784711a561e5401992fc81ff039c01a80c3005e07ac96940e7a1be000a003c003085200ac26d8426800700d406180030bb2001c21b915901ce066c07f8035005a030c21b80ab02ba007a07fc05300aa170a073c035018610dc05580ff01ce04fc83d40ff806a030c0558cf3005a00040298081003e0d1c01d842321c635f2073c035005a039c02a813500e9039e06184370bb2170c8ac40079036000c0618d17088e1284219838b000d000e0768d0908ba32341ac8002811f146c295842080d300fc00b802d026a) (ReplayFast.packedGroup 6 0xa32088c2f5026d042e024811100922ce4073823517e600540cb85f10216128409c85df17560534602813d827a054c6d082350092177c5f98b390be2039c09b82d7002a065c5fe8fb317562ce45c08d2d047250647448731073a41220a9c0491672005427b8b810536215c522413d8092177c59c8015032e199409e8257059e3ecc877824b10da093400c85050a0e13fc3358381048625c20a6c7df275e2ff41f68cbc827b005402485df17562ce4073823517e613dc5c08239059e434c31e413980922ce40738137002a065c60782ef02722eaa085c14d01cf012411a8bf3026e0b5c00a81971672002460885f101ce054c1bb810b021e3014252825d175604f40aa82b1181e33643f48745275e0fb41c7415582aa2ce209ecc11052e182c15881571701039e0248009046a04dc0cb813d05ba182c57a8a9705620acc52280e700dd055e6028eef02ad0b760248b390012304409b82dd05660ab46078b8105820a3216ec0151fbe012411a8bf31672002460885f1002a2e0415a85df175608e416790d3089105565c0941b02a908d60048234851b0bbc5d54235809230443448c0502920a5c09b8015032e0bbc5d58b39051a303c7d9823517010a36024813705de2eac59c801505823f7c5c0426b802a25b211acc7523622ff20abccbd18ea2ff20a6c0151995052600a80f882730b048e68b80826f0054833411180123042086c4b5269a0ba459e40d1a2420342075c0150d65034e492823481a337941ce8e68819718e4162408181023e7c13382ce8103096c33c4063802a3b0202dc3e30725005602d80150196034c0688049032e45740d4824f238213ec27e808101d6018c0708d0101c6195403784c705460c12075c05b002a2c3c04080eb051a4704127915d18f6195415140eb8102034400a81a909f6032c0cb8d01107a063408688608103065c06880cb00b6093c00a81a909fa03bc0318ec71f8a101c2aa4063829a212c107880309e9016e00a80cb01a2065c08782ef00c63a44077915d049e016a031c2ef021e032c0688197100606bc3f28e550cda216a00ac0eb027203440cb80cb00c603bc04080d313720054425880300b7016c10740eb8102065c1278157041e04445bf8ec68103032c068806301d6200c09b8015032e020402e8849061203b2040c14d02923b1a031c063002a020406880cb25060bb2040c0630bbe00540cb89d7071a4d0c8c9808103d908d659d82dd1651020689385cc80c7020400a819721fa0db403140b3963e08d414c82a7173d02060cb90fd002a249c0f680cb01a2465c97885b105d9018e03180d3009218c449387590609018e00a819703da0cf487e83be802b109406580d10092065c00a80810166218421381010b62018c13544278cc251fa059c42501de07a405940158cc201241f38425032e3a9400a90fd117d02ce06580d1010202ca212c0cb084e065c068842f010227844018425067e04ca217c425084e03442aa819710c200542178e55026608a4181442f8b861ecc19f44258cc21092213c10d01a2065c270886082331ad408c440389fe100a211c6711d7d0d3e1a78d46824300340904419879e1062210c3d70901106e300882c869b10d41a641db8a3a076a039c43700e50b36949810f0bc60b3208cc1190e4d1066255877088230cf4246440f90e64b8a206c6d311bd100e28385db21f505ce0b981830f710b164a58a75058a01244c942c5919a103453e92090b4e0b1403f8083030629d49d2884f08050b168fc821d058a28ea206ca75081a130c5328315274a2962206d16714e9102650b85fd230d100e532831514b10fee51e85ca87f30eb41f182251902139c18486e087eb16444cc43f391e21e8c494432d865a0fca14ec29d1f1e2d6413c429d95322a0c14e8ac887e72e0c59d829d18250cb622d832c87e3064c0ca889e87df16142c4857e87bf22ec518823314710b261648fd4878f1efc05043c58f7e03b21e1c9cb0fe90efe8f080a0876b07dc09943b3a83a21021cdc55322890e4600484d6871b187432943698ab214d21b3c5a70b4616948c7942c86c714742ce857086c3427c8ce87be86af0b945e0434b8a22103a1a3d373015d0d162d385a526e50d0e6ef81fd06c6163a0e5c50509fe072c87043418d864d843414335990646fa199c3330fad01ce05585d900e50cce3af86e503b10c8e28e852b04790c7e4a38c4104662f7218ec60b15ae199218bc26304c21992183d21521110c163fe93be8037006c1b642c985922942169c3db08310b2619e87211c4906661f388be828304dc0a0818c82a343fc0cc849322020542161c50309fa08f2009c2c916de0b4c1618b5f0c06187c48a86530a5624343d8801285870b245b78009136a0b4c47e8195043e2c6c18381ab062e4aac18287310e5e16c4080873b0e8e20bc0f78b29138e0414161830c862f06f459d821f16360c5c08081fb054209e41648b6f0026179c2b289d6862f087c58d8b6716760a840628278860f0c0c0d1871923322d9a182c8fd16a2110c5a3895507a20c6c1f28fd0843f06e482a9253051a1adc0fb821e85e717743398608843f087c41a920285a70acc2b6890b206a207c2ff884c85932d9c02480c5136a23f404385b123f2040459482c583de1cfa15cc59d04790a467548a6c851329dc2578a60850f34bc52a426d8b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x72a120c51b0bee192c4df81c103d60ad4306824112ca02f2120c64b0a3618340e0883b0bee26fc0f5912d056a05dc9698011089614f433391c90a9e45b4145910f013507062fb81eb23da192c28d8f3516f20702067c98704462292021c433104100de01b856d0ace03f201bc13302d603f40218601006d010e099816b01fa0a6c12080cf06d2010c2d4944d067d09060b5803701f9010e06783690b520f9201bc56d02662454021866110ae40d401b8085a1d2221c042841084770f9c11d416b82d6171c0b586610b4e485404d420190a2156a0b5c33d018605ac3308e2082d70cf406182c30cc201a48a9851d0022461415c867d0c49030e2e0866101860574387812ba2a2032204bc19b004501e617d8bf500f209dc113895e80f301e410089d317220a645ab407992be04ac62d824118d2185416e874b0e66318c04b807902d609da04bc24118d20b743a587330e9e04ac62d82f912be09fc4f7819112a62e4406d925d012e08dc0828107177a318484682f5840e0eea120c27f18c6066c1598857206a221a095c27f13de04ac1598cbd0c3e0fb41798c6b111e318c63093b104810bce159916f0ada0a6a095c12b0336318a095cc63236202e463482dd0e9e1c1413f89ef12be0bcc6359167242212840958c6085e72d5c13f89ef05d219dc8d880b918d20b743a587291b7a09ca16ec6cb04fe27bc9f48b5684ff0124631420198d20a9c5ab416b92be05ac03d82dd18962e44100827e821b01b408642dd80f201ec13b8fc3189504ae083812a8597013c17b42c7858e434a155c67706390a6e1598603197a002448a916f0bb217fc1b4854715c643a407c429185e21f32146c2f122ad0a261558fc30eb1018e17780628037006c1b7425d8a3e1e4211dc7bd0475092618483bd06750496092867e817702ec4c8804914e502ee05d8a6b04ba0b1430a824914c611a44658191144217bc52382e5054e32ba12eca7304ba291c27792fa84bb459c05d8a6b0492298c12e830508ce295c1448a2084bb459c2508a47033602ec535824914c6232c1588a21145a036c1448a5708ce097453d921114de01b408383492871097617280bf269a17c412e874a8513291c172824914c602fc25088cb28fa297c20c806d14de04c425c86ff14f61d249a640bb8492298c539819b148e02ec53d82e921fa0a5c9a68a210e9602fc2f8825d8e5209ca05dca730336092453188cb242229bc05d825d058a11b452b947d14be10a420c425d94e6066c9088a6f0492298c4658cbd144202fc20c8a5f09ca03f205dc8cb14e6066c036921114de047c011921522ce0924531825d197a187c30189751d8a28841b980bf14be39dc05d886884bb29cc0cd921114de041c465806d22ce128452382c51442094636582a72871077612881dd23f109462d590b10b5e058a124ca73027a01243f3899104922e5453742499196291c53d82e9023e041c07e92bf0dfa1ce43cb882914be021c2d8810123f207bc91441158df204547854205a1222ad4113892283ff00c40e7c01502f10496125834510d901a603493a5000501a603482c30cc2147454e862480d319845c784e1147a2c44008859d168a0942001c069000619842708a35147a00340078011039e159c10781ff024a0f7404a90a711fe3b1a0ffc20f0ace198475e82b50f8a08141cd81ff2115081628382450409073e270800f001a198451e8069039e083c1f7820504ae17042d28ae3067e083c1da8204839f01a45888529058613840078661147a28d428e820f0572081416587c480d3000c33085a702ba01a416184e10a3a2c4451e8011153a0ae4294820f05e61892034cfe307ba01a456d85a70006198400285f7147a083c0fd81f7214e0e6c2fa8449039e375a034c0030b4e05743734003849221947e38553067a19dc2da800509c2008403485c10f5a000c209857b0b2509268bb8661171e138428e8b11147a003c008883b05722a74294820f0cd22cac304824884af19241d34249a1ea0ad2034c4e1001a198428d864b1d7a356c7f180690b0201442ed8624848708648f4821a846b09240068f9c82ff462c8754157868e0d2a0aac19100da0fd20a6ce9f072a0e1c806413d827a002409e814d00920a220a6c13d02aa053485f85df02a70054149414d82aa054c0ab814d02aa0a440bf8e3b148a1b1c17c88c9032a0b148ad87c30e8e019430b861514564944534417f8b2a1aa40aa814d1c76287c09e829102a62914464819502ae0b148ad87c30e961f4c1139189141e14ec65c8903146e10049408e3f0d11055e0ae809a82a7054c5224155809204f20a6c13d009229da09ec155027a2c340a6899509522e544c6414d82aa04f425a84ab029a29c20aac13d1386262c25a8a66829b04f45ca8b0c827b04f40a6913302aa0b5c52290410cce12c453084a108360b148ad86cb061a1d2c3e9815308fe1a4c2a785e90c0a184c31d853b1301054e0a988c882ab04f4250817f2265054e1198a72829b263c09ec4a122cd04e61198986826f00542394111850601ba073c015032e25e4073410b802a469a073c015032e012409b82d7046a2fcc0738b3902161e843a081110bbe2eac09c8c0506ee12842608c110be204f209cd0e724e208dc8c98b808223039c00a8ccb0092303c08587970fc22ce409b82d709420444608914b0cbe) (ReplayFast.packedGroup 6 0x1dc8dd923a80ef01243ac8b7717420b6c11c810506a648ea000c82705660194073806500ee2e8405681ab010e2ddc663892902660c940c8810501b6000411c8b2e81b7209c06d806512520c9403b8ba1026602b40de81ef03f6069435f873f17bd036e41381e70159000648681010c062f445ea807b0c32036c000828080ef209c09980ad037606f40fb807703d2159485681af03ba03e401881790a9a42ea03bc07700ca04cc41391bb17a2165c0fb890d015a06ec0438b77198e2c8c09485df0346180c0ee83250a9a2f5461480bf064218645ef86c5094e2f5c18e8179024d04a61598826824f0f942de40ad8266019492f8bd9018a209a045c1f71c5e06ba03bcbdb00cb209c0998b2300ca01dc056808b03ee2434727890707e6049c4a482e7259a1d2c3a787330e0a177c15981dd0c060c94614893f0af249744a080b1846e0c72045c077015a25140328b23104e04cc48d82d901162434727890707e61b343a587332832180c49f408b80ee246c0f78087120e0fcc04580ad8326250c02488a681172c8c11c82d900ee251409486cd12921d1c0048739057a0c9203bc0651646209c0998195046601dc0568289016207bc4e98827171604a40458c42825308e414c82d9057e4b32058cb23015a0a24119819500ca209c099890d0202393c6108b8b00f60a6405889e50012310c96383ee81632e2c11c810507e902b611980651646209c09981f70162393c09440658266209c1b8806504660654591831f054e209c0e8813304222e2c0b8828905b208e4160946118861d2c3a3800904fe1ccc39c83252582506415e80ad0eca07bc4868f8c82e301941198b23026602c4094c12705ce310a032cb23063e0a9ca0b8133010e04a4093894905ce019420b831d064a25040c293e880cb04cc413812907120c7c0438b2302660a9c0948127129246ec032894502e239141778091064905c619a85db1ea636b48b983e8824f0c84178866902e205f409391d10d2904a60438065104e0efc045c27f01f1021e413813307da087a032c0310172209c0998b230eb2021c09482330cae1ac448382ed0152092c18f86170466505c09982f927d21d2c3a3872900ca022c2cb891b237624ea094d417063e00c405c813316461d640438233120e04a411b80a924d6200c0fb81af04320c940d593e9258a09c2094c9070eb22c8c09981290497229c0048417077d04a6a0b831f0266064c9f4874b0e52022c48d831d052225048f8894881170b944cb40878eb22c8c18f80b9026625145c58195010e022c058946105121d2c11c872904d1021e4a28031026602b4054926b13ca200c5a9407780622c8c4a28827026601dc054880305da1adc043926b01622d4c1728324810f0abc1854077904e04cc03b81b9051d01de4a281331646022c0588289171608e403b8105010d022e16b82d9024e2eda03bc82705662c8c5c582991f1601dc043c01513c901de4a280b105122c8c5c58299017206544138133023e0bdc03b8087186650643f68735011604a2043c29b04de245203bc03116462514004832505ca02c41448239020a0a640ca813300ee060c043808310061fb40558461186502b611b8233089e2e2ca0b831f02662c8c86982e527d202c43a58289049a092c39981052832141428384ff002e02b41a98c33066e11921b8c2ad043d02c64138233032a04cc0fb890d070a0c940588e4f1716100461c811b063a0c8459190d3046e310c14c86c7061a1d2c399925d06e230ca200c385064a02c44138233032a04cc0838401024e0bc45918c430d8e19747658c2905660772200c385064a041c1198827026607dc0588e4f171646ec610807b121a065411b8b2305320fd63f683ef8c0630ca1c2c233026646ec61082ef035e32e41018671070a30e41f28421270d02c61198b47282e0c7c09981f7121a209c11982a727d21d2c3a487330f920fbc9298b8b07ea310c33482f1052202c434a43f5854e17b42868c39063a08dc7ff925d18650fbe413838902650fb6156882680031ccc0004353a4be04040d581ef27fe09c213fc2b304fd0a265d08233176d09fe00483dd026609fc0d181e5060621c492f807507ca446213fc3dd026609fc144800903460fb498e820d06a60bb21f6c3ef18f50a2610f875884ff0f74099827f05121d641f2925304123f6213fc3dd001204cc1f683ef263a1edc0d182ed003e16c41f2827e87df1c9474b83e507d60fe425c8eb687db31ec98e907b01f10f76099866123590efe483894711e2246c1608948860f0f2418343bd89fa06a20a0c18d02823e9414a43bb8a0a14b499c43b585ee0c4409d43a7811e0bea1bfc37d06fe13f44ef43a39ff60e2c7f0439b867a0fe4050438f8b22305a1c6c64907de1c421bbc37701410e1e3c3839d0a410dde89b85ce86973b7c1684349802a0bda1a3c0311da9024e3df8092868b0c440c584b2840b08145559053040a2eb219dc5c1075e0f92192c9e5114e08cc4e6431d83ee4232010c02109c10b760e080f8804f009c28b930e857314ac192823c84ff3c0402c87248483219c2b541cb90ca1a620e0c64b03d617dc0bb81c10482072c89286910005072e0e0851b03d6192c15a80e125a60044120842b0bee47b40068507039601a42d383a2848307040f5864b056a0384969800d0482141c2ed85f30b4e)) (q (ReplayFast.packedGroup 6 0x27e2006c4c307cd00160bf812d0272030c10781fb035a138428e8011000a285c34a866321ee200448b811d05f5001609c817f018606b4270800d0a3a0014096802112fa083c0fb81fb0ede0ed476d815105f610fc87789210a2e0d643ff80010ebe0ac405e8557071a1b940e691e51eae012c02381d5011a39fa0d6c17f041e07dc06188a90d2a05720bfc13902fe0b5c51e825d04121e44454910b0d2a086c51781d682ff0974061812d041a3b6c17d8a3d041200bc98e89aa82e311041d3412d82e24704056812d221622a4056925f170e427a0b8c5f7027104b632688a92216187c0964163879a24aa06dc0db017505763b782f7005104e609c8f95250644dc4fd865320be07ec28f886a82733e5432a402983a200a2095cba3078503b6076892f045e25a2076c22d04622ffa06dc1391135030e0ae81ad01da030c0e2812b119e001c2e0855d10ea036c14b857f04ae0ac433788bb02fe22dc45c88c705ee0d2463a83b9118904ae0d6800701da1704061855d038a21d40b88a4901b60a5c2bf8257056219bc0bf8a310e46289c52182f7069231d41dc8a4081b703b406d8621025503b62e2910b0b8a16942d091ad10ea058c0768031002a210407889c481db46b42e28875038a01f40b885a501da448c07a819b148907160f781dd038907be0ae8129035a001c2e080c30aba21d40ae81c10afe192412b817f05ee17dc3378049032e09ac18983b90c8211f20bfc20f02fe2caa0e2c875235a07120eec2b10c42036a0d6c1331fc6172c8618567000207740d68221045a0f2c46d41dd8266172c2b381b5000105c611381ef0266172c0ee817083df05741138215140e07bc00083e1013508561e0809a83df089c10a8a1503de01ec1e48195045204a42e0855d032a089c43a82970afe095c3e1866f14021d3c50687450bf508a610a8a15138a171414b85950f861d3c3bc83ab06320c6c3018a0a842b05ac88941ef8e460b941738983001228520eec3c907a23f8c8618a06805302ec10482071cbe00ac2dc8eb5005200e47e6808d03864bb48539001074226220e8c03903c200aa0d8c1eb0cc251fc2b6903503b608620bfc00f09c101ae0bf839721d501662fc85ff0d2206c4120840f06aa0282012d02106120db2011c20d004600bc10480090049008e12e8009005e08240f281a500ea016401180090382083404b81d080470024017807500b2008c00e8097038207a40ee806a83d30fac1ae800103e60d6c31f406b838201ac1b641dd8b524ada0e8c1d10d5e163443c41d1803a05bc4c28831066208ea011c1d100121acc01182b50c0617fc2fc91ed213e467a011c009004605d440e41d986a20002056c0a101590746004931d074a337c0dc825c839725dc4998c0c836f0814733895921020b041054095812a1352082c33f020906d619e828707aa0f2c1eb83c1118106c64338a1683275244563405183e2271201ed2a3093900e67498e3d00720e2c7194039807200bc02c813700e900e601c82091c2100e601c8dff00a200f471e8151005616e428781b504261ebc0db838b0a920e647188e33067a0fe471c403983ca082401c8e10807b054401e806e82a305441278e9282a32f1c51e8e9280a338d41ca8e3c807b074471e80391c2208241ce8ddc807338f40f7820f073238e41c58039042a38ca01ac653226e46b401a401d803a198451e401d83260074028803d0b8a1eac2d182b70b0200243db890327c2054490d84cd034a068c2e485d9236d064e0d985c480a3083410485c5142e147c005401d8b9600740a8800700121edc0c984c3263a46b44818051019226e40bb419397620bf20bcc2a5054e0b120a8c20d227217140bc8151041a1a6c34c81cb0a3621442db4179841a1a6c89c81c10b89054610691391dd903960268e6a81b707c4329409f8bd618542348cae805740a41ce802b1d65010e8198000805700ac8088395205100ae8148399009a145c811805921c604ec033802b2056010c80b802f00ea047c04f833d0931027e5df8c53000100ae759902904123e0c127813b086200bc2f4804d073201648118075028a123c949802b04ca02047e5812703923d6c1098277097e0e0c64a85070f7100ae02c8075023e04ec218851900560eb41d887f901ca314c37d903f1f3e027c12990168057047c09d802b2202054423c848907c6405c19e80da8267172c01e83fb026505c62b380008267009c099839d000904ce7f181298cc2127a082c36b0001009e0139369020900ce5b68910804f04cc01981291d02009c2fb8e7503823b642188de103d6097c74590d303aa485421f8a608067009c6f081291d0200cc0e08ed90bee39d413a813304ce3aac1038e8703aa084c0d887130eba1f5c768413382523a0401385f71cea070476c84311bc207ac0e081d512fa1c8c50e8095010d04a601385f71cea070476c843109c2003409382291d1609d42e8825f047d009e07c8e991da237841ac81291db248bc0398e811d9e076420a80271dad04a66f0833315163a02093c1e5046904161b7800081b7107c04f83f7207d035614b93f10eb102b61b6800080ef176c2fc8f628033006400b80d4800300041ee81330b4e01dc2e2808782ba2e3c0348b110a3a081c46c4077800204cc2d3806583e21712000c06517b200040438b23063e01940998049064a) (ReplayFast.packedGroup 6 0x16441d88450a8e027406e40f781ee25f41ab83d281bb1ef41f380dc813b17e42ff8059108a20ec09485470d6e180425c819b013a055c89882dd0ee904a62fc85ff00b220ec4228547060e0f9406ec85701ed016634586cf01f21a2c2a7861f0c3a156c3678b870d2217e4300800901ba4564874912705a20162092d1270049016602c902102490166345854f0c3e18742ad86cf0c02002416d805906ed04967698fc082430cf419c8c52823f20ec10085c8823b05d41d940199aba23ea008c0110031042e20982aa81fb05f412440f7826603f204bc049012d005e00b812081d300144a5405780ae0032009c2b300250396174818481bb02a473640d985c63342069c2d703ad033e09283b681870f340a3408f8c86023a05ec093013700540f5829281270acc002406b8fa20d6c035407d885a40ca03bc0090fce01be8cc80f901ba4c32025c297043e04cc0258fe5065a08cc07c824f002a009c03689ba809703e40398cbd230225540824047997a4782010c3e90209003e4218245034e415a006c04b00de001402380fd056a038402592b500ee000400683c70529003603b8001009603f400287230042003403e800f0bda383c002800d009603f4a12807d8b8a268c204851f250d01de025809b01f900860108005058a03648ea404b8096011e0108047044608ac05d80772342032203bc021008e088c11580bb00ee4ad40068005012617144d185a3081201f2049c0c3000200840238223045602ec03b92b5001a001400780bd012603da061c021008e088c11580bb00ee026e9ef809a817b46cca1280e880fb147c8b5860c808f011c03bc12901f9011e02388bd00df0f1403740478042088403e80fc804303f403b8129008e234400680fd00ee235c0028021120601bc05e88e90b8a268c204913f0a3e100c30640bd85ce074203bc005008e239c07e8021001a01dc000854511c6235c05e88e911a201a4173802a817b05ac4d191c102ed01de07e804b008e4f7c471404b800a03f40068068808f03f4010800501360364023804b0b8a4f7c0008367008a1514072404b9e7e011e010806f045a026c07e83c1157a01ec07393a5133600040c8804507a205ac524806d01321bb43cb8315105209dc5ca8ac28043283c45a80fd0782281c01083e1079e04ca010c0fd0002008408c885d19d9008600780fd116a000409e83c1140e00141628a030d9601240238e1713fe05e49f482510bda1d2c0b280bd0f12243c505400d8e46012c07e800d000a0084116822300ee00744cd80d901360f0455e806d079e04cc1f08001008a15140b58de680ef00340108223045a0014564800d05520084111822d01fa29242f686c300ee026c1e093a5017a2af4000840d008a0f442a2831b06ca042a03bc00d01fa00841168a490bda034c061840c804303f400680770042033c00288e7055223a42f688d70d864fa43a587d3000a239c47486c30216103405e88e2819f003400288e7055203f417888d70d964fa43a587d3019e047450485ef021622ac206411d8fce238a067c8e70552235c36593e90e961ccc17888d5056a234c30b823904f606ac08e4021801a0884067802105e224e208ec12900dd008607e802105ed04660b585c4819f00341108005126e033c36185ed001a0aa411080fd1936042c3ec878b0ef2026c1e093a5125600042cf83cb08a5042e94f80d3813611ac9d28000819f03f42f686770187026c05ec0e3000a0f049d293650b8a171c3739167012e0b0c0c383f906fa122422f4077801a227411080ce801b0034023804b8092026a023c983130e089c44d400d8136012c02380fd000a0b143f3800f0bda4e9467c80f922ce00040068d9508d6024c4b5404b81fa026c9d28cec808f03f408f8005008e003c0258a09017e0aac01880f1042a2102025c005058a011c00785ed023e0bdc07e82b5052e0b5c04d83c1274a2e548b38001094206d4025800d0c2a11ac93483410fb21a9432e878b0ef2114c52e404ba6ca432c163871e808f03f4010c09b274a1f9c676400f9496285411388ce801b224c4624005818603f40028139001e081c00685f718fe42e4085400d801e081c09c800d1152442c10d821d02fa05d408c400f81860014004897f008e04e4010800d001e442c025821d002a47b2025c0c302720014006800912fe011c0108029001f17dc51e84e11db6083c00782fb03f62c740e14047801a001406181af011622a486886b8801b04e40e080c3000a00244bf91c104ba147c056800d0042011c10383b90dad011e014820e804325f406982e105ce0f7c1188918801b07dc177800a800b04e4061817f000a0704006851f015a008400586d7121a0bdc19580470d9e16ac42289a702f601da023c5d7206100860fb81c102b9003632381c1103e071c2ff8845041e1b3c0b781f903f6085a002c005001a22a48858b87040e417a006c12d018604e4002800d008e008422482f7040e147409582b1225a43448698f62808f160c2d5842305ed0086061812d05f610fc006800500420bdc28e812b0aae158c9da912d2145008600691cb0009003609c8649000a030c096817102fe1bdc2d585b109c2003c01082fb001a4462010c13902fe030c096800502e2192437b85b109c2003c2d5844900423c7c36f402182fe04e409684490826030c0b8864912ea))) (q (q (ReplayFast.packedGroup 6 0xf601e80a3049e016600180e905f625f42f78665017e0146028800300b2276411688ae80b308c411788a480a3000c06d403d807a028c017824f0ffa0794021830300e9010e00181151342420427c8958807b093c0114033859a022c51181bd0a1500b61278856803b14dc6928768800f17cc01980211521000e01680070006016401e80430382157c2b386df1d8e170400682b500d2026c00e868f09da4182021c059235a003201ec02d000e000c02c800d0002021c1a1403580a203e2016c007005a000c74b402d800e00b401e81e3006900f6003800300b23e540fe40358a76032400180590b1e00d4065402d8006001c6ef401b8caa020c89b84d5007a1342003c007005a07c2003c0070b960e6c0214007805a001c00d89cf027e000c02c828702660eb48028043803604fc000402d805a172c016801b075a02b2016c01b027e0164043800c803b4e9404a401b80b2006c1bf90a7003a049c84683670006083c01680bd18ee0bdc1458742805b016400e83670b89007602c81c9003a0174a0e83bd0701007602c90a7237a003200dc05901920d9c0324007800602740b04003841a006c001800700d200b2001c20d005a006c90a80028037035400d80071ba1006e1bd912d005a007402c82b502a605dc06e820d0036256c18881110ce9006e106801b0085037606e837b01aa110206ec37b005a01640bb815301aa007410689ed09aa26cc8138b8d0899035602c825c805b035401681f1003500b60648059000207c407c80a1005a0334298836081ab03e400a858a81a30d3c85485ba807b116401e40c781ce266a059c7fd1609027606881e318f5021604e8067010a03ac76385f70166061c21c819b0092470428f8073110e0acc306817d0eae3f2401240b38bee07f419e80490c6602cc23b8793024502ce2f48413070e02ac986409d81d6377a042c0eb0b1d019e028800100ce03ac2fb834280cf485402880ef000202140cd809d00ce13aa04ed16707360cec2bf406787360b0c03340858336161c90a806722cd01fe2d4858c80cf133c41f840503190146033805100fd019e03f8cf9033603ec9f892cf01be2c5c03380d50546198405040838016195203fc19b206a0124443819b0106459c07d80df00fe0f9421c88470ca2195430d82bb06f21cda041c19b206a012404187e7110d020e0cd80fb01be4fc403f8cf90002020c38b8721049e0d0a041c2c9268a0cb42c880b280ff33e40cd80fb01be1044000406785920002026c88128fa046c0cd80491ffa170c08e807f01060d1c18e40458c5e4e94a3e80c501d100de0428b3900ce013459980e7135a011459d88ef04f200dc2348b3f0c162cd456b809700da16447784085810a2ce2033cb39009a2ccc0228b3b010a00dc59f860b15ae164483a4037806e0e8402286d100cd021601b83a1008a03144be404d809a00dc1d0804500ce12dc59c404d91de039c4d680370742011459d806700da2ce404e8b3f096a08ac2c8815515063bac590820d196500de5988b39008a25648dd8b210336039c4d68045167623bc0aa803724222cfa022c8ef009a2ce402493a5135a2cbc0c883c1166201ec1e8806d00b228640228099010a1bb45ca87972305021659c93a5165e0c5459940598db60bf2026c059165e4e9459c403780ce51f459d80c7010a019c597803704f215044ac81011d6e1bac5bf804d0a3a0ae2063cb3b00ce26b4797947d010a23bc0368067167608ac54187a50fce066c04b8b3309ca3872042c06711de2cec59f80e7135a08ac0aa808480cf23bc59d8b37166220ac3b987990f92019c06e8b3f0bf6221459082d7018e083a06ec8ef166e2cec598882b16721dcc3cc86ff06e6474c4d6819100da03da033c8ef166e2cec598882b16721dcc3cc876b0dfe0dcc1ec806701ba2cfc8e989ad032203de2558107025e2f944be895905ae044a06ec59109520e7a061c07b0185028e00a8ec2813b12f48b34085964246ec5414059823200dc2d38056806f024c01b800b0caa05ac48a833d001203e481a8085001619540b587fb0d26245419e800909860fac20883590f6e1cb201bc00b0caa05ac3fd8693122a0cf4004803709860fac1ae8e5908221edc1ce8026806f002c3fd86930caa05ac48a833d001203e481a90e908220fac27388868043002c24280050f961932005c6010016008401b913906d2001201bc0210bf217fc322804f108a070401b402390ae0012010c0230bfe00840d4800b056644dc34c40238bfe00840d485f90c020024051868d004643a415981ed23262f9c81a884c804717fc0108857035100860d18004801717e42ff811f00421a2c348800b04da44a2005c5f90bfe01642a380210d22180400485030b0a002c0e0820f00461edc810819880174a0c07f800a80b3027434586cf0a9e187c30e855b004201641f384e70249027634586cf0bfe153c435861f004201642fc860100120f6c2668375013a449c187409da2b203e2010c05900421a2c34883e510ce156c0214059800a4604010868b0d22180400480590a9e156c30f885721d2048400040598bf217fc2a380210d161a4430082f3060e173c799800080431a2c2fc85ff0c02002402c8547108a20ec04e90e901ba485407b93b305e60ce401040dd8bf217fc02c883b0a8e0f949d9809d0bfe443204ec5f90bfe) (ReplayFast.packedGroup 6 0x166015801909de23ac01b8297053e22dc01a804fa8fa0312010c01922ce128400380491166227c90a819b006e008404a89010d8a0bfc47c865d020e47742c8818f11e62a8c06d80b907b603cc375402b8032001c480802b009212d444f402b806e09e400c8007120200fc44f88b307e200ac47a8ad700aa013c156829711d6027c0c4816911ee197432f846d11f223b402688f0809f09e401b83f10032001c48080551166254c7f28cf9013e23da015c03f006e006400388b3113e09e4015829727e23f92015c019012a001c48086c500564d343a587490e9a03943e987c90f8223e444084b711ee13a427188f107b623cc2c885970a1241b431985be807f012400c402d83ee04e2015c3c9242a03da012c62f08262b5c23493f2804301241f84007a2ce01dc00392150972019c1ed8085192a08942aa4007a42a459c27391b1004203e489680070dee1a3c015826d004a07ac324811c8057459c347921509ce1c0401580ac8043001c1039167041a1f9c90a802d0d22139c8e9885f03460162003c007242a459c25c84e70042013c8d886ea804348541ed802122ce12e427387e723a6003c8d880c3090a1a5450b808f05a600fc73940c3a42a459c89684e723621f9c3ab82dd004900fe0e180790d2a061c32b80c2800f48548b384b909ce1f9c8e9800f000e121434a8a170cae00fc1ed82d30246070c2248079030e39cc061c267136223d45aa80c3169900fe90a9167000e1a54331897b23a6003c3f380210972139c07c91ed236203d4205803f01c204ec09f839b068504fe0f580bc827701e413b8599004238dc6118b41176630945c486c90c2a0b6c9bc40078fce008402b80068273003c107410b981e042c5d78089126e01244ed81550da2305a085c11b0ce6022441b8c17071e03740649285063a32e4085849d155e06e40e4410b926e276c0368037096e4ea45fb8ad7017e3bc45e5810a82670014888800c80e30bc4097405381460f3c04d402980a601c2001c003005103b600180ec825f000c7b8412d800606da095c003032504a60018306824f000c102412580060d1203cc00300f102ee00180ba8247000c0ab41218006224208fc0030659047600183628233000c19a40138006004a062c0030189045600181da8227000c4ce411180061ae2087c00302290426001897e8207000c4b940ff8006072a07ec003190503ee0018e668033000c00c40f780061fda075c003096503a600182fa81cf000c37a40df80063a9a06ec00301d1036e001895881ab000ca3f40cb80065162064c003210102f60018576816f000c4da40b580062c6a053c003165102960018ac68147000c5f4409d80062bda04dc0031269025600188fc8117000c4ec40898006304a043c0031759020e0018c068103000c584407f8006239203ac003156901c60018b6e80d3000c58140618006269202ec0031549016e0018bfe809f000c1f2403d80060faa01dc003182900e60018b0a8067000c5b1402f80062bfa016c003075e00b4450401781d6070405691c100e6005400b80ef01e20ab4159909d224a182c78785d7087200bc019810303e900ce00a801723820acc305843906220bdc758402f92c6045c7264017805e00e401d85fd0a3e151c01980ef01e2211c2aa896300c2083c00b8533009d00ee001843906521f9c1f583928073000c017843923821f9c02d83e71fd500ce017817500761f8c0018439108e24b402e823a805f002c8e0851f0062005425681ff01ae056c3ab8b6d01e20ab405380a50bca20cc146910701fa0b2c5e4402d89720f9a015c00303d6149c2bf8576801f003c01e87e70006003c004931d28fe003c01e8209005e202c42a81b2803f0dbc0ec40179066435a007c00f005a003c127907d003e003c0d2803d08260824017820d0ffa13840f2802b0072005c0348687263a3d2a00bc7fd003e08340078039005e138401581e5034a00f4209820900d2040400b8219238a00cc0c1884e80d3000c7b881b7092a1b647af403380061ef41f391010c7e07cc36c8bb4803f01a4007803d04120834127801f0066005c0ac891c80a708cc4804033800625640298e66803f01a4038800f034a00f4104820d049e4c7c41182cd2526043c0198a23151a142c00f84c51599007e35886af0bbe000c4ac802f049e3dc4a128317074613840f281e90a720cbc22083270112007c0a2879e80d3000c017820d00ea0c4410184b280a70b84102400f801a097401e8209005e0834029879109f6003c127843e801f02d487790d31e9620f4101800e80a7000c029825d041a093c51e897d00060b3c332808104b640b42dc81d10175019600183e680a7014c02ac00312f9014e00180e90bda25fa01ec209005e0834127803d00a601c496980091732208c28f83911522182c43585d90b66091c02a80b703ce194a02ac0031cce08144d0895904160b8411c813b083e3e6a029c03d0a3e00bc106807525ca014c02a806500d2008403f860d0bb217542eb869902de3f0402b881d00dd01fe12e803c80d32e6467a831080cb00bc03a8055263a4b9401e851f04120834127813b029a0424032870300fe01a4269407f8006147c345842905f6268408084ed1e960f941ff81e70e7901a628f8a9115ea176426f406580061354266868b07ce4c743db91b700fe4c542ec85470c4d)) (q (ReplayFast.packedGroup 6 0x86005800301f2033490981ed0346003c010836f06da0094103807f00ee1ed2012d12716260192010c00b000607b467c873c803b03e4005c00303ca0ab40d1800f0016065c00a80091e8a226404e80888017000c7f5800b01e203bc00b800303ca068c0d28013001e007409c89630042049450b8025010e0b7c04c8669005a07fc1a5402d800e03bc423870b15b5009600b81a3001e024404a80cb019a02ac02289d101821e1c046841c804300e40e1401d8016005c05c8003034a004c16b820700f6021c1b68319001a017c1e48081013e1b0c139872b0e521de43a587db27d201841ed80a3045624aa005c0031fd6000c0f282ad03460694007836d001604e400e806106da000c0d282ad03ca002c00781a3027200740318120801744b48f6820700b2015c010800b0059008602b912d23da010c220843f08ae434c37b8f6305ee19b43388d870066018200ed1ed000e066c1ed8899214e022479b809c801b001c030400b840e00f423d800a8007054c0018025001e03e481a80b900260db406e8051001a1b2c17293e90f6a1d2c103872900b2352411b82688007054c0898013056a00941b68051001a0b940018207003a025c02c802123d90076103800d056a0384007828b033e016c01880f1069a00740368ec680b705dc02d4003800604e202dc00d040e016c032404d840e3d8c358804c805b17cc3064011805a0042010c021002101c6108807080870844021401d803a0042025c04b00210036108800c813f0844097409d842204b204dc21f002102661088126812f090c008409585da0042048c3890021023e06980108117062c008408986060042043c211021d02161088102810724340084081842203ea03fcf09002101ee638801080f305b40084077842203aa03ac21101bd01b66b5801080d721c4008406993a60042033c9550021018e92f801080af084402b40618422035202fc21101910176426801080b7040400840598432004202ac1bb0021014e0fc8010809b0874008404983720042022c233114500fe0bc802480171a440058007087a181490d8457029616a4032403da8020bda01cc0ad25da007a019c43f192602bc8c8402f867a00f41a84027807a0412010c283050a02a435680170062073c7a5880301e2017c41681408033039c08c40118022009c5648021000e04ac56580130032031c25a8c6e8033004401080071596006446b87e90e0a00bc0634027801a00840278027004100be03684b505d604c200cc01904ee004406380bf0025006605c8011001a006442b8ac88033004446b8021018e0644052800715961b1400c8ac3025601b40198c548033004400c8abb0042031c25b8881158211ac0088021000e2b2c09584b520d90066317801111ae00840638191014a001c56586c5001a254c54c829d002604ac2f682c105d60f6403684b5007e00641af8c6f267e0f6c56187e9257e2af425b91d90ef2059c8fe4021958a0046017801300220354003802101f602440874021804241fc008402f809200bc0048b06805f00540cb80490042003433b907900c62a3a013c02f00190086013800d0042238c017c2b30069009e006804f01a900861198011802200e4003806880230034008805d055a4fc40344011801a09d4008804501020a8433b8069009201849a687490f921d2c399801104ea004c2f680270a1a00bc339811b009a027492e823705ea0b52008c07f032a0004008808100d20a8430b8055009209dc030934d0e921f2400985ed10ee1434235802f11020272008c0010cee0034159805300d2066c90a8011007e09d400982f7019e1a72008c19b001a0acc13a813500260a64182805906020044010811680b30034159827719f2119c04e405593820184029c04900d101162b682b306da4bc40f6403f91aa01d41198aaa807715b400240378a5205cc1dd402b800200f40354025804a03fc0154025800a00dc0128066806f05dc07c403385d6004a012c049000a0094003802b28fa00cc01580dd021208c42a1892b090e24c2019c03313aa026c045803b0146020c044806d03221b0c03d8829020e0dcc3cd879d0f421f4c377876d0eee1c1c04c839f07524afc0ef81e10d5219ec31d4033806e014a012c025033643f40128033139212248b34033804a038c0194025804a0372019c5ad010a4662012cb950066001c012403787b2058a012c02b183e03b40748591004900ce5ca80070076012404584b5013601b40c8805b00f2011408586c308d217ac06c8087001a32cc305820d1dcd00ae5228049027a29140038a4b0176037436488bd130e06440af859102aa10ec518802b006607dc2c880070c5e046c00985ed20ea182c89791bf096e30f2015c0bb130e22f4522800714960554518843b0b22057c09e802b006e12dc659820d1dd500de05d8a45000e292c4c388bd0b22057c0c880dd0d9200ce521895b18a900ae05d8a45000e292c2c8815f01ba18bc51f85eb08d2290404b860b1de100a60ce904c804f020401c807505820172010d09b0a7d0066013820d2025004e01b80210466015406d80130032254c08f800700521b1c0ca803f016e0ba4186874f0e0a1d2c3998279016a185c086891302ca041c053827d016200ca010c02b0126016400c8305004233e447b4021804223d400c802b08ce23c4a3e80c500a9) (q (ReplayFast.packedGroup 5 0xc007800880170014001801100260034191813f0232002c0008a9b04aa0682005c00500060694006823d027e03f40088139001600c401b81bf0c2100360088139034a002c0188005002a005c0398f0f03da003405640158006000400c81e5034a004400580312066005409240198022004c8198e0f04c637f2008c0030022006408880ac803300440058031000a000c00981a5040e006403c8001003603f409f823d153614a491b801d12d601c412c9341029d0076002800300e9006e00880ac8033002c0028003002e00640f6401180060014191820701060044000809f1c1d00460058031000a000c00b80190c1607b421b862d0106033403f400d800618b48f0805316e1002e0068003001e00440e08009001a00440e080ad003e000c000800f034a001400589be8023000c00080110026001400d83231536050c13081a08037000c000800f03da007c0568bbb068500460068003034a00141038019000202b40418057002200bc00389be80231a44371400d81f207ac00180010022004c007807d0c5200340f281a3034a000c048808900d6019c8778b70802303e40f58003040e003c0568083001b000c0008e0f000a027c004c00700550016002800300020acc004400b87f20d0a004c009060a0d640594009800600240348013034a068c00581e700c6022c09480f9006a49ac81a83e300b2012c1038f988017000c0f689d710ae028403980468013000c01a80608007002c00180090076147408a81391f2a068c00680f900360214008401b81c2060453c40118012000c009803b022a00347ca81a301360224430819b17350036001800900163e540d1803b022a147400781370f6a04940038061000e00442be400b8006002c0189153040e2a2c004803b206a0164006808527e206c2006c00b00062a2c1038009206a016489381490a3a00ec006803d013e3e041098f54801703e4004c0090bee000a004c00303d6001400191ed022a147409940038006002401880150016195400791c100e60db48c081ed197a013c0208d9f00363b1a005c0930005002601180038012000c009803f010a254c03040098012000c14b8015002600fc0f68049001601bc0e9400b8006004c01f8297034a002481a805d03da015401880cd07fa1dd404a4009a2ca000e0078003034a068c00580b303da008401280070012007406b8305206a02ac030805d1f92483c572808d1d423a8c74d80d11d2a367c74b40258042002c00181a3034a003c00e801503fe035c1829127206a01bc055806100ba023c0268fc91c46483a010c003001607b4010800701f203340d1800f06de0db4012806100fd) (ReplayFast.packedGroup 1 0xc0008003000e003c00280bd00520e7477140078012002c003800500060c8c01340098016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32074 : (runProg 6 (evenMask 217) (s32074,get4 s32074 0) p32074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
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
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h34 h38 h48 h68 h72 h76 h82 h86 h88 h90 h96 h98 h102 h108 h118 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s32074 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4008 u72 72) u96 96),(R Z7703 u118 118),(R u1 Z3 1)⟩,⟨(R u86 Z1059 86),Z5210,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2116,(R Z5741 u96 96),Z2116,Z2116⟩,⟨Z3003,(R Z6771 u68 68),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z341 79),(R Z4680 u48 48),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1367,(R Z5419 u90 90),Z1367,Z1367⟩,⟨Z2316,Z5878,Z2316,Z2316⟩,⟨Z3198,Z6925,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4825 u72 72) u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5502,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2528 113),Z6127,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3454,Z7101,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z750 79),(R Z4903 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1920 u102 102),(R (R Z5604 u48 48) u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2719 49),(R Z6596 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3703,Z7433,Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z35,(R Z4240 u48 48),(R Z7726 u108 108),Z35⟩,⟨(R u24 Z1187 24),(R Z5232 u90 90),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2146,Z5765,Z2146,Z2146⟩,⟨(R u127 Z3051 127),(R Z6817 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4755 u72 72),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1401,Z5437,Z1401,Z1401⟩,⟨Z2348,(R Z6015 u68 68),Z2348,Z2348⟩,⟨(R u63 Z3235 63),Z6979,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z688,(R (R Z4845 u48 48) u72 72),Z688,Z688⟩,⟨(R Z1788 u33 33),(R (R Z5521 u90 90) u96 96),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u49 Z2597 49),Z6263,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3560,(R Z7140 u108 108),Z3560,Z3560⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5096,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1977,(R Z5653 u96 96),Z1977,Z1977⟩,⟨(R u127 Z2834 127),(R Z6647 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3741,(R Z7586 u118 118),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4476,Z7799,(R u65 Z130 65)⟩,⟨Z1260,(R Z5262 u96 96),Z1260,Z1260⟩,⟨(R (R Z2188 u98 98) u108 108),Z5786,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3096,(R Z6848 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R Z481 u12 12),(R Z4776 u72 72),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1470,(R Z5458 u96 96),Z1470,Z1470⟩,⟨Z2384,Z6052,Z2384,Z2384⟩,⟨(R (R u127 Z3263 127) u128 128),Z7009,(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨Z709,(R Z4863 u72 72),Z709,Z709⟩,⟨(R u34 Z1820 34),(R Z5544 u90 90),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨Z2664,Z6338,Z2664,Z2664⟩,⟨Z3596,(R Z7168 u118 118),Z3596,Z3596⟩⟩,⟨⟨Z952,Z5128,Z952,Z952⟩,⟨Z2025,Z5693,Z2025,Z2025⟩,⟨Z2891,Z6691,Z2891,Z2891⟩,⟨Z3829,Z7634,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4576 u48 48),(R Z7833 u108 108),(R u65 Z238 65)⟩,⟨Z1300,(R Z5294 u48 48),Z1300,Z1300⟩,⟨(R Z2238 u108 108),Z5844,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3140 63),(R (R Z6875 u68 68) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4808 u72 72),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1507,(R Z5484 u48 48),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6083 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3353,(R Z7027 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z728 15),(R Z4887 u72 72),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1837,(R (R Z5577 u48 48) u90 90),Z1837,Z1837⟩,⟨Z2686,(R Z6475 u108 108),Z2686,Z2686⟩,⟨Z3642,(R Z7368 u118 118),Z3642,Z3642⟩⟩,⟨⟨(R u24 Z989 24),Z5152,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2073,(R Z5725 u96 96),Z2073,Z2073⟩,⟨(R u113 Z2955 113),(R Z6724 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3873,Z7666,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4036 u48 48) u72 72),Z7708,(R u1 Z12 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),Z5215,(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2130,(R Z5745 u96 96),Z2130,Z2130⟩,⟨(R Z3013 u90 90),(R Z6775 u68 68),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z349 u72 72),Z4692,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1375,(R Z5424 u90 90),Z1375,Z1375⟩,⟨Z2326,(R Z5955 u68 68),Z2326,Z2326⟩,⟨Z3203,Z6959,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z634 15),(R Z4830 u72 72),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u24 Z1620 24),Z5506,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u113 Z2537 113),Z6147,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,Z7111,Z3460,Z3460⟩⟩,⟨⟨(R u79 Z754 79),Z5063,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 (R u34 Z1929 34) 38),Z5610,(R u38 (R u34 Z1929 34) 38),(R u38 (R u34 Z1929 34) 38)⟩,⟨(R u113 Z2744 113),(R Z6611 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3719,(R Z7488 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z4332,(R Z7730 u118 118),(R u34 (R u1 Z42 1) 34)⟩,⟨(R u24 Z1191 24),Z5237,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u34 Z2151 34),Z5771,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨(R u127 Z3062 127),(R (R Z6824 u68 68) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4760 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,Z5442,Z1409,Z1409⟩,⟨(R u38 Z2356 38),(R (R Z6023 u68 68) u118 118),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3241 63),Z6984,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z692,(R (R Z4849 u72 72) u96 96),Z692,Z692⟩,⟨Z1798,(R Z5529 u90 90),Z1798,Z1798⟩,⟨(R u113 Z2622 113),Z6280,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3566,Z7149,Z3566,Z3566⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z5101,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨Z2001,(R Z5658 u96 96),Z2001,Z2001⟩,⟨(R u127 Z2846 127),Z6663,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3767,Z7609,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z164,(R Z4524 u96 96),Z7807,Z164⟩,⟨Z1280,(R Z5266 u96 96),Z1280,Z1280⟩,⟨Z2193,(R Z5819 u48 48),Z2193,Z2193⟩,⟨Z3106,(R (R Z6854 u68 68) u118 118),Z3106,Z3106⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4780 u48 48) u72 72),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1490,(R Z5462 u96 96),Z1490,Z1490⟩,⟨Z2393,Z6058,Z2393,Z2393⟩,⟨(R u63 Z3269 63),Z7013,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z714,(R Z4867 u72 72),Z714,Z714⟩,⟨Z1825,(R Z5549 u90 90),Z1825,Z1825⟩,⟨Z2670,Z6346,Z2670,Z2670⟩,⟨Z3615,Z7304,Z3615,Z3615⟩⟩,⟨⟨(R Z965 u81 81),Z5136,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2030,Z5700,Z2030,Z2030⟩,⟨(R (R Z2910 u88 88) u128 128),Z6700,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩,⟨Z3847,(R Z7638 u108 108),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u38 Z251 38),Z4624,(R Z7842 u118 118),(R u38 Z251 38)⟩,⟨(R Z1309 u18 18),(R Z5299 u48 48),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2245,Z5850,Z2245,Z2245⟩,⟨(R u127 Z3154 127),(R (R Z6879 u68 68) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4812 u72 72),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1516,Z5488,Z1516,Z1516⟩,⟨(R (R Z2501 u108 108) u128 128),Z6090,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3375,Z7031,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z734 15),(R Z4891 u72 72),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z5582 u48 48) u90 90),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2691,Z6507,Z2691,Z2691⟩,⟨Z3656,(R Z7378 u108 108),Z3656,Z3656⟩⟩,⟨⟨Z1005,Z5166,Z1005,Z1005⟩,⟨(R Z2081 u72 72),(R Z5729 u96 96),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨Z2965,(R (R Z6729 u68 68) u118 118),Z2965,Z2965⟩,⟨Z3878,Z7672,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4160,Z7715,(R u65 Z21 65)⟩,⟨Z1129,Z5219,Z1129,Z1129⟩,⟨Z2135,(R (R Z5749 u48 48) u96 96),Z2135,Z2135⟩,⟨(R Z3017 u90 90),(R Z6782 u68 68),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u24 Z367 24),Z4708,(R u24 Z367 24),(R u24 Z367 24)⟩,⟨Z1390,(R Z5428 u90 90),Z1390,Z1390⟩,⟨Z2330,(R Z5982 u68 68),Z2330,Z2330⟩,⟨Z3222,Z6970,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4834 u48 48) u72 72),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5511 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2543 49),Z6158,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3498,Z7119,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z760 15),Z5070,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u38 Z1934 38),Z5635,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2767 38),(R Z6622 u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3726,(R Z7573 u108 108),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4384 u90 90),(R Z7774 u118 118),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u24 Z1201 24),(R Z5247 u96 96),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u34 Z2156 34),(R Z5775 u48 48),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3080,(R Z6830 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z449 65),(R Z4766 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1430 76),Z5448,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u38 Z2366 38),Z6031,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3254 127),Z6988,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z696,(R (R Z4854 u72 72) u96 96),Z696,Z696⟩,⟨Z1808,(R (R Z5534 u90 90) u96 96),Z1808,Z1808⟩,⟨(R u113 Z2633 113),(R Z6288 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3574,(R Z7156 u118 118),Z3574,Z3574⟩⟩,⟨⟨Z938,(R Z5108 u90 90),Z938,Z938⟩,⟨Z2007,(R Z5662 u96 96),Z2007,Z2007⟩,⟨(R u127 Z2852 127),Z6671,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3794,(R Z7621 u118 118),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4537 u48 48) u96 96),(R Z7813 u118 118),(R u1 Z213 1)⟩,⟨(R (R Z1286 u81 81) u90 90),Z5271,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2212,(R Z5828 u48 48),Z2212,Z2212⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6860 u68 68),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4799 u72 72) u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1496,Z5467,Z1496,Z1496⟩,⟨(R Z2398 u102 102),Z6068,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3318,(R Z7017 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z718,(R (R Z4879 u48 48) u72 72),Z718,Z718⟩,⟨(R u34 Z1829 34),(R Z5563 u90 90),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨Z2678,Z6436,Z2678,Z2678⟩,⟨Z3619,(R Z7338 u108 108),Z3619,Z3619⟩⟩,⟨⟨Z970,(R Z5141 u96 96),Z970,Z970⟩,⟨Z2037,(R Z5709 u96 96),Z2037,Z2037⟩,⟨(R u49 Z2921 49),Z6706,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3859,Z7653,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u86 Z281 86),Z4648,(R (R Z7846 u108 108) u118 118),(R u86 Z281 86)⟩,⟨(R Z1313 u18 18),Z5306,(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z5858 u48 48),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨(R u127 Z3165 127),Z6890,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4816 u72 72) u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u86 Z1535 86),Z5492,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2509 49),(R Z6095 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3412,(R Z7036 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z742 79),(R Z4895 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R Z5586 u90 90),Z1871,Z1871⟩,⟨Z2695,(R Z6526 u118 118),Z2695,Z2695⟩,⟨Z3680,Z7392,Z3680,Z3680⟩⟩,⟨⟨(R Z1044 u22 22),Z5178,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2104 u33 33),(R Z5733 u96 96),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2984,(R Z6737 u68 68),Z2984,Z2984⟩,⟨Z3882,(R Z7679 u108 108),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4176 u48 48),(R Z7721 u118 118),(R u65 Z28 65)⟩,⟨(R Z1176 u88 88),(R (R Z5224 u90 90) u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2140,Z5761,Z2140,Z2140⟩,⟨(R u63 Z3037 63),(R Z6809 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z375,Z4724,Z375,Z375⟩,⟨Z1395,(R Z5432 u96 96),Z1395,Z1395⟩,⟨Z2343,(R Z5999 u68 68),Z2343,Z2343⟩,⟨(R (R Z3227 u118 118) u128 128),Z6975,(R (R Z3227 u118 118) u128 128),(R (R Z3227 u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4838 u72 72) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1765,(R (R Z5517 u48 48) u90 90),Z1765,Z1765⟩,⟨(R u49 (R u34 Z2549 34) 49),(R Z6164 u118 118),(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3524,Z7124,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z788 79),Z5090,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 (R u34 Z1941 34) 38),(R Z5643 u48 48),(R u38 (R u34 Z1941 34) 38),(R u38 (R u34 Z1941 34) 38)⟩,⟨(R u63 Z2815 63),Z6631,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3735,Z7581,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4428 u96 96),(R (R Z7789 u108 108) u118 118),(R u65 Z126 65)⟩,⟨Z1236,Z5255,Z1236,Z1236⟩,⟨Z2181,Z5780,Z2181,Z2181⟩,⟨Z3091,(R Z6835 u68 68),Z3091,Z3091⟩⟩,⟨⟨Z459,(R Z4771 u72 72),Z459,Z459⟩,⟨Z1452,Z5453,Z1452,Z1452⟩,⟨Z2377,Z6040,Z2377,Z2377⟩,⟨(R u127 Z3258 127),Z7001,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z704,(R (R Z4858 u72 72) u96 96),Z704,Z704⟩,⟨Z1815,(R (R (R Z5538 u48 48) u90 90) u96 96),Z1815,Z1815⟩,⟨Z2645,Z6308,Z2645,Z2645⟩,⟨Z3589,Z7162,Z3589,Z3589⟩⟩,⟨⟨Z948,(R Z5114 u90 90),Z948,Z948⟩,⟨Z2015,Z5671,Z2015,Z2015⟩,⟨(R u24 Z2872 24),(R (R Z6682 u108 108) u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3814,(R Z7628 u118 118),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4560,(R (R Z7825 u108 108) u118 118),(R u65 Z227 65)⟩,⟨Z1292,Z5275,Z1292,Z1292⟩,⟨Z2230,(R Z5839 u48 48),Z2230,Z2230⟩,⟨(R u63 Z3125 63),(R (R Z6867 u68 68) u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z512,(R Z4803 u72 72),Z512,Z512⟩,⟨Z1501,Z5471,Z1501,Z1501⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6075,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3325,Z7021,Z3325,Z3325⟩⟩,⟨⟨Z722,(R Z4883 u72 72),Z722,Z722⟩,⟨(R u34 Z1833 34),(R Z5570 u90 90),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2682,(R Z6443 u118 118),Z2682,Z2682⟩,⟨Z3635,Z7346,Z3635,Z3635⟩⟩,⟨⟨Z978,(R Z5145 u96 96),Z978,Z978⟩,⟨(R u38 Z2046 38),(R (R Z5713 u48 48) u96 96),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2946 113),(R Z6715 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3863,Z7660,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4664,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1344,Z5310,Z1344,Z1344⟩,⟨Z2295,(R Z5865 u48 48),Z2295,Z2295⟩,⟨Z3194,Z6898,Z3194,Z3194⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R Z4821 u72 72) u90 90),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5497,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6100,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3418,(R Z7066 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4899 u48 48) u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1913,(R Z5600 u96 96),Z1913,Z1913⟩,⟨Z2699,Z6532,Z2699,Z2699⟩,⟨Z3686,(R Z7397 u118 118),Z3686,Z3686⟩⟩,⟨⟨(R u86 Z1052 86),(R Z5189 u48 48),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2109 u33 33),(R Z5737 u96 96),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2992,(R (R Z6746 u68 68) u118 118),Z2992,Z2992⟩,⟨Z3886,(R Z7685 u118 118),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4012 u72 72),Z7704,(R u1 Z5 1)⟩,⟨Z1063,(R Z5211 u96 96),Z1063,Z1063⟩,⟨Z2121,(R Z5742 u96 96),Z2121,Z2121⟩,⟨Z3005,(R Z6772 u68 68),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z343 79),Z4684,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1369,(R (R Z5420 u90 90) u96 96),Z1369,Z1369⟩,⟨Z2317,Z5883,Z2317,Z2317⟩,⟨Z3200,Z6929,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z620 15),(R Z4826 u72 72),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5503 u48 48),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),Z6139,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3455,(R Z7102 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z751 79),Z5058,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1922 u102 102),(R Z5605 u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2738 113),Z6603,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3706,Z7441,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4244,Z7727,(R u1 Z36 1)⟩,⟨(R u24 Z1188 24),(R Z5233 u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u34 Z2147 34),Z5768,(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨(R u127 Z3056 127),(R Z6818 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4756 u72 72),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1403,(R Z5439 u48 48),Z1403,Z1403⟩,⟨(R u38 Z2353 38),(R Z6018 u68 68),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3237 63),(R Z6980 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z689,(R Z4846 u72 72),Z689,Z689⟩,⟨(R Z1789 u33 33),(R Z5522 u90 90),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2598 49),(R Z6275 u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3561,Z7142,Z3561,Z3561⟩⟩,⟨⟨(R u86 (R u82 Z902 82) 86),(R Z5098 u48 48),(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨Z1989,(R Z5655 u96 96),Z1989,Z1989⟩,⟨(R u127 Z2837 127),Z6651,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3756,Z7587,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4500 u48 48),(R Z7801 u118 118),(R Z139 u68 68)⟩,⟨Z1273,(R Z5263 u96 96),Z1273,Z1273⟩,⟨Z2189,Z5787,Z2189,Z2189⟩,⟨Z3097,(R Z6849 u68 68),Z3097,Z3097⟩⟩,⟨⟨(R Z482 u12 12),(R Z4777 u72 72),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1471,(R Z5459 u96 96),Z1471,Z1471⟩,⟨Z2386,Z6054,Z2386,Z2386⟩,⟨(R u63 Z3265 63),Z7010,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z710,(R (R Z4864 u48 48) u72 72),Z710,Z710⟩,⟨(R u34 Z1821 34),(R Z5545 u90 90),(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2665,(R Z6342 u118 118),Z2665,Z2665⟩,⟨Z3601,Z7169,Z3601,Z3601⟩⟩,⟨⟨Z960,Z5132,Z960,Z960⟩,⟨Z2027,(R Z5694 u48 48),Z2027,Z2027⟩,⟨(R (R Z2906 u118 118) u128 128),(R Z6695 u118 118),(R (R Z2906 u118 118) u128 128),(R (R Z2906 u118 118) u128 128)⟩,⟨Z3830,Z7635,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4580,(R (R Z7835 u108 108) u118 118),(R u65 Z239 65)⟩,⟨Z1301,Z5295,Z1301,Z1301⟩,⟨(R Z2240 u108 108),(R Z5847 u48 48),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3151 127),(R (R (R Z6876 u68 68) u108 108) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4809 u48 48) u72 72),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1510,Z5485,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6084 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3355,(R Z7028 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z730 15),(R Z4888 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1838,(R Z5578 u90 90),Z1838,Z1838⟩,⟨Z2687,Z6479,Z2687,Z2687⟩,⟨Z3644,Z7370,Z3644,Z3644⟩⟩,⟨⟨Z990,(R Z5153 u48 48),Z990,Z990⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5726 u96 96),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u113 Z2956 113),(R (R Z6726 u68 68) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3874,(R Z7668 u108 108),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),(R Z4040 u72 72),Z7709,(R (R u1 Z18 1) u33 33)⟩,⟨(R u86 Z1110 86),Z5216,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2131,(R Z5746 u96 96),Z2131,Z2131⟩,⟨(R Z3014 u90 90),(R Z6776 u68 68),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4696 u48 48),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1376,(R Z5425 u90 90),Z1376,Z1376⟩,⟨Z2327,(R Z5956 u68 68),Z2327,Z2327⟩,⟨Z3209,Z6964,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z645 79),(R Z4831 u72 72),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u24 Z1621 24),Z5507,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6151 u108 108),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3463,Z7112,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z755 79),Z5066,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 (R u34 Z1930 34) 38),Z5614,(R u38 (R u34 Z1930 34) 38),(R u38 (R u34 Z1930 34) 38)⟩,⟨(R u113 Z2745 113),Z6615,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3722,Z7567,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z4348,Z7731,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u24 Z1192 24),(R Z5243 u48 48),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2152,Z5772,Z2152,Z2152⟩,⟨(R u127 Z3063 127),(R Z6826 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4762 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1412,(R Z5443 u96 96),Z1412,Z1412⟩,⟨(R u38 Z2357 38),(R Z6026 u68 68),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3244 63),Z6985,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z693,(R (R Z4851 u72 72) u96 96),Z693,Z693⟩,⟨Z1799,(R Z5530 u90 90),Z1799,Z1799⟩,⟨(R u113 Z2623 113),Z6283,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3569,(R Z7150 u118 118),Z3569,Z3569⟩⟩,⟨⟨Z917,(R Z5103 u90 90),Z917,Z917⟩,⟨Z2002,(R (R Z5659 u48 48) u96 96),Z2002,Z2002⟩,⟨(R u127 Z2847 127),(R Z6667 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3773,Z7611,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4528 u96 96),(R Z7809 u108 108),(R Z165 u12 12)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5267 u96 96),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2203,Z5820,Z2203,Z2203⟩,⟨Z3112,(R Z6855 u68 68),Z3112,Z3112⟩⟩,⟨⟨(R u76 Z486 76),(R Z4781 u72 72),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1491,(R Z5463 u96 96),Z1491,Z1491⟩,⟨(R Z2395 u102 102),Z6059,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3271 63),(R Z7014 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z715,(R Z4876 u72 72),Z715,Z715⟩,⟨Z1826,(R Z5550 u90 90),Z1826,Z1826⟩,⟨Z2671,Z6402,Z2671,Z2671⟩,⟨Z3616,Z7321,Z3616,Z3616⟩⟩,⟨⟨(R Z966 u81 81),Z5137,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u38 Z2031 38),(R Z5704 u48 48),(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R (R Z2911 u88 88) u118 118) u128 128),(R Z6702 u118 118),(R (R (R Z2911 u88 88) u118 118) u128 128),(R (R (R Z2911 u88 88) u118 118) u128 128)⟩,⟨Z3848,Z7640,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u38 Z256 38),Z4628,(R Z7843 u108 108),(R u38 Z256 38)⟩,⟨(R Z1310 u18 18),Z5300,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2250,Z5851,Z2250,Z2250⟩,⟨(R u127 Z3162 127),(R (R Z6881 u68 68) u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4813 u72 72) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1519,Z5489,Z1519,Z1519⟩,⟨(R (R Z2503 u108 108) u128 128),Z6091,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3376,(R Z7032 u118 118),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z735 15),(R Z4892 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R Z5583 u48 48) u90 90),(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨Z2692,Z6510,Z2692,Z2692⟩,⟨Z3672,Z7380,Z3672,Z3672⟩⟩,⟨⟨(R u82 Z1011 82),(R Z5168 u48 48),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z5730 u96 96),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨Z2977,(R Z6730 u68 68),Z2977,Z2977⟩,⟨Z3879,(R Z7673 u108 108),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4168,(R Z7716 u118 118),(R u65 Z23 65)⟩,⟨(R u24 Z1130 24),Z5220,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2136,(R Z5750 u96 96),Z2136,Z2136⟩,⟨Z3018,(R Z6790 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u24 Z369 24),(R Z4712 u48 48),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1392,(R Z5429 u90 90),Z1392,Z1392⟩,⟨Z2338,(R Z5986 u68 68),Z2338,Z2338⟩,⟨(R (R Z3224 u118 118) u128 128),Z6971,(R (R Z3224 u118 118) u128 128),(R (R Z3224 u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4835 u72 72),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5514 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6159,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3505,Z7120,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z761 15),Z5071,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u38 (R u34 Z1935 34) 38),Z5636,(R u38 (R u34 Z1935 34) 38),(R u38 (R u34 Z1935 34) 38)⟩,⟨(R Z2775 u22 22),(R Z6623 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3729,Z7577,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4400 u90 90),(R Z7777 u108 108),(R u1 Z91 1)⟩,⟨(R u24 Z1202 24),Z5248,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2168,Z5776,Z2168,Z2168⟩,⟨Z3085,(R Z6831 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z450 65),(R Z4767 u72 72),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u76 Z1440 76),(R Z5450 u48 48),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2367,Z6032,Z2367,Z2367⟩,⟨(R u127 Z3255 127),Z6989,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z697,(R (R (R Z4855 u48 48) u72 72) u96 96),Z697,Z697⟩,⟨Z1812,(R (R Z5535 u90 90) u96 96),Z1812,Z1812⟩,⟨(R u113 Z2634 113),Z6298,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3575,(R Z7158 u108 108),Z3575,Z3575⟩⟩,⟨⟨Z939,(R (R Z5111 u48 48) u90 90),Z939,Z939⟩,⟨Z2009,Z5665,Z2009,Z2009⟩,⟨Z2855,(R Z6674 u108 108),Z2855,Z2855⟩,⟨Z3810,Z7622,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4540 u48 48) u96 96),(R Z7815 u118 118),(R u65 Z221 65)⟩,⟨(R Z1287 u81 81),Z5272,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2214,(R Z5832 u48 48),Z2214,Z2214⟩,⟨(R (R Z3122 u108 108) u128 128),(R (R Z6861 u68 68) u118 118),(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4800 u72 72),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1497,Z5468,Z1497,Z1497⟩,⟨(R Z2399 u102 102),Z6070,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3320,Z7018,Z3320,Z3320⟩⟩,⟨⟨Z719,(R Z4880 u72 72),Z719,Z719⟩,⟨(R u34 Z1830 34),(R Z5564 u90 90),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2679,Z6438,Z2679,Z2679⟩,⟨Z3620,Z7340,Z3620,Z3620⟩⟩,⟨⟨(R u24 Z975 24),(R Z5142 u96 96),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2040,(R Z5710 u96 96),Z2040,Z2040⟩,⟨(R u49 Z2932 49),(R Z6710 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3860,(R Z7655 u108 108),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u86 Z290 86),Z4652,(R Z7847 u108 108),(R u86 Z290 86)⟩,⟨(R Z1314 u18 18),(R Z5307 u48 48),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2266 u12 12),(R Z5859 u48 48),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3166 127),Z6893,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R (R Z4818 u72 72) u90 90),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1536,Z5493,Z1536,Z1536⟩,⟨(R u49 Z2511 49),(R Z6096 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3413,Z7057,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z743 79),(R Z4896 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1873 38),(R Z5587 u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2696,(R Z6527 u118 118),Z2696,Z2696⟩,⟨Z3682,(R Z7393 u118 118),Z3682,Z3682⟩⟩,⟨⟨(R Z1046 u22 22),(R Z5179 u48 48),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2105 u33 33),(R (R Z5734 u48 48) u96 96),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨Z2986,(R Z6739 u68 68),Z2986,Z2986⟩,⟨Z3883,(R (R Z7680 u108 108) u118 118),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4196,(R Z7723 u108 108),(R u65 Z30 65)⟩,⟨(R Z1177 u88 88),(R Z5225 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u34 Z2141 34),Z5762,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R u127 Z3045 127),(R Z6812 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z406,(R Z4751 u72 72),Z406,Z406⟩,⟨Z1396,Z5433,Z1396,Z1396⟩,⟨Z2344,(R Z6003 u68 68),Z2344,Z2344⟩,⟨(R (R Z3229 u118 118) u128 128),Z6976,(R (R Z3229 u118 118) u128 128),(R (R Z3229 u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4839 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1770,(R Z5518 u90 90),Z1770,Z1770⟩,⟨(R u113 Z2569 113),Z6166,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3525,Z7125,Z3525,Z3525⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5091 u96 96),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u38 (R u34 Z1942 34) 38),(R Z5648 u48 48),(R u38 (R u34 Z1942 34) 38),(R u38 (R u34 Z1942 34) 38)⟩,⟨(R u63 Z2820 63),(R Z6635 u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3737,Z7582,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4456 u48 48),(R Z7790 u108 108),(R u65 Z127 65)⟩,⟨Z1238,Z5256,Z1238,Z1238⟩,⟨(R (R Z2183 u98 98) u108 108),Z5781,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3093,(R Z6836 u68 68),Z3093,Z3093⟩⟩,⟨⟨Z465,(R Z4772 u72 72),Z465,Z465⟩,⟨Z1453,(R Z5454 u96 96),Z1453,Z1453⟩,⟨Z2378,Z6042,Z2378,Z2378⟩,⟨(R u127 Z3259 127),(R Z7004 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z706,(R Z4860 u72 72),Z706,Z706⟩,⟨Z1817,(R (R Z5539 u90 90) u96 96),Z1817,Z1817⟩,⟨Z2647,Z6326,Z2647,Z2647⟩,⟨Z3591,(R Z7163 u108 108),Z3591,Z3591⟩⟩,⟨⟨Z949,(R Z5116 u96 96),Z949,Z949⟩,⟨Z2016,(R Z5683 u48 48),Z2016,Z2016⟩,⟨(R u24 Z2875 24),(R (R Z6683 u108 108) u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3823,Z7629,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4564,(R Z7828 u118 118),(R u65 Z232 65)⟩,⟨Z1294,Z5276,Z1294,Z1294⟩,⟨Z2235,Z5840,Z2235,Z2235⟩,⟨(R u63 Z3126 63),(R (R Z6869 u68 68) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4805 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1503,Z5472,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6079,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3327,(R Z7022 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z723,(R Z4884 u72 72),Z723,Z723⟩,⟨(R u34 Z1834 34),(R Z5571 u90 90),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2683,(R Z6444 u118 118),Z2683,Z2683⟩,⟨Z3637,Z7350,Z3637,Z3637⟩⟩,⟨⟨Z979,(R Z5146 u96 96),Z979,Z979⟩,⟨Z2061,(R Z5714 u96 96),Z2061,Z2061⟩,⟨(R u113 Z2947 113),(R Z6719 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3864,(R Z7662 u108 108),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4668,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1363,Z5311,Z1363,Z1363⟩,⟨Z2300,Z5867,Z2300,Z2300⟩,⟨Z3195,(R Z6899 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R (R Z4822 u48 48) u72 72) u90 90),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5498,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),Z6110,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,Z7071,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4900 u48 48) u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1917,(R Z5601 u96 96),Z1917,Z1917⟩,⟨Z2700,(R Z6583 u108 108),Z2700,Z2700⟩,⟨Z3688,(R Z7421 u118 118),Z3688,Z3688⟩⟩,⟨⟨(R u86 Z1053 86),Z5191,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2110,(R Z5738 u96 96),Z2110,Z2110⟩,⟨Z2994,(R Z6764 u68 68),Z2994,Z2994⟩,⟨(R Z3984 u72 72),(R Z7687 u118 118),(R Z3984 u72 72),(R Z3984 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4024 u72 72),Z7705,(R u1 Z8 1)⟩,⟨(R Z1075 u81 81),Z5212,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2122,(R (R Z5743 u48 48) u96 96),Z2122,Z2122⟩,⟨Z3008,(R Z6773 u68 68),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z344 79),Z4685,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1370,(R Z5421 u90 90),Z1370,Z1370⟩,⟨Z2318,Z5903,Z2318,Z2318⟩,⟨Z3201,(R Z6930 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4827 u72 72) u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5504 u48 48),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),Z6140,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,Z7104,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z752 79),(R Z5059 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1923,(R Z5606 u96 96),Z1923,Z1923⟩,⟨(R u113 Z2739 113),Z6607,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3716,Z7465,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4328 u96 96),(R Z7728 u118 118),(R u1 Z37 1)⟩,⟨(R u24 Z1189 24),(R Z5234 u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2149,Z5769,Z2149,Z2149⟩,⟨(R u127 Z3057 127),(R Z6820 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4757 u72 72) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1405,Z5440,Z1405,Z1405⟩,⟨Z2354,(R Z6019 u68 68),Z2354,Z2354⟩,⟨(R u63 Z3238 63),Z6981,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z690,(R Z4847 u72 72),Z690,Z690⟩,⟨Z1796,(R Z5525 u90 90),Z1796,Z1796⟩,⟨(R u49 Z2610 49),Z6278,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3563,(R Z7143 u118 118),Z3563,Z3563⟩⟩,⟨⟨(R u86 (R u82 Z903 82) 86),Z5099,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨Z1990,(R Z5656 u96 96),Z1990,Z1990⟩,⟨(R u127 Z2840 127),(R Z6655 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3763,(R Z7600 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z160,Z4504,(R Z7803 u108 108),Z160⟩,⟨Z1274,(R (R Z5264 u48 48) u96 96),Z1274,Z1274⟩,⟨Z2191,Z5788,Z2191,Z2191⟩,⟨Z3099,(R (R Z6851 u68 68) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R Z483 u12 12),(R Z4778 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1479,(R (R Z5460 u48 48) u96 96),Z1479,Z1479⟩,⟨Z2387,Z6055,Z2387,Z2387⟩,⟨(R u63 Z3266 63),(R Z7011 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z712,(R Z4865 u72 72),Z712,Z712⟩,⟨(R u34 Z1822 34),(R (R Z5547 u48 48) u90 90),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2667,(R Z6343 u118 118),Z2667,Z2667⟩,⟨Z3613,(R Z7170 u118 118),Z3613,Z3613⟩⟩,⟨⟨Z961,(R Z5134 u48 48),Z961,Z961⟩,⟨Z2028,(R Z5698 u48 48),Z2028,Z2028⟩,⟨(R (R (R Z2907 u88 88) u118 118) u128 128),(R Z6696 u118 118),(R (R (R Z2907 u88 88) u118 118) u128 128),(R (R (R Z2907 u88 88) u118 118) u128 128)⟩,⟨Z3831,Z7636,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z244,Z4584,(R Z7836 u108 108),Z244⟩,⟨Z1304,Z5296,Z1304,Z1304⟩,⟨Z2241,(R Z5848 u48 48),Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R (R Z6877 u68 68) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4810 u72 72),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1512,Z5486,Z1512,Z1512⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6087,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3359,(R (R Z7029 u108 108) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z731 15),(R Z4889 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1843,(R Z5579 u90 90),Z1843,Z1843⟩,⟨Z2688,(R Z6486 u118 118),Z2688,Z2688⟩,⟨Z3649,Z7374,Z3649,Z3649⟩⟩,⟨⟨(R u82 Z998 82),Z5154,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z5727 u96 96),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u113 Z2958 113),(R Z6727 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3875,Z7670,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4148 u96 96),(R Z7710 u118 118),(R u65 Z19 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z5217,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2133,(R (R Z5747 u48 48) u96 96),Z2133,Z2133⟩,⟨(R Z3015 u90 90),(R (R Z6777 u68 68) u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u24 Z365 24),Z4700,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1388,(R Z5426 u90 90),Z1388,Z1388⟩,⟨Z2328,(R Z5959 u68 68),Z2328,Z2328⟩,⟨Z3210,Z6968,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z646 79),(R Z4832 u72 72),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1629,Z5508,Z1629,Z1629⟩,⟨Z2541,Z6155,Z2541,Z2541⟩,⟨Z3465,(R Z7113 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z757 79),Z5068,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 (R u34 Z1931 34) 38),Z5615,(R u38 (R u34 Z1931 34) 38),(R u38 (R u34 Z1931 34) 38)⟩,⟨(R Z2750 u118 118),Z6618,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3724,Z7569,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4356 u48 48),(R Z7732 u118 118),(R u65 Z66 65)⟩,⟨(R u24 Z1199 24),Z5244,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u34 Z2153 34),Z5773,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3068,(R (R Z6827 u68 68) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4764 u48 48) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1428 76),Z5444,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2358,(R Z6027 u68 68),Z2358,Z2358⟩,⟨(R u63 Z3247 63),Z6986,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z694,(R (R Z4852 u72 72) u96 96),Z694,Z694⟩,⟨Z1800,(R Z5531 u90 90),Z1800,Z1800⟩,⟨(R u113 Z2624 113),(R Z6286 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3570,Z7151,Z3570,Z3570⟩⟩,⟨⟨Z922,(R (R Z5104 u90 90) u96 96),Z922,Z922⟩,⟨Z2004,(R Z5660 u96 96),Z2004,Z2004⟩,⟨(R u127 Z2849 127),(R Z6668 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3774,(R Z7616 u118 118),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z194,(R Z4532 u96 96),(R (R Z7810 u108 108) u118 118),Z194⟩,⟨(R (R Z1283 u81 81) u90 90),Z5269,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2204,Z5823,Z2204,Z2204⟩,⟨(R (R Z3118 u108 108) u128 128),(R Z6856 u68 68),(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4782 u72 72),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1494,Z5465,Z1494,Z1494⟩,⟨(R Z2396 u102 102),Z6060,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3273 63),Z7015,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z716,(R Z4877 u72 72),Z716,Z716⟩,⟨Z1827,(R Z5559 u90 90),Z1827,Z1827⟩,⟨Z2672,Z6407,Z2672,Z2672⟩,⟨Z3617,Z7329,Z3617,Z3617⟩⟩,⟨⟨(R Z967 u81 81),(R Z5138 u96 96),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u38 Z2033 38),Z5706,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2912,(R Z6703 u118 118),Z2912,Z2912⟩,⟨Z3854,(R Z7641 u118 118),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z4636 u48 48),(R (R Z7844 u108 108) u118 118),(R u38 Z262 38)⟩,⟨Z1311,(R Z5303 u48 48),Z1311,Z1311⟩,⟨Z2256,(R Z5853 u48 48),Z2256,Z2256⟩,⟨(R u127 Z3163 127),(R Z6882 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4814 u72 72) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1526 u22 22),(R Z5490 u48 48),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2504 u128 128),Z6092,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3392,(R Z7034 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z737 15),(R Z4893 u72 72),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),(R Z5584 u90 90),(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2693,Z6520,Z2693,Z2693⟩,⟨Z3675,(R Z7381 u118 118),Z3675,Z3675⟩⟩,⟨⟨(R (R Z1021 u68 68) u88 88),(R Z5174 u48 48),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z2083,(R Z5731 u96 96),Z2083,Z2083⟩,⟨Z2978,(R Z6732 u68 68),Z2978,Z2978⟩,⟨Z3880,Z7677,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4172,Z7717,(R u65 Z24 65)⟩,⟨Z1168,Z5221,Z1168,Z1168⟩,⟨(R u34 Z2138 34),(R Z5751 u96 96),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u63 Z3024 63),(R (R Z6791 u68 68) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u24 Z370 24),(R Z4716 u48 48),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1393,(R Z5430 u90 90),Z1393,Z1393⟩,⟨Z2339,(R Z5987 u68 68),Z2339,Z2339⟩,⟨(R (R Z3225 u118 118) u128 128),Z6973,(R (R Z3225 u118 118) u128 128),(R (R Z3225 u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4836 u72 72),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 (R u34 Z1723 34) 38),(R Z5515 u90 90),(R u38 (R u34 Z1723 34) 38),(R u38 (R u34 Z1723 34) 38)⟩,⟨(R u49 Z2546 49),(R Z6162 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3517,Z7121,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z766 15),Z5072,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 (R u34 Z1936 34) 38),(R Z5639 u48 48),(R u38 (R u34 Z1936 34) 38),(R u38 (R u34 Z1936 34) 38)⟩,⟨Z2806,(R Z6624 u118 118),Z2806,Z2806⟩,⟨Z3732,Z7579,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4408 u48 48) u90 90),Z7779,(R u1 Z92 1)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z5251,(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2169,Z5778,Z2169,Z2169⟩,⟨Z3086,(R Z6832 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z452 65),(R Z4769 u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5451,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u38 Z2368 38),Z6038,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3256 127),(R Z6990 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z702,(R (R Z4856 u72 72) u96 96),Z702,Z702⟩,⟨Z1813,(R (R Z5536 u90 90) u96 96),Z1813,Z1813⟩,⟨(R u113 Z2635 113),Z6302,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3578,Z7159,Z3578,Z3578⟩⟩,⟨⟨Z940,(R Z5112 u90 90),Z940,Z940⟩,⟨Z2010,(R Z5668 u48 48),Z2010,Z2010⟩,⟨Z2859,(R Z6675 u108 108),Z2859,Z2859⟩,⟨Z3811,(R (R Z7625 u108 108) u118 118),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4544 u96 96),(R Z7817 u118 118),(R u65 Z225 65)⟩,⟨Z1289,(R Z5273 u48 48),Z1289,Z1289⟩,⟨Z2215,(R Z5833 u48 48),Z2215,Z2215⟩,⟨(R (R Z3123 u108 108) u128 128),(R (R Z6864 u68 68) u108 108),(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4801 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1499,(R Z5469 u48 48),Z1499,Z1499⟩,⟨(R Z2400 u102 102),Z6071,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3323,Z7019,Z3323,Z3323⟩⟩,⟨⟨Z720,(R Z4881 u72 72),Z720,Z720⟩,⟨(R u34 Z1831 34),(R Z5567 u90 90),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2680,Z6439,Z2680,Z2680⟩,⟨Z3632,Z7342,Z3632,Z3632⟩⟩,⟨⟨(R u24 Z976 24),(R Z5143 u96 96),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u38 Z2042 38),(R Z5711 u96 96),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u113 Z2940 113),(R Z6711 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3861,Z7657,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),Z4656,(R (R Z7848 u108 108) u118 118),(R (R Z295 u72 72) u102 102)⟩,⟨Z1341,(R Z5308 u48 48),Z1341,Z1341⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z5863 u48 48),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3175,Z6894,Z3175,Z3175⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R Z4819 u72 72) u90 90),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨(R u86 Z1546 86),(R Z5495 u48 48),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2514 49),Z6098,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3415,(R Z7063 u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z744 79),(R Z4897 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1911,Z5596,Z1911,Z1911⟩,⟨Z2697,(R Z6528 u118 118),Z2697,Z2697⟩,⟨Z3683,(R Z7395 u118 118),Z3683,Z3683⟩⟩,⟨⟨(R Z1048 u22 22),(R Z5183 u48 48),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2107 u33 33),(R Z5735 u96 96),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z2989,(R (R Z6743 u68 68) u108 108),Z2989,Z2989⟩,⟨Z3884,(R Z7681 u108 108),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4212 u96 96),(R Z7724 u108 108),(R u65 Z32 65)⟩,⟨(R Z1179 u88 88),(R Z5228 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u34 Z2144 34),Z5763,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R u127 Z3049 127),(R (R Z6813 u68 68) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4753 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1398,Z5435,Z1398,Z1398⟩,⟨Z2345,(R Z6007 u68 68),Z2345,Z2345⟩,⟨(R u63 Z3232 63),(R Z6977 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z669,(R Z4841 u72 72),Z669,Z669⟩,⟨(R Z1786 u33 33),(R Z5519 u90 90),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6252,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3546,(R Z7126 u118 118),Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5092,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 (R u34 Z1943 34) 38),Z5650,(R u38 (R u34 Z1943 34) 38),(R u38 (R u34 Z1943 34) 38)⟩,⟨(R u63 Z2823 63),Z6639,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3738,(R Z7583 u108 108),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4460,Z7795,(R u65 Z128 65)⟩,⟨Z1239,(R Z5258 u96 96),Z1239,Z1239⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5783 u48 48),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3094,(R (R Z6837 u68 68) u118 118),Z3094,Z3094⟩⟩,⟨⟨Z476,(R (R Z4773 u72 72) u96 96),Z476,Z476⟩,⟨Z1468,(R Z5456 u96 96),Z1468,Z1468⟩,⟨Z2380,Z6044,Z2380,Z2380⟩,⟨(R u127 Z3260 127),Z7006,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z707,(R Z4861 u72 72),Z707,Z707⟩,⟨Z1818,(R (R Z5540 u90 90) u96 96),Z1818,Z1818⟩,⟨Z2656,(R Z6331 u108 108),Z2656,Z2656⟩,⟨Z3593,(R (R Z7165 u108 108) u118 118),Z3593,Z3593⟩⟩,⟨⟨Z950,Z5121,Z950,Z950⟩,⟨Z2022,Z5690,Z2022,Z2022⟩,⟨(R u24 Z2878 24),(R (R Z6684 u108 108) u118 118),(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3827,Z7631,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4568,(R Z7830 u118 118),(R u65 Z233 65)⟩,⟨Z1295,Z5287,Z1295,Z1295⟩,⟨(R Z2236 u108 108),Z5841,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3127 63),(R (R Z6872 u68 68) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4806 u72 72),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1504,Z5481,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6080,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3351,(R Z7025 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4885 u48 48) u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1835,(R (R Z5573 u48 48) u90 90),Z1835,Z1835⟩,⟨Z2684,Z6450,Z2684,Z2684⟩,⟨Z3639,(R Z7351 u118 118),Z3639,Z3639⟩⟩,⟨⟨Z980,(R Z5147 u96 96),Z980,Z980⟩,⟨Z2062,(R Z5715 u96 96),Z2062,Z2062⟩,⟨(R u113 Z2952 113),(R Z6720 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3866,Z7663,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4672,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1364,Z5312,Z1364,Z1364⟩,⟨Z2312,(R Z5870 u48 48),Z2312,Z2312⟩,⟨Z3196,Z6900,Z3196,Z3196⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R Z4823 u72 72) u90 90),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5499 u48 48),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),Z6122,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3451,(R Z7077 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z748 79),(R Z4901 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1918 u102 102),(R Z5602 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2706 49),Z6587,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3697,Z7422,Z3697,Z3697⟩⟩,⟨⟨(R u86 Z1057 86),Z5192,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2112,(R (R Z5739 u48 48) u96 96),Z2112,Z2112⟩,⟨Z2997,(R Z6767 u68 68),Z2997,Z2997⟩,⟨(R Z3992 u72 72),Z7698,(R Z3992 u72 72),(R Z3992 u72 72)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4028 u72 72),(R Z7707 u108 108),(R u1 Z9 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z5214,(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2128,(R Z5744 u96 96),Z2128,Z2128⟩,⟨Z3012,(R (R Z6774 u68 68) u108 108),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z346 79),Z4688,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1371,(R Z5423 u90 90),Z1371,Z1371⟩,⟨Z2319,(R Z5954 u68 68),Z2319,Z2319⟩,⟨Z3202,Z6939,Z3202,Z3202⟩⟩,⟨⟨(R u15 Z622 15),(R Z4828 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u24 Z1617 24),(R Z5505 u48 48),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2534 113),Z6143,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3458,Z7106,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z753 79),(R Z5062 u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 (R u34 Z1925 34) 38),(R Z5607 u96 96),(R u38 (R u34 Z1925 34) 38),(R u38 (R u34 Z1925 34) 38)⟩,⟨(R u113 Z2743 113),(R Z6610 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3718,(R (R Z7481 u108 108) u118 118),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z4329,Z7729,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u24 Z1190 24),(R Z5236 u96 96),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u34 Z2150 34),(R Z5770 u48 48),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨(R u127 Z3061 127),(R Z6822 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4758 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1407,Z5441,Z1407,Z1407⟩,⟨Z2355,(R (R Z6022 u68 68) u118 118),Z2355,Z2355⟩,⟨(R u63 Z3239 63),Z6983,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z691,(R Z4848 u72 72),Z691,Z691⟩,⟨Z1797,(R (R Z5528 u48 48) u90 90),Z1797,Z1797⟩,⟨(R u113 Z2621 113),Z6279,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3564,Z7146,Z3564,Z3564⟩⟩,⟨⟨(R u86 (R u82 Z909 82) 86),Z5100,(R u86 (R u82 Z909 82) 86),(R u86 (R u82 Z909 82) 86)⟩,⟨Z1999,(R Z5657 u96 96),Z1999,Z1999⟩,⟨(R u127 Z2841 127),Z6659,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3765,(R Z7603 u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4516 u96 96),(R Z7806 u118 118),(R Z163 u12 12)⟩,⟨Z1277,(R Z5265 u96 96),Z1277,Z1277⟩,⟨Z2192,Z5817,Z2192,Z2192⟩,⟨Z3101,(R Z6853 u68 68),Z3101,Z3101⟩⟩,⟨⟨Z484,(R Z4779 u72 72),Z484,Z484⟩,⟨Z1480,(R Z5461 u96 96),Z1480,Z1480⟩,⟨Z2390,Z6056,Z2390,Z2390⟩,⟨(R u63 Z3268 63),Z7012,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z713,(R Z4866 u72 72),Z713,Z713⟩,⟨Z1823,(R Z5548 u90 90),Z1823,Z1823⟩,⟨Z2668,(R Z6344 u118 118),Z2668,Z2668⟩,⟨Z3614,(R Z7172 u118 118),Z3614,Z3614⟩⟩,⟨⟨(R Z964 u81 81),Z5135,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2029,Z5699,Z2029,Z2029⟩,⟨(R (R (R Z2909 u88 88) u118 118) u128 128),Z6699,(R (R (R Z2909 u88 88) u118 118) u128 128),(R (R (R Z2909 u88 88) u118 118) u128 128)⟩,⟨Z3842,Z7637,Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z247,Z4588,Z7839,Z247⟩,⟨Z1307,Z5297,Z1307,Z1307⟩,⟨Z2244,(R Z5849 u48 48),Z2244,Z2244⟩,⟨(R u127 Z3153 127),(R Z6878 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4811 u72 72),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1513,Z5487,Z1513,Z1513⟩,⟨Z2495,Z6088,Z2495,Z2495⟩,⟨Z3372,(R Z7030 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4890 u48 48) u72 72),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1850,(R (R Z5581 u48 48) u90 90),Z1850,Z1850⟩,⟨Z2690,Z6490,Z2690,Z2690⟩,⟨Z3651,(R Z7375 u118 118),Z3651,Z3651⟩⟩,⟨⟨(R u82 Z1000 82),Z5156,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R Z5728 u48 48) u96 96),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨Z2961,(R Z6728 u68 68),Z2961,Z2961⟩,⟨Z3876,(R Z7671 u118 118),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4152,Z7711,(R u65 Z20 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z5218 u48 48),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2134,(R (R Z5748 u48 48) u96 96),Z2134,Z2134⟩,⟨(R Z3016 u90 90),(R Z6778 u68 68),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z366,Z4704,Z366,Z366⟩,⟨Z1389,(R (R Z5427 u48 48) u90 90),Z1389,Z1389⟩,⟨Z2329,(R Z5978 u68 68),Z2329,Z2329⟩,⟨Z3213,(R Z6969 u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z647 79),(R Z4833 u72 72),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5510 u90 90) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2542 49),Z6156,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3467,Z7117,Z3467,Z3467⟩⟩,⟨⟨Z758,(R Z5069 u48 48),Z758,Z758⟩,⟨(R u38 Z1932 38),(R Z5628 u48 48),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u38 Z2765 38),Z6620,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3725,Z7571,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4360,(R Z7771 u108 108),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u24 Z1200 24),Z5245,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u34 Z2154 34),Z5774,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3071,(R Z6828 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z447 65),(R Z4765 u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1429,Z5446,Z1429,Z1429⟩,⟨(R u38 Z2365 38),Z6030,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3253 127),(R Z6987 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z695,(R (R Z4853 u72 72) u96 96),Z695,Z695⟩,⟨Z1801,(R (R Z5532 u90 90) u96 96),Z1801,Z1801⟩,⟨(R u113 Z2632 113),(R Z6287 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3572,Z7155,Z3572,Z3572⟩⟩,⟨⟨Z934,(R Z5105 u90 90),Z934,Z934⟩,⟨Z2006,(R Z5661 u96 96),Z2006,Z2006⟩,⟨(R u127 Z2850 127),Z6670,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3793,Z7617,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4536 u96 96),(R Z7811 u108 108),(R u1 Z200 1)⟩,⟨(R (R Z1285 u81 81) u90 90),Z5270,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2210,(R Z5824 u48 48),Z2210,Z2210⟩,⟨(R Z3119 u128 128),(R (R Z6858 u68 68) u108 108),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z492,(R Z4783 u72 72),Z492,Z492⟩,⟨Z1495,Z5466,Z1495,Z1495⟩,⟨Z2397,Z6067,Z2397,Z2397⟩,⟨Z3317,Z7016,Z3317,Z3317⟩⟩,⟨⟨Z717,(R Z4878 u72 72),Z717,Z717⟩,⟨Z1828,(R (R Z5562 u48 48) u90 90),Z1828,Z1828⟩,⟨Z2673,(R Z6431 u108 108),Z2673,Z2673⟩,⟨Z3618,Z7331,Z3618,Z3618⟩⟩,⟨⟨(R Z969 u81 81),(R Z5140 u96 96),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u38 Z2034 38),Z5707,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u49 Z2920 49),(R Z6704 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3858,Z7642,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4640,(R Z7845 u108 108),(R Z268 u22 22)⟩,⟨(R Z1312 u18 18),Z5304,(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨(R Z2263 u48 48),(R Z5857 u48 48),(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨(R u127 Z3164 127),(R (R Z6883 u68 68) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z594 76),(R (R (R Z4815 u72 72) u90 90) u96 96),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u86 Z1534 86),Z5491,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6094 u118 118),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3395,Z7035,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4894 u48 48) u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u108 108),(R Z5585 u90 90),(R (R (R Z1870 u68 68) u98 98) u108 108),(R (R (R Z1870 u68 68) u98 98) u108 108)⟩,⟨Z2694,Z6522,Z2694,Z2694⟩,⟨Z3677,(R (R Z7390 u108 108) u118 118),Z3677,Z3677⟩⟩,⟨⟨Z1023,Z5175,Z1023,Z1023⟩,⟨Z2084,(R Z5732 u96 96),Z2084,Z2084⟩,⟨Z2981,(R Z6735 u68 68),Z2981,Z2981⟩,⟨Z3881,(R Z7678 u108 108),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4173 u48 48),Z7720,(R u65 Z25 65)⟩,⟨Z1174,(R Z5222 u90 90),Z1174,Z1174⟩,⟨Z2139,(R Z5752 u96 96),Z2139,Z2139⟩,⟨(R u63 Z3025 63),(R Z6807 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4720 u48 48),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1394,Z5431,Z1394,Z1394⟩,⟨Z2342,(R Z5995 u68 68),Z2342,Z2342⟩,⟨(R Z3226 u128 128),Z6974,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4837 u72 72),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u34 (R Z1736 u33 33) 34),(R Z5516 u90 90),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨(R u49 (R u34 Z2547 34) 49),(R Z6163 u118 118),(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3519,(R Z7123 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5089,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u38 (R u34 Z1937 34) 38),Z5641,(R u38 (R u34 Z1937 34) 38),(R u38 (R u34 Z1937 34) 38)⟩,⟨(R u63 Z2814 63),Z6627,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3733,Z7580,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4416 u90 90),(R Z7788 u108 108),(R u1 Z104 1)⟩,⟨Z1235,(R Z5254 u48 48),Z1235,Z1235⟩,⟨Z2172,(R Z5779 u48 48),Z2172,Z2172⟩,⟨Z3087,(R (R Z6834 u68 68) u108 108),Z3087,Z3087⟩⟩,⟨⟨Z455,(R (R Z4770 u72 72) u90 90),Z455,Z455⟩,⟨Z1447,Z5452,Z1447,Z1447⟩,⟨Z2375,Z6039,Z2375,Z2375⟩,⟨(R u127 Z3257 127),Z6991,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z703,(R (R Z4857 u72 72) u96 96),Z703,Z703⟩,⟨Z1814,(R (R Z5537 u90 90) u96 96),Z1814,Z1814⟩,⟨(R u113 Z2636 113),Z6306,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3579,(R Z7161 u118 118),Z3579,Z3579⟩⟩,⟨⟨Z941,(R Z5113 u90 90),Z941,Z941⟩,⟨Z2013,Z5669,Z2013,Z2013⟩,⟨Z2871,(R Z6679 u108 108),Z2871,Z2871⟩,⟨Z3813,(R Z7626 u108 108),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4552 u96 96),(R Z7824 u108 108),(R u65 Z226 65)⟩,⟨Z1291,Z5274,Z1291,Z1291⟩,⟨Z2229,(R Z5834 u48 48),Z2229,Z2229⟩,⟨Z3124,(R Z6866 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4802 u72 72) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1500,Z5470,Z1500,Z1500⟩,⟨Z2401,Z6072,Z2401,Z2401⟩,⟨Z3324,(R Z7020 u118 118),Z3324,Z3324⟩⟩,⟨⟨Z721,(R Z4882 u72 72),Z721,Z721⟩,⟨(R u34 Z1832 34),(R Z5569 u90 90),(R u34 Z1832 34),(R u34 Z1832 34)⟩,⟨Z2681,(R Z6442 u118 118),Z2681,Z2681⟩,⟨Z3633,Z7344,Z3633,Z3633⟩⟩,⟨⟨(R u24 Z977 24),(R (R Z5144 u48 48) u96 96),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R u38 Z2043 38),(R Z5712 u96 96),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u113 Z2943 113),(R Z6712 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3862,Z7659,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z300,(R Z4660 u48 48),(R Z7849 u118 118),Z300⟩,⟨Z1343,(R Z5309 u48 48),Z1343,Z1343⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z5864 u48 48),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,⟨Z3177,(R Z6896 u108 108),Z3177,Z3177⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4820 u72 72) u90 90),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5496,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2518 49),Z6099,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3417,Z7065,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4898 u48 48) u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1912,(R Z5598 u96 96),Z1912,Z1912⟩,⟨Z2698,Z6530,Z2698,Z2698⟩,⟨Z3684,Z7396,Z3684,Z3684⟩⟩,⟨⟨(R u86 Z1051 86),(R Z5187 u48 48),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z2108 u33 33),(R Z5736 u96 96),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨Z2990,(R Z6745 u68 68),Z2990,Z2990⟩,⟨Z3885,(R Z7683 u118 118),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4228,(R (R Z7725 u108 108) u118 118),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1180 u88 88),(R (R Z5231 u48 48) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u34 Z2145 34),(R Z5764 u48 48),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R u127 Z3050 127),(R (R Z6816 u68 68) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4754 u72 72) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1399,Z5436,Z1399,Z1399⟩,⟨Z2347,(R (R Z6011 u68 68) u108 108),Z2347,Z2347⟩,⟨(R u63 Z3233 63),Z6978,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z671,(R Z4843 u72 72),Z671,Z671⟩,⟨(R Z1787 u33 33),(R Z5520 u90 90),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6262,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3553,Z7127,Z3553,Z3553⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5095,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1948 38),Z5652,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u63 Z2826 63),Z6643,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3739,Z7585,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4472 u96 96),Z7797,(R u65 Z129 65)⟩,⟨Z1259,(R Z5261 u96 96),Z1259,Z1259⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5784 u48 48),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨Z3095,(R Z6838 u68 68),Z3095,Z3095⟩⟩,⟨⟨Z478,(R Z4774 u72 72),Z478,Z478⟩,⟨Z1469,(R Z5457 u96 96),Z1469,Z1469⟩,⟨Z2381,Z6050,Z2381,Z2381⟩,⟨(R u127 Z3261 127),(R Z7007 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z708,(R Z4862 u72 72),Z708,Z708⟩,⟨(R u34 Z1819 34),(R (R Z5541 u90 90) u96 96),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2661,Z6336,Z2661,Z2661⟩,⟨Z3595,(R Z7166 u108 108),Z3595,Z3595⟩⟩,⟨⟨Z951,(R Z5127 u96 96),Z951,Z951⟩,⟨Z2024,Z5692,Z2024,Z2024⟩,⟨Z2880,(R Z6687 u108 108),Z2880,Z2880⟩,⟨Z3828,(R Z7632 u118 118),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4572,(R Z7832 u118 118),(R u65 Z237 65)⟩,⟨Z1298,Z5289,Z1298,Z1298⟩,⟨(R Z2237 u108 108),(R Z5843 u48 48),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3128 63),(R Z6873 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4807 u72 72),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1506,Z5482,Z1506,Z1506⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6082 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3352,Z7026,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z727 15),(R Z4886 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1836,(R Z5574 u90 90),Z1836,Z1836⟩,⟨Z2685,Z6463,Z2685,Z2685⟩,⟨Z3641,Z7352,Z3641,Z3641⟩⟩,⟨⟨(R u24 Z987 24),Z5150,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2064,(R Z5716 u96 96),Z2064,Z2064⟩,⟨(R u113 Z2953 113),(R Z6723 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3868,(R Z7665 u118 118),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4676,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1366,(R Z5418 u90 90),Z1366,Z1366⟩,⟨Z2313,Z5872,Z2313,Z2313⟩,⟨Z3197,Z6921,Z3197,Z3197⟩⟩,⟨⟨Z618,(R (R Z4824 u72 72) u90 90),Z618,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5500,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),Z6126,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3452,(R Z7080 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z749 79),(R Z4902 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1919 u102 102),(R Z5603 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2707 49),(R Z6595 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3699,(R Z7429 u108 108),Z3699,Z3699⟩⟩,⟨⟨(R u86 Z1058 86),(R Z5208 u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2115,(R Z5740 u96 96),Z2115,Z2115⟩,⟨Z3002,(R Z6768 u68 68),Z3002,Z3002⟩,⟨(R (R Z3996 u72 72) u90 90),(R Z7700 u108 108),(R (R Z3996 u72 72) u90 90),(R (R Z3996 u72 72) u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32074 ok32074)
