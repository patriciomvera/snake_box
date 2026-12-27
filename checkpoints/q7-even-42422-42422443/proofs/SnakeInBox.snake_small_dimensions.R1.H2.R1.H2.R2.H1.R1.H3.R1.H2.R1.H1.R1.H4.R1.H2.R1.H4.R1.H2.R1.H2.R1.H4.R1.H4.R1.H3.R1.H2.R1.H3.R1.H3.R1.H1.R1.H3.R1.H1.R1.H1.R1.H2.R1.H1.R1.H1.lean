import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s27776 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150449851752004452406) (lf 57349) (lf 57349)) (node (lf 7718002739) (lf 972875382422962226) (lf 7718002739) (lf 7718002739)) (node (lf 5973368901) (lf 990868890815528972) (lf 5973368901) (lf 5973368901)) (lf 1153060609204125884)) (node (node (lf 112710479093893) (lf 136355548954736) (lf 112710479093893) (lf 112710479093893)) (node (lf 9224227824150619963546) (lf 1099000917913403462) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725718605853) (lf 990907376675291218) (lf 68725718605853) (lf 68725718605853)) (lf 3227941)) (node (node (lf 1269787) (lf 909804096918732812) (lf 1269787) (lf 1269787)) (node (lf 127008023109831) (lf 107756703219720) (lf 127008023109831) (lf 127008023109831)) (node (lf 909419) (lf 7969840207837843128358) (lf 909419) (lf 909419)) (lf 3318163)) (node (node (lf 1826959) (lf 111063492804644) (lf 1826959) (lf 1826959)) (node (lf 6241755205) (lf 909808497985142796) (lf 6241755205) (lf 6241755205)) (node (lf 138555110105316) (lf 8117540271112959230008) (lf 138555110105316) (lf 138555110105316)) (lf 109961632350236))) (node (node (node (lf 2483134469) (lf 113262583201856) (lf 2483134469) (lf 2483134469)) (node (lf 4094107685) (lf 105015709335608) (lf 4094107685) (lf 4094107685)) (node (lf 119311441748119) (lf 846767999343362086) (lf 119311441748119) (lf 119311441748119)) (lf 2023647)) (node (node (lf 11745222791) (lf 122606686879752) (lf 11745222791) (lf 11745222791)) (node (lf 139101174472861) (lf 990907373118521426) (lf 139101174472861) (lf 139101174472861)) (node (lf 1826911) (lf 91266444738596) (lf 1826911) (lf 1826911)) (lf 3424567)) (node (node (lf 51131384569869) (lf 9932890148) (lf 51131384569869) (lf 51131384569869)) (node (lf 57729259986953) (lf 882803388063301640) (lf 57729259986953) (lf 57729259986953)) (node (lf 1639378441600794700) (lf 846770195413827626) (lf 1639378441600794700) (lf 1639378441600794700)) (lf 3342701)) (node (node (lf 1324114369164140550) (lf 134148203995172) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 112713499443340) (lf 990868890009763852) (lf 112713499443340) (lf 112713499443340)) (node (lf 2039929) (lf 9002956967253887303740) (lf 2039929) (lf 2039929)) (lf 138548935098396))) (node (node (node (lf 13356032135) (lf 131954818023496) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925158) (lf 891820484734795844) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 990889784489246770) (lf 8120901705) (lf 8120901705)) (lf 17248952513)) (node (node (lf 14161191059) (lf 122609640030216) (lf 14161191059) (lf 14161191059)) (node (lf 11806208975238779568160) (lf 1098999263142862940) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990891) (lf 891816085010481188) (lf 1990891) (lf 1990891)) (lf 3162439)) (node (node (lf 121506840682637) (lf 111063493410890) (lf 121506840682637) (lf 121506840682637)) (node (lf 14497161414) (lf 891816085010481160) (lf 14497161414) (lf 14497161414)) (node (lf 8657969257) (lf 9002857882564526833714) (lf 8657969257) (lf 8657969257)) (lf 7379400270195359711248)) (node (node (lf 129205167022219) (lf 1004423674323501094) (lf 129205167022219) (lf 129205167022219)) (node (lf 5302231113) (lf 801717706465624076) (lf 5302231113) (lf 5302231113)) (node (lf 1153058410315284664) (lf 8117477228414757322822) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 109964048269376))) (node (node (node (lf 11476885643) (lf 117661569302606) (lf 11476885643) (lf 11476885643)) (node (lf 16711688377) (lf 1099000917779185732) (lf 16711688377) (lf 16711688377)) (node (lf 138003542139083) (lf 972880883537870908) (lf 138003542139083) (lf 138003542139083)) (lf 3195149)) (node (node (lf 450583) (lf 122604942032908) (lf 450583) (lf 450583)) (node (lf 125907571875973) (lf 93468420816904) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449944167) (lf 111057654333476) (lf 7449944167) (lf 7449944167)) (lf 3293521)) (node (node (lf 188431) (lf 134155385077876) (lf 188431) (lf 188431)) (node (lf 129207314768011) (lf 108858631045128) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846315699) (lf 8117414170323392626744) (lf 16846315699) (lf 16846315699)) (lf 109960827043856)) (node (node (lf 96218744414351) (lf 105014769811498) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 7748515293456293724172) (lf 1728595) (lf 1728595)) (lf 9298289549712696230074) (lf 119860458373196)))) (node (node (node (node (lf 1161938600137375748) (lf 113261912113206) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 133603213598867) (lf 97863514972210) (lf 133603213598867) (lf 133603213598867)) (node (lf 7852417093) (lf 97866467393572) (lf 7852417093) (lf 7852417093)) (lf 974943)) (node (node (lf 918820095555379338) (lf 118760074371160) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 35738222026781) (lf 972888576562495562) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718491165) (lf 118757188763736) (lf 68725718491165) (lf 68725718491165)) (lf 3211559)) (node (node (lf 10537361555) (lf 972854491702034444) (lf 10537361555) (lf 10537361555)) (node (lf 1035941177416278150) (lf 118753161674760) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040943819) (lf 7453367402570055188518) (lf 16040943819) (lf 16040943819)) (lf 3228003)) (node (node (lf 4362346525) (lf 115455096930340) (lf 4362346525) (lf 4362346525)) (node (lf 6241755149) (lf 81373256548364) (lf 6241755149) (lf 6241755149)) (node (lf 8121147447) (lf 1098979471933636664) (lf 8121147447) (lf 8121147447)) (lf 138548935098396))) (node (node (node (lf 13221601413) (lf 136352327729216) (lf 13221601413) (lf 13221601413)) (node (lf 1387172460931514418) (lf 909830485197799484) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 118211661586583) (lf 990883187419480102) (lf 118211661586583) (lf 118211661586583)) (lf 9445859000902036996286)) (node (node (lf 1187857) (lf 105015708942344) (lf 1187857) (lf 1187857)) (node (lf 138551150198940) (lf 1098993770618060882) (lf 138551150198940) (lf 138551150198940)) (node (lf 1827035) (lf 828760191729549348) (lf 1827035) (lf 1827035)) (lf 3350935)) (node (node (lf 85837127663781805736280076) (lf 122606956216362) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57730333745221) (lf 990889780730806280) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449731119) (lf 9002983978956046925866) (lf 7449731119) (lf 7449731119)) (lf 3375481)) (node (node (lf 12282290311) (lf 1004400584578973734) (lf 12282290311) (lf 12282290311)) (node (lf 1695823) (lf 6936723446222775697420) (lf 1695823) (lf 1695823)) (node (lf 113643749955258445950812216) (lf 990895279094595644) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1425454))) (node (node (node (lf 1138699) (lf 9298276015816687157320) (lf 1138699) (lf 1138699)) (node (lf 1515577) (lf 1004413780731969604) (lf 1515577) (lf 1515577)) (node (lf 136903762043081) (lf 882806691967041592) (lf 136903762043081) (lf 136903762043081)) (lf 3195139)) (node (node (lf 14161240211) (lf 122610311200776) (lf 14161240211) (lf 14161240211)) (node (lf 12953559225) (lf 81373255794696) (lf 12953559225) (lf 12953559225)) (node (lf 7852597349) (lf 990895278289027108) (lf 7852597349) (lf 7852597349)) (lf 3293511)) (node (node (lf 121508719730837) (lf 115458653806674) (lf 121508719730837) (lf 121508719730837)) (node (lf 12175256455500821782538) (lf 990895278289027080) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7852679251) (lf 9002893911361545863218) (lf 7852679251) (lf 7852679251)) (lf 95667175669776)) (node (node (lf 128655344099466) (lf 1099000915765919782) (lf 128655344099466) (lf 128655344099466)) (node (lf 5302198289) (lf 7305739392490930634764) (lf 5302198289) (lf 5302198289)) (node (lf 1153058410180837560) (lf 990902975675990090) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 1572928))) (node (node (node (lf 1155085) (lf 9298140911126400680014) (lf 1155085) (lf 1155085)) (node (lf 94905178124558541550665754) (lf 945864786217418822) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407790235) (lf 891820488291565636) (lf 138003407790235) (lf 138003407790235)) (lf 3424537)) (node (node (lf 12282159251) (lf 860285394758287372) (lf 12282159251) (lf 12282159251)) (node (lf 1026932878649892996) (lf 107762072190984) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16040911047) (lf 990910671452045348) (lf 16040911047) (lf 16040911047)) (lf 3277139)) (node (node (lf 1319063) (lf 122606955348004) (lf 1319063) (lf 1319063)) (node (lf 1053962173263995018) (lf 115455700910088) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 8121131123) (lf 7453367412465659838520) (lf 8121131123) (lf 8121131123)) (lf 112159850332176)) (node (node (lf 1433745) (lf 1099000916034355242) (lf 1433745) (lf 1433745)) (node (lf 63228026216531) (lf 9002893890470824935436) (lf 63228026216531) (lf 63228026216531)) (lf 8389369917) (lf 138552156323916)))) (node (node (node (node (lf 1138823) (lf 105565599039546) (lf 1138823) (lf 1138823)) (node (lf 133053390676114) (lf 1004410481391730744) (lf 133053390676114) (lf 133053390676114)) (node (lf 7852499013) (lf 108861583835172) (lf 7852499013) (lf 7852499013)) (lf 2105583)) (node (node (lf 5301739535) (lf 76972189384712) (lf 5301739535) (lf 5301739535)) (node (lf 68723570860061) (lf 111063493050442) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766813) (lf 134150351650920) (lf 139103053766813) (lf 139103053766813)) (lf 3309867)) (node (node (lf 12550627475) (lf 1004423672578670604) (lf 12550627475) (lf 12550627475)) (node (lf 4899528773) (lf 828755793682972680) (lf 4899528773) (lf 4899528773)) (node (lf 15772246187) (lf 6789203553321033809962) (lf 15772246187) (lf 15772246187)) (lf 3211625)) (node (node (lf 10805813393) (lf 122610042732580) (lf 10805813393) (lf 10805813393)) (node (lf 5167947789) (lf 801717702841630732) (lf 5167947789) (lf 5167947789)) (node (lf 16712130775) (lf 8117450201319434911804) (lf 16712130775) (lf 16712130775)) (lf 105563585773596))) (node (node (node (lf 1006706695) (lf 7896134315027861192776) (lf 1006706695) (lf 1006706695)) (node (lf 93696104730989123407855638) (lf 1004423675799896124) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 846770198366617642) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 8658034801)) (node (node (lf 9731956877) (lf 108864469516296) (lf 9731956877) (lf 9731956877)) (node (lf 516155) (lf 1004423677678944344) (lf 516155) (lf 516155)) (node (lf 876645) (lf 990889780730806308) (lf 876645) (lf 876645)) (lf 3506497)) (node (node (lf 121506572230805) (lf 105015978131516) (lf 121506572230805) (lf 121506572230805)) (node (lf 5973286921) (lf 882806686598234120) (lf 5973286921) (lf 5973286921)) (node (lf 16175194287) (lf 7969822200036403380274) (lf 16175194287) (lf 16175194287)) (lf 3539321)) (node (node (lf 1515687) (lf 882796792805621798) (lf 1515687) (lf 1515687)) (node (lf 113813078204559) (lf 8117315066942334484492) (lf 113813078204559) (lf 113813078204559)) (node (lf 136905775554777) (lf 891820485338775620) (lf 136905775554777) (lf 136905775554777)) (lf 136351656640566))) (node (node (node (lf 5033271307) (lf 117661435084876) (lf 5033271307) (lf 5033271307)) (node (lf 8120639543) (lf 1004421477313478724) (lf 8120639543) (lf 8120639543)) (node (lf 136354006221000) (lf 972878684514615352) (lf 136354006221000) (lf 136354006221000)) (lf 3293443)) (node (node (lf 85771907383428) (lf 134153237331976) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953526433) (lf 846753699786227720) (lf 12953526433) (lf 12953526433)) (node (lf 827461) (lf 945863679390810148) (lf 827461) (lf 827461)) (lf 3244363)) (node (node (lf 8117414157133615939732) (lf 122610043224152) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 120410416455883) (lf 909834881834975240) (lf 120410416455883) (lf 120410416455883)) (node (lf 7718199347) (lf 8117540267814424346674) (lf 7718199347) (lf 7718199347)) (lf 112159850332176)) (node (node (lf 11142328850567594852366) (lf 882810541734133802) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583932433) (lf 828739304229896204) (lf 7583932433) (lf 7583932433)) (lf 16980599019) (lf 112163608428616))) (node (node (node (lf 9887797112474035109892) (lf 119861129461846) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 103916399583387) (lf 1004421477447696454) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029609626) (lf 107762072485956) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3440925)) (node (node (lf 14429905047) (lf 846753702135431180) (lf 14429905047) (lf 14429905047)) (node (lf 12027736550504854519879) (lf 118757188632584) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 15503777959) (lf 1098999263142838308) (lf 15503777959) (lf 15503777959)) (lf 3424599)) (node (node (lf 1269911) (lf 122607894986788) (lf 1269911) (lf 1269911)) (node (lf 630859) (lf 134148204068872) (lf 630859) (lf 630859)) (node (lf 1024117) (lf 882806689014251576) (lf 1024117) (lf 1024117)) (lf 8043744265628499492880)) (node (node (lf 1974465) (lf 1004406082942500914) (lf 1974465) (lf 1974465)) (node (lf 120410953375891) (lf 8117477196528920117260) (lf 120410953375891) (lf 120410953375891)) (lf 141304224719069) (lf 1785946)))) (node (node (node (node (lf 1089541) (lf 138550948364346) (lf 1089541) (lf 1089541)) (node (lf 7852204083) (lf 1004418177973239864) (lf 7852204083) (lf 7852204083)) (node (lf 103367511432038939215151126) (lf 120956211920932) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056431)) (node (node (lf 11745239183) (lf 14966489096) (lf 11745239183) (lf 11745239183)) (node (lf 8389107741) (lf 1099000918181838922) (lf 8389107741) (lf 8389107741)) (node (lf 138553297944732) (lf 909818389160312868) (lf 138553297944732) (lf 138553297944732)) (lf 3391797)) (node (node (lf 14698373275) (lf 1098983321835044876) (lf 14698373275) (lf 14698373275)) (node (lf 7047028807) (lf 93465468026888) (lf 7047028807) (lf 7047028807)) (node (lf 1639378441600843876) (lf 7969822195638356869162) (lf 1639378441600843876) (lf 1639378441600843876)) (lf 3178861)) (node (node (lf 1368103) (lf 12818645028) (lf 1368103) (lf 1368103)) (node (lf 121509793849485) (lf 891789696731217932) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577781975) (lf 7969903270327254335548) (lf 16577781975) (lf 16577781975)) (lf 113260167282716))) (node (node (node (lf 11208351879) (lf 117661166649416) (lf 11208351879) (lf 11208351879)) (node (lf 101717107859607) (lf 1098983325056270396) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901719) (lf 846774596413128754) (lf 8120901719) (lf 8120901719)) (lf 17249050865)) (node (node (lf 5570453523) (lf 111057050353672) (lf 5570453523) (lf 5570453523)) (node (lf 1564859) (lf 1099000919121363032) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 972878680487821348) (lf 1925349) (lf 1925349)) (lf 3195205)) (node (node (lf 88521223348365) (lf 107762072412228) (lf 88521223348365) (lf 88521223348365)) (node (lf 118760746303684) (lf 990893079265738760) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911023) (lf 7231970451485188653106) (lf 16040911023) (lf 16040911023)) (lf 3539325)) (node (node (lf 1342130966965346314) (lf 1004413778718703654) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 999912930287337614) (lf 6789203536828359393292) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 141303956283577) (lf 972885278631592004) (lf 141303956283577) (lf 141303956283577)) (lf 1523770))) (node (node (node (lf 11476770955) (lf 131955086458956) (lf 11476770955) (lf 11476770955)) (node (lf 8120705081) (lf 107759119622212) (lf 8120705081) (lf 8120705081)) (node (lf 50033349713947) (lf 882808890990297148) (lf 50033349713947) (lf 50033349713947)) (lf 3227913)) (node (node (lf 10470203524) (lf 81373256474636) (lf 10470203524) (lf 10470203524)) (node (lf 5167980613) (lf 990868890009567240) (lf 5167980613) (lf 5167980613)) (node (lf 6778560549) (lf 909835981346619428) (lf 6778560549) (lf 6778560549)) (lf 3178833)) (node (node (lf 270359) (lf 9932963935) (lf 270359) (lf 270359)) (node (lf 120410282221707) (lf 107759119400968) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443662515) (lf 1098976173398753330) (lf 16443662515) (lf 16443662515)) (lf 8043564121643404345360)) (node (node (lf 16040452267) (lf 1004418177033715754) (lf 16040452267) (lf 16040452267)) (node (lf 12396716463577138528272) (lf 8117414146134136815628) (lf 12396716463577138528272) (lf 12396716463577138528272)) (lf 16846315707) (lf 131954818023496))) (node (node (node (lf 112710479093899) (lf 138552827412566) (lf 112710479093899) (lf 112710479093899)) (node (lf 138001260109995) (lf 108858631249990) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369947) (lf 1098987170662613062) (lf 8389369947) (lf 8389369947)) (lf 3473695)) (node (node (lf 1261056277933719574) (lf 1004410478438940684) (lf 1261056277933719574) (lf 1261056277933719574)) (node (lf 127007486189767) (lf 93461307228168) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196222757368004680) (lf 7231925408891845099558) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3178845)) (node (node (lf 1237135) (lf 122608700391460) (lf 1237135) (lf 1237135)) (node (lf 42336231399437) (lf 828743704692326412) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135043461982863588) (lf 7969903268128231079992) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 131951059927056)) (node (node (lf 3959873587) (lf 909824987639660594) (lf 3959873587) (lf 3959873587)) (node (lf 133055269986450) (lf 945832894541742092) (lf 133055269986450) (lf 133055269986450)) (lf 1153060609606975708) (lf 138555109113976))))) (node (node (node (node (node (lf 90117) (lf 109963377180726) (lf 90117) (lf 90117)) (node (lf 102816619585683) (lf 1004421476105519154) (lf 102816619585683) (lf 102816619585683)) (node (lf 7852466259) (lf 1098955282677825548) (lf 7852466259) (lf 7852466259)) (lf 1056887)) (node (node (lf 702640716170477700) (lf 138554572243056) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9224227823600260169882) (lf 945866978798223434) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369933) (lf 115458653880402) (lf 8389369933) (lf 8389369933)) (lf 3309861)) (node (node (lf 3959660571) (lf 1004413776973873164) (lf 3959660571) (lf 3959660571)) (node (lf 118211393151111) (lf 108856349065224) (lf 118211393151111) (lf 118211393151111)) (node (lf 876619) (lf 8117414160427787976742) (lf 876619) (lf 876619)) (lf 3514795)) (node (node (lf 8191210140627507527822) (lf 111057050353700) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 630853) (lf 945837295004172300) (lf 630853) (lf 630853)) (node (lf 2023543) (lf 972878681561825336) (lf 2023543) (lf 2023543)) (lf 112160655638556))) (node (node (node (lf 4630618117) (lf 117660629778496) (lf 4630618117) (lf 4630618117)) (node (lf 7852236857) (lf 122607895380024) (lf 7852236857) (lf 7852236857)) (node (lf 135804250415303) (lf 882796796362391590) (lf 135804250415303) (lf 135804250415303)) (lf 2023615)) (node (node (lf 13892706439) (lf 105014769303560) (lf 13892706439) (lf 13892706439)) (node (lf 105565801365660) (lf 1004423677276291154) (lf 105565801365660) (lf 105565801365660)) (node (lf 778331) (lf 846770192460890148) (lf 778331) (lf 778331)) (lf 3506487)) (node (node (lf 10478020867438799962124) (lf 14966489124) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 5973286981) (lf 891810587452260360) (lf 5973286981) (lf 5973286981)) (node (lf 1957999) (lf 882798992432857130) (lf 1957999) (lf 1957999)) (lf 3285391)) (node (node (lf 12282355879) (lf 134155384815652) (lf 12282355879) (lf 12282355879)) (node (lf 120960038027404) (lf 76972793561100) (lf 120960038027404) (lf 120960038027404)) (node (lf 66528306077785) (lf 8117540273311982485564) (lf 66528306077785) (lf 66528306077785)) (lf 102266258800686))) (node (node (node (lf 891803995751956615) (lf 136352864600136) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 9076653869361651925142) (lf 1004411581708681284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729161) (lf 97866467835954) (lf 729161) (lf 729161)) (lf 1157563659344281792)) (node (node (lf 12013723795) (lf 118753631862792) (lf 12013723795) (lf 12013723795)) (node (lf 96718788228421268288241696) (lf 134153237332072) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 133056612319460) (lf 909830483788398628) (lf 133056612319460) (lf 133056612319460)) (lf 3211591)) (node (node (lf 121508719763613) (lf 111060607295562) (lf 121508719763613) (lf 121508719763613)) (node (lf 14497161412) (lf 909830483788398600) (lf 14497161412) (lf 14497161412)) (node (lf 925801) (lf 7305793456577180106802) (lf 925801) (lf 925801)) (lf 7895909104260166680592)) (node (node (lf 102266259726474) (lf 105014501376038) (lf 102266259726474) (lf 102266259726474)) (node (lf 7583948877) (lf 9002812825677532119052) (lf 7583948877) (lf 7583948877)) (node (lf 9445854497302812229816) (lf 945864780378947654) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 112163071557696))) (node (node (node (lf 13624369291) (lf 8855401038958056620110) (lf 13624369291) (lf 13624369291)) (node (lf 136352328261814) (lf 909835989198389318) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733373595) (lf 990895282047385660) (lf 121510733373595) (lf 121510733373595)) (lf 3244301)) (node (node (lf 712727) (lf 860278797688422412) (lf 712727) (lf 712727)) (node (lf 125907840311429) (lf 97866467393544) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274567) (lf 972892974139195428) (lf 7047274567) (lf 7047274567)) (lf 3342673)) (node (node (lf 778263) (lf 105014500835364) (lf 778263) (lf 778263)) (node (lf 1053962173398221003) (lf 972888576092618760) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16309182643) (lf 846777891995222072) (lf 16309182643) (lf 16309182643)) (lf 7600977371862391160848)) (node (node (lf 131403384971431) (lf 93465468461098) (lf 131403384971431) (lf 131403384971431)) (node (lf 6107619411) (lf 7969876222341210996748) (lf 6107619411) (lf 6107619411)) (lf 2072701) (lf 1671244)))) (node (node (node (node (lf 1106053) (lf 117659958689846) (lf 1106053) (lf 1106053)) (node (lf 102266796662930) (lf 1098983324385181746) (lf 102266796662930) (lf 102266796662930)) (node (lf 6241853509) (lf 101165002326052) (lf 6241853509) (lf 6241853509)) (lf 115457138689183988937637950)) (node (node (lf 918820095354028164) (lf 12818645087) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 68723839311931) (lf 1004421477716131914) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492372788972978204) (lf 1098997066267263064) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 3309863)) (node (node (lf 10537361547) (lf 1004421473555382284) (lf 10537361547) (lf 10537361547)) (node (lf 1035945575462789254) (lf 120952453365768) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16040943787) (lf 7969876236634862157862) (lf 16040943787) (lf 16040943787)) (lf 3309923)) (node (node (lf 270353) (lf 122609640030244) (lf 270353) (lf 270353)) (node (lf 630797) (lf 1098959682335047692) (lf 630797) (lf 630797)) (node (lf 7986667575) (lf 7453367414664683094076) (lf 7986667575) (lf 7986667575)) (lf 7379481341585722294300))) (node (node (node (lf 13221666949) (lf 138551351017536) (lf 13221666949) (lf 13221666949)) (node (lf 1387172460931514404) (lf 1004418178241675324) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 135804116066455) (lf 91269398069286) (lf 135804116066455) (lf 135804116066455)) (lf 2105473)) (node (node (lf 1140973577) (lf 105015977410568) (lf 1140973577) (lf 1140973577)) (node (lf 138551351550108) (lf 1098993765584724050) (lf 138551351550108) (lf 138551351550108)) (node (lf 1827031) (lf 846774590507466788) (lf 1827031) (lf 1827031)) (lf 3375425)) (node (node (lf 10478164998020239958028) (lf 105015307042866) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 48933166948361) (lf 97863514603528) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194347) (lf 990885383489945642) (lf 16175194347) (lf 16175194347)) (lf 3424633)) (node (node (lf 15503646887) (lf 860290894061338662) (lf 15503646887) (lf 15503646887)) (node (lf 5302214727) (lf 7231871351402665394188) (lf 5302214727) (lf 5302214727)) (node (lf 113643491687329514818043960) (lf 9003002003250161090620) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 102266795671606))) (node (node (node (lf 1006739467) (lf 113263388508236) (lf 1006739467) (lf 1006739467)) (node (lf 466999) (lf 945863680263340100) (lf 466999) (lf 466999)) (node (lf 136354006221000) (lf 891813891221798968) (lf 136354006221000) (lf 136354006221000)) (lf 3219847)) (node (node (lf 14161436819) (lf 12818645000) (lf 14161436819) (lf 14161436819)) (node (lf 141300197728441) (lf 76968229961736) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047258181) (lf 103361072824356) (lf 7047258181) (lf 7047258181)) (lf 3342663)) (node (node (lf 121508719730829) (lf 122609640570962) (lf 121508719730829) (lf 121508719730829)) (node (lf 12175328513094859710474) (lf 103361072824328) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 7852679219) (lf 891810589734125618) (lf 7852679219) (lf 7852679219)) (lf 100065222246416)) (node (node (lf 1053944579064422538) (lf 860285396771553322) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 7583948817) (lf 7453313345080875483148) (lf 7583948817) (lf 7583948817)) (node (lf 8389615675) (lf 9003002018643323879512) (lf 8389615675) (lf 8389615675)) (lf 131954281152576))) (node (node (node (lf 81000833945388945089052676) (lf 131955220676686) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103916399648939) (lf 945864779774967878) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029675210) (lf 945863683820109892) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3490073)) (node (node (lf 14429642899) (lf 801717705861644300) (lf 14429642899) (lf 14429642899)) (node (lf 125357748953220) (lf 108861583835144) (lf 125357748953220) (lf 125357748953220)) (node (lf 16040911015) (lf 118754235842596) (lf 16040911015) (lf 16040911015)) (lf 3424597)) (node (node (lf 1319055) (lf 105015306240036) (lf 1319055) (lf 1319055)) (node (lf 1053962173398212746) (lf 1098993765584617480) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 8389599349) (lf 7748515317645549535288) (lf 8389599349) (lf 8389599349)) (lf 7896134284241535614992)) (node (node (lf 1974447) (lf 860288695843356722) (lf 1974447) (lf 1974447)) (node (lf 63228026183699) (lf 7453376395475658784780) (lf 63228026183699) (lf 63228026183699)) (lf 114852675792889672658288700) (lf 119860592590926)))) (node (node (node (node (lf 1204359) (lf 109963645616186) (lf 1204359) (lf 1204359)) (node (lf 1089973376620322962) (lf 891817741928415288) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1531287650886631492) (lf 111060607123492) (lf 1531287650886631492) (lf 1531287650886631492)) (lf 2105567)) (node (node (lf 5301985295) (lf 122604941836296) (lf 5301985295) (lf 5301985295)) (node (lf 4362575901) (lf 111057654505546) (lf 4362575901) (lf 4362575901)) (node (lf 139103053652125) (lf 846767993437601828) (lf 139103053652125) (lf 139103053652125)) (lf 3326251)) (node (node (lf 14698111123) (lf 105012756545548) (lf 14698111123) (lf 14698111123)) (node (lf 57729259987013) (lf 846770192460890120) (lf 57729259987013) (lf 57729259987013)) (node (lf 1126030764498567338) (lf 9002812842170206535722) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3228009)) (node (node (lf 12953329821) (lf 120959097602084) (lf 12953329821) (lf 12953329821)) (node (lf 6241755149) (lf 828739301008506892) (lf 6241755149) (lf 6241755149)) (node (lf 16712130743) (lf 882808888037507132) (lf 16712130743) (lf 16712130743)) (lf 109961632350236))) (node (node (node (lf 2617319431) (lf 113263120072776) (lf 2617319431) (lf 2617319431)) (node (lf 101717107957927) (lf 105015977771068) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 93468421324842) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8658034753)) (node (node (lf 10805715085) (lf 108858027065352) (lf 10805715085) (lf 10805715085)) (node (lf 516151) (lf 118754235899992) (lf 516151) (lf 516151)) (node (lf 876647) (lf 1098976173398310948) (lf 876647) (lf 876647)) (lf 3522881)) (node (node (lf 103914386186381) (lf 103364025901116) (lf 103914386186381) (lf 103914386186381)) (node (lf 7047028745) (lf 909828284765110280) (lf 7047028745) (lf 7047028745)) (node (lf 16040943823) (lf 8117396152626348228658) (lf 16040943823) (lf 16040943823)) (lf 3187075)) (node (node (lf 1507494) (lf 1004410480183771174) (lf 1507494) (lf 1507494)) (node (lf 131405532717199) (lf 9002758782482003574796) (lf 131405532717199) (lf 131405532717199)) (node (lf 136905775554745) (lf 7969903274725300846660) (lf 136905775554745) (lf 136905775554745)) (lf 105565599039546))) (node (node (node (lf 5033517067) (lf 8855401037858544992332) (lf 5033517067) (lf 5033517067)) (node (lf 532537) (lf 990899676537126980) (lf 532537) (lf 532537)) (node (lf 16644776136) (lf 990893083024130104) (lf 16644776136) (lf 16644776136)) (lf 3318163)) (node (node (lf 10470203538) (lf 134148203995144) (lf 10470203538) (lf 10470203538)) (node (lf 17248559289) (lf 882782497342062600) (lf 17248559289) (lf 17248559289)) (node (lf 827429) (lf 972885277557686308) (lf 827429) (lf 827429)) (lf 3260747)) (node (node (lf 8117414157133615939724) (lf 120959098060892) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 129206509478091) (lf 945863679390810120) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577896691) (lf 972875383026942002) (lf 16577896691) (lf 16577896691)) (lf 119856431841296)) (node (node (lf 11142328850567594819598) (lf 882798991828877354) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583899665) (lf 9002839847275296391180) (lf 7583899665) (lf 7583899665)) (lf 16980599003) (lf 117661166649416))) (node (node (node (lf 9887797112474236461060) (lf 8855419057754612645974) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 138001394393259) (lf 990900776048754758) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956382669815962) (lf 1098986071150985284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490077)) (node (node (lf 963870385950048390) (lf 1004406080392364044) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12027736546106405347334) (lf 120956211920904) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1108016365720617126) (lf 134148204068900) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3490135)) (node (node (lf 1269903) (lf 105015977410596) (lf 1269903) (lf 1269903)) (node (lf 5167996941) (lf 81373255991308) (lf 5167996941) (lf 5167996941)) (node (lf 139104933028083) (lf 9002893914660080746552) (lf 139104933028083) (lf 139104933028083)) (lf 117657408552976)) (node (node (lf 1974417) (lf 882810542271004722) (lf 1974417) (lf 1974417)) (node (lf 133605092909203) (lf 909804097522712588) (lf 133605092909203) (lf 133605092909203)) (lf 141304224719037) (lf 1966192)))) (node (node (node (node (lf 872488965) (lf 109964048269376) (lf 872488965) (lf 872488965)) (node (lf 4094058533) (lf 972882535221231672) (lf 4094058533) (lf 4094058533)) (node (lf 103367511432038939215052822) (lf 9932963876) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2056415)) (node (node (lf 13892722831) (lf 12818087944) (lf 13892722831) (lf 13892722831)) (node (lf 106115557187741) (lf 972892974609006674) (lf 106115557187741) (lf 106115557187741)) (node (lf 1135028616763637916) (lf 945847186716147748) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3424565)) (node (node (lf 1286173) (lf 1098955282677751820) (lf 1286173) (lf 1286173)) (node (lf 4899528713) (lf 1098971775351734280) (lf 4899528713) (lf 4899528713)) (node (lf 1639371844128374860) (lf 828755796904312874) (lf 1639371844128374860) (lf 1639371844128374860)) (lf 3195245)) (node (node (lf 30239724199943) (lf 6980100132) (lf 30239724199943) (lf 30239724199943)) (node (lf 121509793800333) (lf 909804095509135372) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577781943) (lf 909830485801779260) (lf 16577781943) (lf 16577781943)) (lf 117658213859356))) (node (node (node (lf 13355835527) (lf 8855401035659521736776) (lf 13355835527) (lf 13355835527)) (node (lf 135802102669463) (lf 1098981670956818492) (lf 135802102669463) (lf 135802102669463)) (node (lf 729175) (lf 882803393432158258) (lf 729175) (lf 729175)) (lf 17249050817)) (node (node (lf 10134659219) (lf 122609103093768) (lf 10134659219) (lf 10134659219)) (node (lf 1564855) (lf 120959097700444) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 990893079265738788) (lf 1990885) (lf 1990885)) (lf 3227973)) (node (node (lf 103914654638229) (lf 122608701046852) (lf 103914654638229) (lf 103914654638229)) (node (lf 118760746303684) (lf 101162049536008) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040714415) (lf 7969840214434912895026) (lf 16040714415) (lf 16040714415)) (lf 3383707)) (node (node (lf 102816082649227) (lf 1004418176765280294) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998050958) (lf 6936777489418304241676) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 136905641107641) (lf 9002983993249698086980) (lf 136905641107641) (lf 136905641107641)) (lf 131953878499386))) (node (node (node (lf 13624254603) (lf 136353133035596) (lf 13624254603) (lf 13624254603)) (node (lf 12953526455) (lf 122608700686404) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608357357961242) (lf 891816090245054524) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293449)) (node (node (lf 1237015) (lf 122605479755788) (lf 1237015) (lf 1237015)) (node (lf 11953940561512800755716) (lf 76972793364488) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16443547845) (lf 990900775847247908) (lf 16443547845) (lf 16443547845)) (lf 3211601)) (node (node (lf 778273) (lf 14966489192) (lf 778273) (lf 778273)) (node (lf 129207314800843) (lf 1098986069003108360) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880275) (lf 7231970454783723536440) (lf 16577880275) (lf 16577880275)) (lf 105562780467216)) (node (node (lf 11745419407) (lf 972882534281707562) (lf 11745419407) (lf 11745419407)) (node (lf 1513271052682756112) (lf 846753702739410956) (lf 1513271052682756112) (lf 1513271052682756112)) (lf 16846250203) (lf 136352864600136))) (node (node (node (lf 86321394720901) (lf 131956025983066) (lf 86321394720901) (lf 86321394720901)) (node (lf 7010609527555859234970) (lf 122608834904134) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241869853) (lf 111060607369290) (lf 6241869853) (lf 6241869853)) (lf 3490079)) (node (node (lf 1261056277933637640) (lf 891817738975625228) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 113812943986823) (lf 97859890610184) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196226605860044872) (lf 7969795171841569341478) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3195229)) (node (node (lf 1564823) (lf 108864469516324) (lf 1564823) (lf 1564823)) (node (lf 6241755211) (lf 846758103201841164) (lf 6241755211) (lf 6241755211)) (node (lf 138555110105330) (lf 909828286778523704) (lf 138555110105330) (lf 138555110105330)) (lf 136349106503696)) (node (node (lf 3691405331) (lf 945860937054306354) (lf 3691405331) (lf 3691405331)) (node (lf 133055538421906) (lf 9002956940865608237068) (lf 133055538421906) (lf 133055538421906)) (lf 1153060609606975676) (lf 109962840309806))))) (node (node (node (node (node (lf 90119) (lf 7896125297933001785398) (lf 90119) (lf 90119)) (node (lf 133603213631667) (lf 1004423675128807474) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241804357) (lf 91269397528612) (lf 6241804357) (lf 6241804357)) (lf 1056863)) (node (node (lf 7526974222789667537028) (lf 12818571300) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1548349) (lf 1004418179181199434) (lf 1548349) (lf 1548349)) (node (lf 6241755165) (lf 1098993767732379730) (lf 6241755165) (lf 6241755165)) (lf 3326245)) (node (node (lf 6107144219) (lf 1004418175020449804) (lf 6107144219) (lf 6107144219)) (node (lf 1035945575865450695) (lf 111055640756232) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 876587) (lf 846767996390572070) (lf 876587) (lf 876587)) (lf 3162467)) (node (node (lf 270365) (lf 122609103093796) (lf 270365) (lf 270365)) (node (lf 5167947789) (lf 972858892768444428) (lf 5167947789) (lf 5167947789)) (node (lf 8121147495) (lf 9002983986652628320312) (lf 8121147495) (lf 8121147495)) (lf 1277980))) (node (node (node (lf 4630814725) (lf 119859653066816) (lf 4630814725) (lf 4630814725)) (node (lf 7852204069) (lf 882810542942093372) (lf 7852204069) (lf 7852204069)) (node (lf 119311441649815) (lf 945847191145693222) (lf 119311441649815) (lf 119311441649815)) (lf 1958111)) (node (node (lf 13892968591) (lf 105015306240008) (lf 13892968591) (lf 13892968591)) (node (lf 138551351550138) (lf 115455701016658) (lf 138551351550138) (lf 138551351550138)) (node (lf 778327) (lf 891806189405683748) (lf 778327) (lf 778327)) (lf 3359035)) (node (node (lf 10478164982626875817996) (lf 105014501736486) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 7047028805) (lf 945853783786012680) (lf 7047028805) (lf 7047028805)) (node (lf 7584211023) (lf 8117459198623085019178) (lf 7584211023) (lf 7584211023)) (lf 3482023)) (node (node (lf 11745419399) (lf 860280998456541222) (lf 11745419399) (lf 11745419399)) (node (lf 990904631520952460) (lf 1098955282677268492) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66528306077753) (lf 972880880585080892) (lf 66528306077753) (lf 66528306077753)) (lf 112161863598126))) (node (node (node (lf 4899086345) (lf 138551887888456) (lf 4899086345) (lf 4899086345)) (node (lf 9076653869361651826838) (lf 909834889686761540) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 991321) (lf 1098976175546335282) (lf 991321) (lf 991321)) (lf 3162371)) (node (node (lf 14161207443) (lf 120959097602056) (lf 14161207443) (lf 14161207443)) (node (lf 11806492703664705601568) (lf 134148204068959) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876069) (lf 945859281344233508) (lf 1876069) (lf 1876069)) (lf 3227975)) (node (node (lf 103914386137229) (lf 122609103700042) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663051) (lf 945859281344233480) (lf 1663051) (lf 1663051)) (node (lf 17181843694) (lf 7969876243231931924530) (lf 17181843694) (lf 17181843694)) (lf 8043483056850111528976)) (node (node (lf 128655344124075) (lf 122606687420454) (lf 128655344124075) (lf 128655344124075)) (node (lf 5302231057) (lf 6936804511016068513804) (lf 5302231057) (lf 5302231057)) (node (lf 1121531563521802424) (lf 972886378143219782) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 117660629778496))) (node (node (node (lf 13624500363) (lf 119860592590926) (lf 13624500363) (lf 13624500363)) (node (lf 1531963) (lf 909835982755938374) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 103364025974844) (lf 138003407855819) (lf 138003407855819)) (lf 3293453)) (node (node (lf 3691175955) (lf 1004393985764278284) (lf 3691175955) (lf 3691175955)) (node (lf 125358017413317) (lf 101165002326024) (lf 125358017413317) (lf 125358017413317)) (node (lf 7047274535) (lf 115455700910116) (lf 7047274535) (lf 7047274535)) (lf 3162451)) (node (node (lf 86441664369572614215221262) (lf 122606686879780) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 981897982156300426) (lf 111057654333448) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9224480056519836713138) (lf 9002857885863061717048) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 7896125277042280857616)) (node (node (lf 8781505959233624260750) (lf 122606955855914) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7718232147) (lf 8117450174931155845132) (lf 7718232147) (lf 7718232147)) (lf 8389566557) (lf 131955086458956)))) (node (node (node (node (lf 1138821) (lf 119858981978166) (lf 1138821) (lf 1138821)) (node (lf 133053390700723) (lf 1099000916571226162) (lf 133053390700723) (lf 133053390700723)) (node (lf 7852499033) (lf 103364025614372) (lf 7852499033) (lf 7852499033)) (lf 2105595)) (node (node (lf 918820095555379332) (lf 134153237332063) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 4094124061) (lf 990902975072010314) (lf 4094124061) (lf 4094124061)) (node (lf 139103053766861) (lf 120956212019292) (lf 139103053766861) (lf 139103053766861)) (lf 3162411)) (node (node (lf 12550643867) (lf 990896930777956364) (lf 12550643867) (lf 12550643867)) (node (lf 1035945575865442438) (lf 6979616776) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16846250187) (lf 9002893904764476096550) (lf 16846250187) (lf 16846250187)) (lf 3342691)) (node (node (lf 532513) (lf 118760074313764) (lf 532513) (lf 532513)) (node (lf 6241755205) (lf 747674506507878412) (lf 6241755205) (lf 6241755205)) (node (lf 16712130803) (lf 7748515319844572790844) (lf 16712130803) (lf 16712130803)) (lf 102265050841116))) (node (node (node (lf 107762072780933) (lf 112163608428616) (lf 107762072780933) (lf 107762072780933)) (node (lf 1499191) (lf 972882535489667132) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 1098969578476568614) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 8658067577)) (node (node (lf 18143082815497) (lf 107764957872136) (lf 18143082815497) (lf 18143082815497)) (node (lf 1564735) (lf 1099000918718709842) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 882803388063301668) (lf 1827023) (lf 1827023)) (lf 3408193)) (node (node (lf 86322065875085) (lf 122607493087282) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259970569) (lf 1098976173398310920) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194343) (lf 6936804531906789441586) (lf 16175194343) (lf 16175194343)) (lf 3449251)) (node (node (lf 15503515783) (lf 1004406082137194534) (lf 15503515783) (lf 15503515783)) (node (lf 100949364644899552838074382) (lf 7453232280287582666764) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 113643749955258445145505848) (lf 1098981670956892220) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 105565330604086))) (node (node (node (lf 1812045835) (lf 9298086866831360507980) (lf 1812045835) (lf 1812045835)) (node (lf 4362543159) (lf 1004418178778546244) (lf 4362543159) (lf 4362543159)) (node (lf 14564376776) (lf 909828289731313720) (lf 14564376776) (lf 14564376776)) (lf 3252619)) (node (node (lf 7748434236364146507923) (lf 6980100104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559201) (lf 801717702841434120) (lf 12953559201) (lf 12953559201)) (node (lf 7047258149) (lf 1098981670956531748) (lf 7047258149) (lf 7047258149)) (lf 3162443)) (node (node (lf 6936696433977169445004) (lf 118760074805336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175328519691929477130) (lf 1098981670956531720) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 7986896947) (lf 9002902918560800620594) (lf 7986896947) (lf 7986896947)) (lf 105562780467216)) (node (node (lf 1433647) (lf 1004400584847409194) (lf 1433647) (lf 1433647)) (node (lf 7583932489) (lf 7969822179145682452492) (lf 7583932489) (lf 7583932489)) (node (lf 8255135803) (lf 1098997064119681112) (lf 8255135803) (lf 8255135803)) (lf 136352327729216))) (node (node (node (lf 9887797105876965343236) (lf 136353267253326) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103916399648923) (lf 1004418178912763974) (lf 103916399648923) (lf 103916399648923)) (node (lf 8191345281055680184474) (lf 972885281584382020) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3375389)) (node (node (lf 12282159239) (lf 860288693293219852) (lf 12282159239) (lf 12282159239)) (node (lf 125358017388676) (lf 111060607123464) (lf 125358017388676) (lf 125358017388676)) (node (lf 16577781959) (lf 1098997064119549988) (lf 16577781959) (lf 16577781959)) (lf 3359063)) (node (node (lf 1564833) (lf 122607492284452) (lf 1564833) (lf 1564833)) (node (lf 1679437) (lf 118754235842568) (lf 1679437) (lf 1679437)) (node (lf 8389599349) (lf 7969876246530466807864) (lf 8389599349) (lf 8389599349)) (lf 8043708236831480463376)) (node (node (lf 12953444497) (lf 1004403883919212594) (lf 12953444497) (lf 12953444497)) (node (lf 12470512453668972421138) (lf 891789699013197836) (lf 12470512453668972421138) (lf 12470512453668972421138)) (lf 139105067245789) (lf 1687630)))) (node (node (node (node (lf 1204363) (lf 7896125300132025040954) (lf 1204363) (lf 1204363)) (node (lf 4094107699) (lf 1004411580903374904) (lf 4094107699) (lf 4094107699)) (node (lf 1761367) (lf 115458653700132) (lf 1761367) (lf 1761367)) (lf 2105535)) (node (node (lf 9731956875) (lf 12819005448) (lf 9731956875) (lf 9731956875)) (node (lf 8389140541) (lf 122609103339594) (lf 8389140541) (lf 8389140541)) (node (lf 138553297944780) (lf 882796790993436708) (lf 138553297944780) (lf 138553297944780)) (lf 3359023)) (node (node (lf 12550627467) (lf 76972794044428) (lf 12550627467) (lf 12550627467)) (node (lf 40136939708425) (lf 882798990016725000) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389533773) (lf 6936804527508742930474) (lf 8389533773) (lf 8389533773)) (lf 3309929)) (node (node (lf 105563922071696) (lf 120952655151140) (lf 105563922071696) (lf 105563922071696)) (node (lf 121509793849541) (lf 846753699786424332) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577880279) (lf 9002893916859104002108) (lf 16577880279) (lf 16577880279)) (lf 9150485866255372320796))) (node (node (node (lf 4764803079) (lf 8855365006862502707272) (lf 4764803079) (lf 4764803079)) (node (lf 101717107957911) (lf 103361073111100) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 1098971777499824170) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8657969217)) (node (node (lf 87970662170764) (lf 122608834625544) (lf 87970662170764) (lf 87970662170764)) (node (lf 516143) (lf 122610042863704) (lf 516143) (lf 516143)) (node (lf 1594336947366314084) (lf 846777889042399268) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3547567)) (node (node (lf 121506572230797) (lf 122608164175932) (lf 121506572230797) (lf 121506572230797)) (node (lf 57730333745161) (lf 945857082320945160) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943791) (lf 828760194950823986) (lf 16040943791) (lf 16040943791)) (lf 3219847)) (node (node (lf 1400875) (lf 1004411579695415334) (lf 1400875) (lf 1400875)) (node (lf 131405532684431) (lf 7305676342096147333132) (lf 131405532684431) (lf 131405532684431)) (node (lf 136905775325369) (lf 8117477227315245695044) (lf 136905775325369) (lf 136905775325369)) (lf 109963645616186))) (node (node (node (lf 9597722763) (lf 119860458373196) (lf 9597722763) (lf 9597722763)) (node (lf 8120705081) (lf 1004423676336767044) (lf 8120705081) (lf 8120705081)) (node (lf 1794139) (lf 101165002719288) (lf 1794139) (lf 1794139)) (lf 3178761)) (node (node (lf 10000416900) (lf 134155384815624) (lf 10000416900) (lf 10000416900)) (node (lf 9445602264933595545760) (lf 945832893064773640) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852564549) (lf 107759119400996) (lf 7852564549) (lf 7852564549)) (lf 3293515)) (node (node (lf 8117414155484147122316) (lf 120956211945564) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 113813212455051) (lf 972885277557686280) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846332147) (lf 9002983983354093436978) (lf 16846332147) (lf 16846332147)) (lf 1179664)) (node (node (lf 11745452199) (lf 1004410480452206634) (lf 11745452199) (lf 11745452199)) (node (lf 1513271052682756168) (lf 7231970430594467725324) (lf 1513271052682756168) (lf 1513271052682756168)) (lf 16980598971) (lf 119860189937736))) (node (node (node (lf 86321394720907) (lf 131955757547606) (lf 86321394720907) (lf 86321394720907)) (node (lf 138001394393243) (lf 1004423676470984774) (lf 138001394393243) (lf 138001394393243)) (node (lf 1810525) (lf 972886381096009798) (lf 1810525) (lf 1810525)) (lf 3522845)) (node (node (lf 3825393673) (lf 882810539720867852) (lf 3825393673) (lf 3825393673)) (node (lf 12027736550504451858438) (lf 9932963848) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 108807751488355205487820872) (lf 765703203097755686) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3359067)) (node (node (lf 1564827) (lf 122608163455012) (lf 1564827) (lf 1564827)) (node (lf 51132458688581) (lf 747678911399510028) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104933028069) (lf 7969885253729721565240) (lf 139104933028069) (lf 139104933028069)) (lf 119856431841296)) (node (node (lf 131954281660560) (lf 891817741525762098) (lf 131954281660560) (lf 131954281660560)) (node (lf 133055538446547) (lf 9002920912068589207564) (lf 133055538446547) (lf 133055538446547)) (lf 141304224522429) (lf 2031736)))) (node (node (node (node (lf 2483101701) (lf 112163071557696) (lf 2483101701) (lf 2483101701)) (node (lf 7852236851) (lf 1004421476508172344) (lf 7852236851) (lf 7852236851)) (node (lf 119311441748167) (lf 134150351650852) (lf 119311441748167) (lf 119311441748167)) (lf 2056383)) (node (node (lf 11745222795) (lf 6375637000) (lf 11745222795) (lf 11745222795)) (node (lf 139101174472891) (lf 1004421478253002834) (lf 139101174472891) (lf 139101174472891)) (node (lf 1135028616763637916) (lf 972868784883023908) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3506485)) (node (node (lf 33537051025421) (lf 1099000914021089292) (lf 33537051025421) (lf 33537051025421)) (node (lf 57730333745223) (lf 828760191729549320) (lf 57730333745223) (lf 57730333745223)) (node (lf 1639378441600843852) (lf 7231970447087142141994) (lf 1639378441600843852) (lf 1639378441600843852)) (lf 3244397)) (node (node (lf 1324087980348203014) (lf 14966128676) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 120960038027460) (lf 945832893064970252) (lf 120960038027460) (lf 120960038027460)) (node (lf 16577650871) (lf 7969939299124273365052) (lf 16577650871) (lf 16577650871)) (lf 119857237147676))) (node (node (node (lf 11208417415) (lf 119860189937736) (lf 11208417415) (lf 11208417415)) (node (lf 100617327796375) (lf 1099000917242314812) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973401673) (lf 891810592686915634) (lf 5973401673) (lf 5973401673)) (lf 17249018097)) (node (node (lf 10403094675) (lf 115461539381256) (lf 10403094675) (lf 10403094675)) (node (lf 1564847) (lf 120953259155548) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 101162049536036) (lf 1925351) (lf 1925351)) (lf 3293509)) (node (node (lf 121506840682645) (lf 108861584040006) (lf 121506840682645) (lf 121506840682645)) (node (lf 13490503876) (lf 1098979471933243400) (lf 13490503876) (lf 13490503876)) (node (lf 8855513644349823500462) (lf 8117414167024857743410) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506559)) (node (node (lf 129205167055019) (lf 1004421475300212774) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998018190) (lf 7231925394598193938444) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 141303956054201) (lf 990899677141106756) (lf 141303956054201) (lf 141303956054201)) (lf 136351925076026))) (node (node (node (lf 11476787339) (lf 138552156323916) (lf 11476787339) (lf 11476787339)) (node (lf 136902151184567) (lf 1098986074036666436) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510733439179) (lf 909830488754569276) (lf 121510733439179) (lf 121510733439179)) (lf 3326217)) (node (node (lf 188435) (lf 105012755988492) (lf 188435) (lf 188435)) (node (lf 125907840344261) (lf 9932406792) (lf 125907840344261) (lf 125907840344261)) (node (lf 16376438980) (lf 108858631045156) (lf 16376438980) (lf 16376438980)) (lf 3244369)) (node (node (lf 221207) (lf 134153237594228) (lf 221207) (lf 221207)) (node (lf 120410416439435) (lf 945864778902454280) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880243) (lf 7453331383668640809016) (lf 16577880243) (lf 16577880243)) (lf 7527172381168909221904)) (node (node (lf 16040452263) (lf 972870984376451114) (lf 16040452263) (lf 16040452263)) (node (lf 1513271052682723344) (lf 9002857861673805905932) (lf 1513271052682723344) (lf 1513271052682723344)) (lf 16846250171) (lf 138551887888456))) (node (node (node (lf 112709673787525) (lf 136354072559706) (lf 112709673787525) (lf 112709673787525)) (node (lf 9224227824150620029098) (lf 1098987173548294214) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605901) (lf 1098989369685868618) (lf 68725718605901) (lf 68725718605901)) (lf 3178789)) (node (node (lf 10330573028833030750216) (lf 1004411577950584844) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 127008023060679) (lf 101158828146696) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860028488) (lf 9002812839971183280166) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3277149)) (node (node (lf 1826967) (lf 108858027065380) (lf 1826967) (lf 1826967)) (node (lf 51132458688525) (lf 882786900220870668) (lf 51132458688525) (lf 51132458688525)) (node (lf 136355885498596) (lf 7969939296925250109496) (lf 136355885498596) (lf 136355885498596)) (lf 138548129792016)) (node (node (lf 7717969971) (lf 1004418177570586674) (lf 7717969971) (lf 7717969971)) (node (lf 1089990970954113170) (lf 8117540246923703418892) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 1153060609606779068) (lf 136351119769646))))) (node (node (node (node (node (lf 155659) (lf 112162400469046) (lf 155659) (lf 155659)) (node (lf 133602945163411) (lf 105015306682418) (lf 133602945163411) (lf 133602945163411)) (node (lf 7852499027) (lf 93468420816932) (lf 7852499027) (lf 7852499027)) (lf 1007711)) (node (node (lf 918813498284261508) (lf 107764958093380) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4362575931) (lf 972888583004946506) (lf 4362575931) (lf 4362575931)) (node (lf 8389369885) (lf 990910675210174552) (lf 8389369885) (lf 8389369885)) (lf 3162407)) (node (node (lf 6107389979) (lf 972882532268441612) (lf 6107389979) (lf 6107389979)) (node (lf 963883583378350214) (lf 115454224138248) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7181262891) (lf 9002857875967457067046) (lf 7181262891) (lf 7181262891)) (lf 3195235)) (node (node (lf 2214830097) (lf 115461539381284) (lf 2214830097) (lf 2214830097)) (node (lf 761933) (lf 990873291277959180) (lf 761933) (lf 761933)) (node (lf 8121147479) (lf 9003002001051137835064) (lf 8121147479) (lf 8121147479)) (lf 131951865233436))) (node (node (node (lf 10000375941) (lf 131954281152576) (lf 10000375941) (lf 10000375941)) (node (lf 7852236837) (lf 1004411581171810364) (lf 7852236837) (lf 7852236837)) (node (lf 135804116164807) (lf 972868788909965350) (lf 135804116164807) (lf 135804116164807)) (lf 1958079)) (node (node (lf 7600842263877932630150) (lf 122607492284424) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1135012671898730652) (lf 122609640210514) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 778319) (lf 93465468026916) (lf 778319) (lf 778319)) (lf 3506491)) (node (node (lf 10478164998020239958042) (lf 122606687780902) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 4899512329) (lf 972875381952888840) (lf 4899512329) (lf 4899512329)) (node (lf 7584210991) (lf 909820590197129258) (lf 7584210991) (lf 7584210991)) (lf 3252619)) (node (node (lf 15503581351) (lf 860285396503117862) (lf 15503581351) (lf 15503581351)) (node (lf 120960037978252) (lf 6567788564747913576460) (lf 120960037978252) (lf 120960037978252)) (node (lf 66527500640313) (lf 9002983988851651575868) (lf 66527500640313) (lf 66527500640313)) (lf 119858445107246))) (node (node (node (lf 9740205138888510980100) (lf 9150666034429723279432) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076653868811560468630) (lf 909834883244310596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901705) (lf 846777894948012088) (lf 8120901705) (lf 8120901705)) (lf 3187075)) (node (node (lf 12013756563) (lf 120952655151112) (lf 12013756563) (lf 12013756563)) (node (lf 11806492703664705568800) (lf 134155384815720) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 860261) (lf 972880879511109668) (lf 860261) (lf 860261)) (lf 3260743)) (node (node (lf 121506572181645) (lf 115461539922002) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175328519692063703115) (lf 972880879511109640) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1990771) (lf 882803390479368242) (lf 1990771) (lf 1990771)) (lf 85771570872336)) (node (node (lf 128654538793098) (lf 1098983323579875366) (lf 128654538793098) (lf 128654538793098)) (node (lf 7583948873) (lf 7231952416195958210572) (lf 7583948873) (lf 7583948873)) (node (lf 1153058410315055288) (lf 8117540281008563880010) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 119859653066816))) (node (node (node (lf 7453250302387237781643) (lf 8855419053356566134862) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33539064487979) (lf 1004413780866187334) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855771) (lf 1098981673104474172) (lf 138003407855771) (lf 138003407855771)) (lf 3326221)) (node (node (lf 5838921751) (lf 860280996711710732) (lf 5838921751) (lf 5838921751)) (node (lf 112163609419908) (lf 103364025614344) (lf 112163609419908) (lf 112163609419908)) (node (lf 6912794663) (lf 1098993765584617508) (lf 6912794663) (lf 6912794663)) (lf 3227987)) (node (node (lf 1319067) (lf 105014769303588) (lf 1319067) (lf 1319067)) (node (lf 1053955576194228362) (lf 972892974139195400) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 2007157) (lf 7305793459875714990136) (lf 2007157) (lf 2007157)) (lf 8043699229632225706000)) (node (node (lf 1581231) (lf 1098983323848310826) (lf 1581231) (lf 1581231)) (node (lf 6107586579) (lf 882782499758440460) (lf 6107586579) (lf 6107586579)) (lf 8389566525) (lf 136353133035596)))) (node (node (node (node (lf 1204357) (lf 131953610063926) (lf 1204357) (lf 1204357)) (node (lf 133053122240658) (lf 1004406083345154104) (lf 133053122240658) (lf 133053122240658)) (node (lf 7852466245) (lf 107762072191012) (lf 7852466245) (lf 7852466245)) (lf 2105591)) (node (node (lf 3154255887) (lf 105012755791880) (lf 3154255887) (lf 3154255887)) (node (lf 8389107771) (lf 1004423676739420234) (lf 8389107771) (lf 8389107771)) (node (lf 121510733389981) (lf 1098999265290518620) (lf 121510733389981) (lf 121510733389981)) (lf 3244331)) (node (node (lf 14698127515) (lf 990868890211549196) (lf 14698127515) (lf 14698127515)) (node (lf 1646665) (lf 134148203511816) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 9003001991155533185062) (lf 16846250155) (lf 16846250155)) (lf 3178857)) (node (node (lf 4362346513) (lf 118753631862820) (lf 4362346513) (lf 4362346513)) (node (lf 51132458639373) (lf 765688905285795852) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712130791) (lf 7969876248729490063420) (lf 16712130791) (lf 16712130791)) (lf 7379562406379015110684))) (node (node (node (lf 1105927) (lf 8855355999663247949896) (lf 1105927) (lf 1105927)) (node (lf 31339772796967) (lf 990895278490615868) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191327264458147414166) (lf 828755799857102890) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 8658067521)) (node (node (lf 1140957193) (lf 107758515421192) (lf 1140957193) (lf 1140957193)) (node (lf 532543) (lf 990910671653404760) (lf 532543) (lf 532543)) (node (lf 843877) (lf 972875381952888868) (lf 843877) (lf 843877)) (lf 3440961)) (node (node (lf 103914386186389) (lf 122607895740472) (lf 103914386186389) (lf 103914386186389)) (node (lf 7047159881) (lf 846777889042399240) (lf 7047159881) (lf 7047159881)) (node (lf 16175194319) (lf 7231952437086679138354) (lf 16175194319) (lf 16175194319)) (lf 3506553)) (node (node (lf 1035927981531652230) (lf 882810541465698342) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 131405532717255) (lf 7969741114352389636108) (lf 131405532717255) (lf 131405532717255)) (node (lf 113643749955257345633878072) (lf 7969885260326791331908) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1490998))) (node (node (node (lf 2885787659) (lf 8043744298613848326220) (lf 2885787659) (lf 2885787659)) (node (lf 66524816023607) (lf 972885278027612228) (lf 66524816023607) (lf 66524816023607)) (node (lf 16644776150) (lf 945857086750343224) (lf 16644776150) (lf 16644776150)) (lf 3285391)) (node (node (lf 85771907383428) (lf 14966128648) (lf 85771907383428) (lf 85771907383428)) (node (lf 17248559293) (lf 828739301008310280) (lf 17248559293) (lf 17248559293)) (node (lf 958565) (lf 891820483057057828) (lf 958565) (lf 958565)) (lf 3195211)) (node (node (lf 8117288054694580748428) (lf 118757188690008) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175328519692063694858) (lf 891820483057057800) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8255332403) (lf 9002920932959310135346) (lf 8255332403) (lf 8255332403)) (lf 109960827043856)) (node (node (lf 11142112669538808283150) (lf 1004406082405629994) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 5167980561) (lf 8117396131735627300876) (lf 5167980561) (lf 5167980561)) (lf 16980599027) (lf 138551351017536))) (node (node (node (lf 9887797112474236461066) (lf 138552290541646) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 138001394393267) (lf 972886377539240006) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675162) (lf 990899680093896772) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391773)) (node (node (lf 14429642887) (lf 860290892316508172) (lf 14429642887) (lf 14429642887)) (node (lf 1630279) (lf 115458653700104) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 120953259130916) (lf 16577781927) (lf 16577781927)) (lf 3408215)) (node (node (lf 1826977) (lf 105015708942372) (lf 1826977) (lf 1826977)) (node (lf 5167996997) (lf 1098997064119549960) (lf 5167996997) (lf 5167996997)) (node (lf 991349) (lf 8117450199120411656248) (lf 991349) (lf 991349)) (lf 113259361976336)) (node (node (lf 1581201) (lf 860290894866645042) (lf 1581201) (lf 1581201)) (node (lf 133605361377491) (lf 9002902897670079692812) (lf 133605361377491) (lf 133605361377491)) (lf 139105067245757) (lf 1753174)))) (node (node (node (node (lf 80273610948740) (lf 112162668904506) (lf 80273610948740) (lf 80273610948740)) (node (lf 3825623077) (lf 1004413779926663224) (lf 3825623077) (lf 3825623077)) (node (lf 48934106587207) (lf 118757188632612) (lf 48934106587207) (lf 48934106587207)) (lf 2056439)) (node (node (lf 9731956871) (lf 9932890120) (lf 9731956871) (lf 9731956871)) (node (lf 68723839311901) (lf 1098989367538212938) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510666272924) (lf 891803990382395428) (lf 121510666272924) (lf 121510666272924)) (lf 3457327)) (node (node (lf 14698111115) (lf 122604942589964) (lf 14698111115) (lf 14698111115)) (node (lf 5973286983) (lf 990885382684229640) (lf 5973286983) (lf 5973286983)) (node (lf 13429788193594113032268) (lf 7453313361573549899818) (lf 13429788193594113032268) (lf 13429788193594113032268)) (lf 3342697)) (node (node (lf 160535408844804) (lf 122610311200804) (lf 160535408844804) (lf 160535408844804)) (node (lf 112713566560397) (lf 882782497342259212) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880247) (lf 891816087292264508) (lf 16577880247) (lf 16577880247)) (lf 112160655638556))) (node (node (node (lf 4765048839) (lf 8043744296414825070664) (lf 4765048839) (lf 4765048839)) (node (lf 135802102669491) (lf 122608163815484) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 828760197903614002) (lf 1777753) (lf 1777753)) (lf 17249050873)) (node (node (lf 1204243) (lf 111063492804616) (lf 1204243) (lf 1204243)) (node (lf 1581247) (lf 1098997064119607384) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 882806686598234148) (lf 1892581) (lf 1892581)) (lf 3178821)) (node (node (lf 121508719730843) (lf 107764958527556) (lf 121508719730843) (lf 121508719730843)) (node (lf 119310502125765) (lf 972878680487821320) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911055) (lf 9002839868166017318962) (lf 16040911055) (lf 16040911055)) (lf 3416479)) (node (node (lf 1342130966160039946) (lf 909832139229970470) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 1071978770998051014) (lf 765688909446594572) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 141303956283609) (lf 8117540277710028996676) (lf 141303956283609) (lf 141303956283609)) (lf 112162668904506))) (node (node (node (lf 10403029131) (lf 8855419052257054507084) (lf 10403029131) (lf 10403029131)) (node (lf 991289) (lf 107764958167108) (lf 991289) (lf 991289)) (node (lf 51133398278219) (lf 1098979474081218616) (lf 51133398278219) (lf 51133398278219)) (lf 3211529)) (node (node (lf 85771907383428) (lf 105013293711372) (lf 85771907383428) (lf 85771907383428)) (node (lf 1613893) (lf 972854491231649800) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1098986069003108388) (lf 7852564517) (lf 7852564517)) (lf 3490127)) (node (node (lf 8117414157133615890572) (lf 122610311659612) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 129207314784459) (lf 990899676335603720) (lf 129207314784459) (lf 129207314784459)) (node (lf 16443662547) (lf 9003001997752602951730) (lf 16443662547) (lf 16443662547)) (lf 136349106503696)) (node (node (lf 11745452175) (lf 909832139498405930) (lf 11745452175) (lf 11745452175)) (node (lf 1513252360850833424) (lf 7305757406889440149516) (lf 1513252360850833424) (lf 1513252360850833424)) (lf 16846315739) (lf 1638472))) (node (node (node (lf 112709673787531) (lf 136353804124246) (lf 112709673787531) (lf 112709673787531)) (node (lf 102816351084699) (lf 108864469794886) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869901) (lf 108861584113734) (lf 6241869901) (lf 6241869901)) (lf 3440927)) (node (node (lf 5973155849) (lf 882782499154460684) (lf 5973155849) (lf 5973155849)) (node (lf 118211393167559) (lf 134150351650824) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282160193960349040712) (lf 6936777503711955402790) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3391835)) (node (node (lf 1826971) (lf 107764957872164) (lf 1826971) (lf 1826971)) (node (lf 5167996997) (lf 801722106928054284) (lf 5167996997) (lf 5167996997)) (node (lf 1135043461982863588) (lf 891813888269008952) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 8855419019271705673744)) (node (node (lf 1466419) (lf 1004411580500721714) (lf 1466419) (lf 1466419)) (node (lf 119861130453138) (lf 7969939272735994298380) (lf 119861130453138) (lf 119861130453138)) (lf 139104664395965) (lf 2064508)))) (node (node (node (node (lf 4630585349) (lf 9150503900445091135552) (lf 4630585349) (lf 4630585349)) (node (lf 7852154917) (lf 1004423675531460664) (lf 7852154917) (lf 7852154917)) (node (lf 135804250415315) (lf 801732003069575206) (lf 135804250415315) (lf 135804250415315)) (lf 2023663)) (node (node (lf 13892706443) (lf 14965571592) (lf 13892706443) (lf 13892706443)) (node (lf 139100906021021) (lf 990907379560972370) (lf 139100906021021) (lf 139100906021021)) (node (lf 138553297830044) (lf 990883183660941348) (lf 138553297830044) (lf 138553297830044)) (lf 3359031)) (node (node (lf 51129505521677) (lf 12819005476) (lf 51129505521677) (lf 51129505521677)) (node (lf 48933166964745) (lf 846774590507466760) (lf 48933166964745) (lf 48933166964745)) (node (lf 1639378441198141516) (lf 7969840210036866383914) (lf 1639378441198141516) (lf 1639378441198141516)) (lf 3309933)) (node (node (lf 1324114368627269638) (lf 134153237332004) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 990904631520952460) (lf 972854491231846412) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9150697582724241866934) (lf 945859282820808764) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 131951865233436))) (node (node (node (lf 13355901063) (lf 8855419050058031251528) (lf 13355901063) (lf 13355901063)) (node (lf 135801968418983) (lf 891820491177246788) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901719) (lf 972875385979732018) (lf 8120901719) (lf 8120901719)) (lf 17249018049)) (node (node (lf 12013707411) (lf 115455096930312) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 122610311299164) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 1098979471933243428) (lf 1990887) (lf 1990887)) (lf 3342661)) (node (node (lf 103914654638221) (lf 122608835264582) (lf 103914654638221) (lf 103914654638221)) (node (lf 118760746303684) (lf 882808885621522440) (lf 118760746303684) (lf 118760746303684)) (node (lf 1974385) (lf 846774593460338738) (lf 1974385) (lf 1974385)) (lf 7084252365015470014480)) (node (node (lf 129204361715851) (lf 990896932522786854) (lf 129204361715851) (lf 129204361715851)) (node (lf 8781650092016033906830) (lf 7969795157547918180364) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153058410315284696) (lf 1098986069003403332) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 138550948364346))) (node (node (node (lf 13624270987) (lf 8043744299713359953998) (lf 13624270987) (lf 13624270987)) (node (lf 16711622839) (lf 1098986069003329604) (lf 16711622839) (lf 16711622839)) (node (lf 138003542139091) (lf 945859285773598780) (lf 138003542139091) (lf 138003542139091)) (lf 3178765)) (node (node (lf 188423) (lf 76972189581324) (lf 188423) (lf 188423)) (node (lf 112713432342661) (lf 91269397528584) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 990902974870536228) (lf 1892455) (lf 1892455)) (lf 3260753)) (node (node (lf 778267) (lf 134150351650911) (lf 778267) (lf 778267)) (node (lf 129206509461643) (lf 972886377069330440) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846315731) (lf 7969840217733447778360) (lf 16846315731) (lf 16846315731)) (lf 8043681215233716191248)) (node (node (lf 16040452239) (lf 1004423674591936554) (lf 16040452239) (lf 16040452239)) (node (lf 1513271052548505616) (lf 7453367388276404027404) (lf 1513271052548505616) (lf 1513271052548505616)) (lf 16846119099) (lf 117661435084876))) (node (node (node (lf 112710479126669) (lf 138553095848026) (lf 112710479126669) (lf 112710479126669)) (node (lf 9224227824150620029082) (lf 1098987168514957382) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398229021) (lf 972892978165776466) (lf 51133398229021) (lf 51133398229021)) (lf 3195173)) (node (node (lf 1261056277933719560) (lf 909832137485139980) (lf 1261056277933719560) (lf 1261056277933719560)) (node (lf 118210990497927) (lf 103358119837704) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925227) (lf 7231970444888118886438) (lf 1925227) (lf 1925227)) (lf 3342685)) (node (node (lf 1564815) (lf 122608834625572) (lf 1564815) (lf 1564815)) (node (lf 5167996941) (lf 891794099475628044) (lf 5167996941) (lf 5167996941)) (node (lf 138554908754148) (lf 9002956965054864048184) (lf 138554908754148) (lf 138554908754148)) (lf 105563585773596)) (node (node (lf 3959840787) (lf 972882534818578482) (lf 3959840787) (lf 3959840787)) (node (lf 6241853523) (lf 9002983962463372509196) (lf 6241853523) (lf 6241853523)) (lf 1139548161054572732) (lf 7527109351664846848054))))))
set_option maxRecDepth 524288 in
private def p27776 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ba16ac2b705a911ce254847288df12a4237446d895211b2238c4a908e138662558e189c530aec7144ec1805637d275fc14901a519a639686689d7b12fc2bc46a38d461bce38186f28d431cb43504ebb8072060a2e6c5cd18593ae60eb8eb780ba071a612c04109e20c32050c0a1013a005a33ac6750806103c635467598fe102463645cd984a1024611445b8d6a19d2083c1070b9a0f8c22d4eb58baa09f274cce99181d3ace296852b09851cae396872a9d63183c30b85f89d5b158c7564eaf8956166417e84329d5b032c1fc4eab8a22130a754c0270a41386e0148e1a84ff0ae413f46938d521a4a753c39505d93a9606083fa9d4712ac2274ea1895212ac1fa4e9f89de13ac3144e9d81820fe274dc5d504fd3a6660a8405183135d631c8d749d2f18ec16a4e958e2a196e380865a97eb2fbc1d58bf49d27023c0e9428185720a02748c2b90baa0a02747c10d02a53a36288806503913a2e26584f88a6b14e429a84c29d13013c0dc4daf9d1236e41908dae9d130cb418a8dc49d0f111c41c443d887e10f44214bf197e23a1c1bb8be49d0f0dec5f8cbf1071a2f7a6dac38506e636d2742c505009e39cc0dc8e070cbd3a0e30b860d0b8d3a0615c85550ab209f273fc05303711af638086bc9cfb17dc2bd4e7b8c7617f273cc527056a023c0e84e778c5e0b0a73ac38309a20b6a739c04f1c8939c626785e70a3d39be703867c9cdb390c31b86289cd712b4255830c9cd303dc6244e678fc614543fb4e65813602d2731c4cf19ad0ff606583fc84630acc1184e618c8e1ae272fc01f05b5397601d80a50619081e00b8de9040e090a72cc05b06c939462558deb002e04240c14e478d561a5639d869482db05b40bf80b48cdf1cdc3374e438ba2173c261408d8a1214f2044c089001a023271ec05b06cd38862e984910bf90eee25680a50775387e02d83689b03009c34380169aeb14ac314471d89520ae42ef86288d9b158c065820e82af154c261858f0af905560aa816702ad195e273803705e919360cb864b808e19fc323c7350cad127605f865286eb360c0d98b37197239442628375032e1a04326871d0cc6192c6bc8e211b0a127468c80530c8e178c2f285e71b02357c3668bcd06fe390a366c39b0296127a323c5030a86146224ecb37197239442628375032e1a04326871d0cc619f432386cd0c9635e42818e211b0a12e470681d5179a071c028837f1c8e35d4038834d0a3e360416e811b08aa178c24e4375997238846c28d6d06ea089c10f8c511abe34c405f8e1f179a194e0138145019d0dd659b8d6d065a39443258d79098a1a0c32986bd05b60de41ba8bcd1b02314401381471c7a03422e4c5d50c5117162e4860f0b89394600e8cb89c9b18e42fc464b9c9a2cdc7108d85098a12e47288d6d197239641b38e4f179a00a40cb8543166e0ccc25c8e4d06ce0ea433f864b0db639741c38d8118a2051c0454e5d87b2396e05480869c9f0ea40cb867f0c961b6c199838b1c9d39661b683951b0217942a18e57832e12c472ace330d01394e70785169ca3388416b84dc9c9f02bc2a183d89c9b2cdc02d8bcd003601242628cb91c97065c724c6810c9a198c7224e478bca0e4c28f4e4580360e2c721c0af00d9390625a87190e661c126bac50306e235d271fc5030a3538f67108d85018210246be4e3b8a0a146a71cc083025a04e40c14e3785b6147c71ac6bb1c671c9c38e4e318a8613da710ce211972136c6b680251c5f13140cb4e2d8d7a194c715c683032d388634186530d7a32e426d8d6d004a1314710838305b5388626d8e211ad938a62ce80f10485389e36686470cfa065a712c6bb0c9a1c74711c5430a3538861928d829aeb360c26284b70092150c6ba851b1bf20d2a6bac01107520eac1848d749c3f008c26c81969c3b12ec70dc39b05d938662ce80f10861385e36687330cbd385601482e89bff16b4397c66b0e061cba06cc5d308dd034e06c800f01a5148602c80828a3b0dc46ff44b18a4212c428e4e138d0e033a708c50306f6147a707c4b309ed383602c8e0983aa071a343c0bd0176060a300ce090d0d0eee29d83ba8bff17fc30686009bff000c6ff4df7895a0eea364c7010d911a366fb868c9c171ccc36646c18c8e1b02704c7330e1d381e399868c9c0b1b0c3674e0380061ba628281b68c9f193c37440018002380627182f28e23192c38846c38c961b0a6ffc503069537f636a86909bf7147c6fcc6cd1bef1ccc38c46898e6a1a226fac4db05d937ce05f80d68dab194c36a4df18e661a1a347c7270d1d37be27284f89bdb030406b4deb81d603bc00b4de981da03a400b4de78ba6043c23742c5855e0b122c0c0bf041d15ee2c084bb0af5200612b8253049620026f2c0bf1bc715641074ddf82d605cc0a94bd987220e345ec4d418466098a655ccab1b1e0cbc6c94cab864e0c945a54ca9897e08140d74bdd995232ac6ef4bbb97762e5410f8bdc995732ac66682171a8132a66548223042a08846594de18c2a1834086827e995708641128caa9bbf377c654cde1043a089c6544de1997e086c69b4ddf996a34b410f8d649bbb0f1c4254ddb879e0f043b74dd9879a0f0c4194dd7807200f40c14dcf8052373a6eac02701ad374e200840b190137466e8801b003a2dca6e8cadd00422b225fec391071a2ff26e7c39705d9) (ReplayFast.packedGroup 6 0x22a44a085c11d8222524a0c2bb056e200240ac5070695201600e891e8ecf10fc42d476591c63ddc313817f05760af41de876505da002c00681af097a0d9a3b2c8e31eee05fc31383bd0eca10547bd861d02ea0aec15e82ed0016003c0158029035e05b425f83f911ae11cc4a0881514d202bc1f187668ecb20147bd88e31eee189c0bf82bb057a0adc17682e5001600340158029035e0ef40b684bd06ce235c4a08765089206c4400817f0c4e0ef45098815815e0eac3b14765815e1d92402c8e305720aec15e880505da002c00781af097e084a402c2bb1ef6188c4718f7702f610cc40282b9102a0bb401581f912553dee7bd88e29eff1b0c3244f7d89ae2b0a4fdc41507f227ea7bdcf770c4e05fc15d82bd077a0bb4005800d005600a40d784bd06ce235c1b989409ef3376c41983c50ec13dde15d82bd1eeb13c402081ae9ee712f400881ae9ee319f434186811c161994719834b00da0f2c28d4f6f8b42114a178c4e305e13db622e8e1e9ed702bc0234f6980a239127b3c14b05720adc7a9c5f7054d271e26d8e1a9387155c2bb49bf85720aec0658563042526de01482ec8a3338cc28c49af935e01b24d5c2b9057a3d7a4d3c1450545258e2ac820c91c7238c4b149a5809e01c2492c5051d11238e7a989a70436087c49289ab138e270c26680d3028a238c0108197134a26be3318680934b0ae415e811b029205144df88e3135e01c4024804f00a226944db8511039526be1b6838f1d8226ba7b2c2bb056e3d8e2dd82629ec3051c6ea4f5f80b2070a7aec32109c600d417a4f5b8a8a3d6615e82b703e93d5e20e8e9c9eab030406a4f5385720aec79089249e8710fc7a14f51852a1ad234fc69f0d553d3e420883307961d827a6c3f3086915762b0855c9e9705c42394f4980fe06440a94f478232177c23745cb812a025c00b42698206172c1344f458b36091a7a1c0e30b0e1062743c5e51b51360602c8d809ccf399c3f9443d887a3a1c43b4f4181e210d279fc5870b5136d6084814c819336d45f840c5819203140c14bfd97fa36da79ec2b9021a060a77fc0a30a5e3bfa79dc10d05013ce60c8807f012e02d2779c10f06ae11c207ec04501f932a66548ef29e6f068c0f24f09838e14cc784477b91021dec1e5886c9e6b14ec05283bc9c73027c71c4f1d81ce3c72799c13b0d0d3cc601580d49de30a7c7784f2d9e5a1dea797c10d1d353cb644083d110b53cae2ac8eec9e5315642be4105820a11ec0934f2782e63ae41404f239e46044c1054f2580660682791c6cd1e46083239cc50f039104ae39c812a8bd717ac0934f238ac211ba790c0bf04153c7e07884329e3b162c1184f1b86b2045c2384f1986a23c5e306861108e21a9e0b98df68bd719cc353400980661394004445b88b617aa78ac02701053c4e0b984709e231c443834f0f8e221ae2786c1911cc93b8e15c8ee29e1719a435782c69e1314446fb4f0789da0c2a749c5d31d253c1631c87249e070bec1dc4f01897213042be4eff85f60ef277ec6190a893bee162812982523be633986b09ca301ec7284ef78212042c00b40fd81c203f277ac5571d393bce11e820e9de304347484eef874a3bb626d857c9dd7183c30b85fc9dd301c428f8ee78cce1c82772c5950c513b8e2ec827f0abb15743144e8f83263a3a770c7110cfd3b7e28781ca9dbb17741404e79836a39e276dc4db05d53b660878e929daf064403f8e649dab1c4438d4ed380520b9a768cde904893b3e2ef84729d9b162c073841a84131764088820905051ce6338866901f11bd637a866c88b7116c39c4ecb8a621512764c10f08e13b1e278830a9d8b05cc05a4e9386a211c273bce550a3d38e61aa80669aeb04642ef84708e7b0bdc1dc473b85ee0ef430f84328e6f016c04547358cd61ac2399c52903a51cb603f814e8d271a4c33d4009801219e2393c52f07791c9629785448e470bdc21946a58d4a09a2386c0cb0ac60842385c00b0026035a384c0271c71081e15d82068c9b007432647038cea31ca083c4a3020d1c062e88d748daf0ad474946b5855e39da163c2af058d074615a81d083a70ad40e941cf856a073a161c2af05850b0615782c08d671ad435941658e060592339c7030ce51aa638186d68cd71c0c33546858d521a12333c6a90ccd1976354865c80131c0400446e18e021b82332c7010cc91a5e39286968dd71cb4375469b8e5a1a6a378c72d0de11bde39b86f68d331cdc34c46f58e761bd2376c73b0dd91a9639d86a48d3f1cec34f46fd8e461bf236ec7270db91b4639386d08cc71c9c33146db8e6a1b6a382c7330e09191639986448dcb1ccc372460b8e7a182a25ac70909691c1e38384b48e0b1c1425a467b8e1a12d233cc70b0969059633d81648cef19e40b246518cee0592004c6510011192632480088c8b19140044ec3874e0da2158c02b05d909a615882688833129420c441b894a106a1d6c4a7075937761e68ddc9d6b0ae475a40d98952036274bc2b71d2d3a6e15c8e9a9cff141c73f43fd8ac60ff270ec0291c39379e2488de683cb0af40f243bf895a0efa235c4a908d50ee625683b8876f12b41db43bd895a0ef2120c2bb0481091615d8244848f0aec123428385720a0a13ec2b904f909ee15c827a886b12ac21a4433895610ca218c4ab0861090e15d8242885b12ac216442f8956)) (q (ReplayFast.packedGroup 6 0x1c4419985431ede13f27bdc5030a863dea744c4e50066067a570c0510a063a22349c4bb098a087c113822515c62b9c572820f042208cc132826b15be2b8427285050d2624927c0c4e3064200d4179454f89c60c842a74f778baa17ea7b3c4e51e493d4e271832109f138c61998e308d131a243244e8986fe0d2a737c21f044e310c632821104ca09ac6198505032e39bc7444007800e39127a0c39105b537ee2ce8f40937f0144281837f1bf60d2a4aec021003a2b4a486c027137e035a476c8e90436085c47788ed12ba3d94486840b120d3bee344867e92bb0ae415b81491ea524c622e8ea4925718cc16186b30b51235e49b8931045e251c49588d692a716ec73e492b92563bec4a9821f1ece257277dc411081625744a68f65140d39260c48efa92df13640128196926325bc498498786ee140c28f496f845e251c10d892a8e6316ec2bd46b38d661cc2117c22f123d25ae13185a109f108be4a3897711ba08bc4c3897312de25ac10e899f1eca26340138401081639227b6c3991ed93dce3198f438b521cc435982c6932718cc163498791ba0ae415b82a3028a247a117c8dd045e261c48f82b9056e0514153422f92d6080411782b9057625cc4d5896704ce1eaa4c3c96b130e08544b9498793263d0c4c34f5b82960a8a7a1c91f004e3d0a4c9c409080a267c2fb89928a4b12e42924f43828a37b272ac0c11ec139264c38993028e37b271bc41d061538b61b6808a9c0b37c40cf4e01801e00540434a778022021a531c00f137f0054045497b85760ae4790494785720aec790897b137e0ae415d89470812258c4ae4a07840206640d9497b85720aec790893691c7115c1a6488f9caa146a2a7c035140d08064bd854f099a223c10088b1832e19fc305c71111f50806305820111620e5c447897b0a9e13341b688e31eee298c2a1850314d3146c510ca690e4122c6447897b0a9e13340cb867f0e2222c447dc4e30a862882458c97b111e153c26688e3032e1a0c332865b1eee22c447d83331c8a02bc0028046947f01c42408e1094430c6427b48b789c60c8401a85431147011c74a84f68c17223c45188ad0a9e238c7bb8a3f09c625ec2668321006a182a451c88f12f6153c266819712f6153c266820106da238c7bb86830d7a228c16d488f92f6007401080250a9e08044718f77115a223c4588319072e000445b4a0787560bca2a7c8cb1c02153c52b8a070d7e1a1453e897a8a9f14742a78e0111c63ddc53b88cb12f60074100836d072e2a441d58a2113c2014c1a58e2712f53806269897a940f25ec00e820106da281a2a7c9131196153c54880511c923802503ca0705b538064bd84d314fb00740cb454f92f6244c26988cb003a153c4f08197009e392252ec6651c891476282850313c2153c548400187561474702800091ff189c30a8f5a91cf239c2a788fe948b138c27b497b84020db44cc88e31eee25ec51089670a0a284a510c76511c5284e26384e30632150c27b8ed50a351a4634886651349281e4718f77065a0c5453b49f5900a22524f5c55707f1272e2f28e369303051404541cb8982072a452c04f00a227442a78a448ecb0ae415d82bd038a3dcc0e142018eca0804350c6a1099a132c4bb46a194ae13644cc42018eca080447146518d421942442c32d1d151ffe0a480d08e5f1cbc07c4525898215e2156c00b00260352100c201142614941568999043e281a156ca131eee1ffc4bd896b0a960ab23ffca13043e08940d889ea8a4b25dc10f89f2855b226c00f88850626138c15685251302153c4b385050e0a1adc73a420184021ffc7bb89cb13ea284c4b58025114a279e4f3819694270ae415d82bd041a082c25f89fb802606ba4fac2b9057629744b189f293970ae415d89f512c629f2451c313065a22c23ffc2b905762b0c4b18a06840308044cc81b1042e288233dc04f00d908064e58a13115a080445b854f0cf61414451467b840222dc33d85470aa21ffa45ec71109ed1ffe0128f7705760af445888bd0626065c34186bd05b60e341c888c513f6223a33dc0250ffe19ea100c0250ffe0ddc28182010cf729a433d47ff9eee138c458420185720aec10081fd0ffd284e44d89cb9eee272c51f8a1312f52aa671682da94d31a140cb4a13865a275e01289d7032d272e7bb86270c2a0c844e589770a8a0cf42a18383105d149600f84e3064200d41bb850305b61adc35c86c10a4a1c124fdc45d00b60fec1b48013097a06ba4f3c01f0642275e34186bd1ce9272e2718321006a0074305c1970cfa1a0c33f86c10cb61c447008047079613da2a7c2b9057a15362888065039514963888e0105ea15442a7854d09ee13e42928f430c621bcc305476591c63ddc15c82bb057a1d9425b84c5097212ec26d81af005e004400981cb0426284c534830f139629f45618a0b133e279c271801d0a0a065c33e86c10e0a0bd42a8841507f22aa24e5c30f05720aec10982bd0396275c4fa896b140e272c271801d0a0a065c33e86c10e0a0bd42a489fa93af3e044eb821f1331275e2a5830f05720af40e584e31f0a1b043828f831c020ea4281836713ad3e16187870f1c613e0e27188a89f03087c4bd4f7b86e2146a534c8e30eca0af415d84b7035e002c1734a1391a2226c4a0c21f114922a628287048ecf1d9c42847658eca238c0d886150c46) (ReplayFast.packedGroup 6 0x1c64705834d07c621d2361c0210036227a33cc14909523eca000c319000115a627284f687d31394271839f92ca30944bf4379824225141cf83e91276132c011837906260b6c35b86c107563e0444c43eb89521d142fb849487d3048432486250c2612ac25484ad06e60eac18c83eb0a8a131c281854315c220d443388630d9e382c36a82dd0e221c6433c84f50a2e151c1f485690b42178c750857719090fae44c8069030205bc25680af016a1d8a1cfc945024224fc1cf84ad0956309449388990066006c563894b00a21924263850307d61c3c71843eb8c8a0fac38246558a86145a1fbc32d11310e7e44c8069024218940c0861302de12a405a8545015e150c3bb437d86fa0e7c4ab894512c20fdc208893a8c9312ac25684e509c6249c612893e87ef258409083f7081a25421fbc3f71296115c034818102de12a43248899016a0ccc3af464980d206040b784a9095a0cdc49f8899016a3eea1fbc051095612a475083f7097e02dc0098e6b113224fc00d83ab006a19243618f80873f0df4034818102de12b41cf876b1f32256c4ce89c5066e02d432a8a6d11820eac057876e8cab0df41cf876b12b626744e284070ca92716255844c8cab01a40c0816f066e2a0405a865511a926767cc899d07fe1034556499d933a2ae23afc0af0ebd26762038a9c92b73e6454284071531215e25584ad09ca138c4dc8c2514cd1dae1cf837d0ed63e6442b84111559215e1cf837d080a1dae7cc8a61080e2932035c76b00d5214e25584ad137a30945384693895612b44e48c2515010e7e547899d1f322a8c09086250c2612ac254837f0a8a150c42b83e310a50df6034812112b627144f2837d14aa0e7c1bc8f97154612ac25487e107c61f7a1bec9e506fa288c51b84cb00460c9416d86930d7528de1be8f970952293422b87e0944701a41cf49e59f2e2a14547840514911a4e36886630d252716760899d80d20e8a4adcf9712ae25144a58457122f12a43f848cf8042065a349ce330d2521362ac876d817e0842349c0510a060d340288a3e8243048455a876d1f2e2a9c34983ff157d1a4e0908ab50eda267452d84db1f2e2a9c25584ad138e245c7d58a9512b600ac175830f01a6046c3a18a7b184a27144678033003602bc349876b8cb2011a3a1c41707561d0a3a2c9c702de05dc2548ec11f291d0e25584ad10c104863b6899d14b6136c7cb8aa7030212ac0b7844d066e233c53d895b0056048455f89c71d4e245c05a8a950cab02bc1d5876a8243267452d876d12b63b041b684ab089a0cdc53d8655146e136c7cb8aa70c36184c23a81211b9e17f454a85e907562132090c4750eda233c32a8a371f2e2a9c0c084ab02de05dc254891702a602d405781210e860f8c3a246558eda267452d84db12b600ac17580d501a60c3c05b8145122e233c00d8a23156a0cdc53d80af006a011c32a864500a2013c4f24a2394462afc3b68f9707fe2a9a511c76d095217dc24c814912b526763b68f97154e12a4202895b157e267451b85f71f2126764ce876d1f2e2a9c2008ab50956113c2dd8221144527964f28a9490d300dc27382f2909b12a42568869109a115c1cb8a949f5b12ec176476d9f5a1db452d4ac7895612a41fb8ea1002612fc735476d92b62b1c0c084ab02de3e64553840708062afc55a844d1f7e0cdc48b80b514f6233c057876b07563eac54a476b895612a4256876b07c61db27d6cfad158d27967dc89e49f5b10247d64fbf8c36184c254839b092a125c0a585fa9f7b140c1bd8457068d3eee05783ab0ed93ee625484ad1f6f0194288836a9f6b15641084fab872a3eaa7d9c5f709313ec62f184989f5f00440414fad954e3e644ad4fab895212b41b28363001a3ea625c82ec9f4f09ac1524fa584d60a8a7d1c24704c53e8630d86130bf93e7e05f80d49f3b15642bf46598cc619627cdc4ab095221c27ccc4ab09523e4a7cbc5571d413e560a684969f2703041fb4f918292126247ec8fd184a23927c7c5df02320a02763c0411d8d3e3631e85c68b9318e42e44f899e1e13da762c1671d89238e028837d11c53e0e571821f15b93dc602885031ee139061088e2b89820722576c6651c55135e0158af500562bdc7c1802b15ba152426b836d0032150c7c48e410a062bb41ca8af31f17179472b4f8989ae12cc5108b849f07001c01582e515ee3e0c575833708062bc27c3c63d0b7e3e1630f85449f0700ac56e801911622bd2720ce41170939be16482a49c9f13340cb4e458a220da2458c4c71161388e7708196800f00a40158019001e003400584db05c60b840034b858716388a349c38b015e01ca036c05106fe01b2003c4bb098a001c6488c1b1cde2e2222ac4531c5e0f9e31e8628800f001c56e8af71592152434940078972131425b8b8507ce001c60e8c7d1c9e0d9a003c4b9098a3914609836906ce11541d48549096e3e147c18719000e1c7a7c2c3a90e1e1c54003c6c10dca19947c08c110616105400383ec9f0713141c583330a863dfe258856b09f93dbe24a810f093d3dae24a849f1c97043c2394e45832e1a0c3328e4b000a3912725c1970d06196c1998f6a9c5f114c2c8844c87cf38bc1f38e0b0e323dea1f3c37f0a060144570834d07520f8c1f383091822138c19080351efe0bd2717c0511c952e162628b731716100c7178b850cfe))) (q (q (ReplayFast.packedGroup 6 0x21da394c51100ca124c24883688e0b14cc261445780b2072220bc6110c3217e21cfc6370b7d08ce0c982d48003000420b823306f2242a119c4171f2e1bb422b839f082e08cc1bc89111f561d0c481445787fe1ca420bc2331f2e115c1cf89c7082d182e26d89b6882f24fc3128613095612b42a2860b15462a3c2a183ab082e218a305c6250c26151425683ff0e8a2a1222bc233138e24fc7cb8001073e12a42568a8b15622a7422b894b0a860eac433423380020e7c1f484a9095a227c42984cb06f20fdc7cc82330c16242c4c88a9d140600942a8883b0e0a1adc16d836d06ee3964545483b89fe140c4a88a8a8c1700041cf889f0956224c18ec43b107108ce1cf82ef0002214c1fb8f99063a3794119833f0c42184c2e384cb113e20ec4c880250c1639d241dc83b0b4e210a41dc6250c2615142558a19082e150c41d4893873e0bbc19c4853800229441cf83f71f32293420b839f113e0bbc255833f107115e62ac857887d70514754400187d6214c4bc839f095212b41bc88f91162000452489511cb213fc1b68a1290a70de442984c7073e23ec38787170d821a147c083ab112629f44704893898e24fc53e898490a7136c7cb839f095212b446083791126386c49f894b119222ec2a183ab08ae219a1f5c3eb10620e7c265801f06f2279c470483186f2224a394cf970ddb0de4482449d9e7e1bb439443eb87d60fdc7cc849d13150fae1f581b10639182e30586b887d710141fb80271062214c50f8217044228141f58a3090a7009c33c81471be613d2418c02712e2265c33c814712ea035c10a80bf12d90c7618e89bd07ee0de44728f99137620c44e48409080e26cc7df89c09063186c0d9470784d60aa218ec39f063a1c1c42989b3095612b41bc83f711ca3e6449f89bb1372105c1d5883090a70fdc20088da8e0f1c1c4dc839f095a252c3a2c543075621aa383c39f05de10dc383837911c91c1e49f833887cb0cf4226439f87ca12ac256839e87d705146f943e586f21c1c1fb84cd11420fa425584a9095a3e6445a8745184a0f94521832d080a22a453a43e586f21c1c1fb8f99116a12b425584cd0e8a309442988a1003a0fa416b893f07d6299c22b85031f3638c41f28f1090a71a4c203840914ea3efc521474587ee3e6445a89b50e8a1a4c201840910a626cc19b89c48e8b0fdc7cc88b506f21c1c01388a107d212a43a289b3065a10144e088a9828e125c1b688a88e8b26d426d8e1b05d6270419b83ff10a50fae5218a7507d6271c7d5836d0e0e299c0cb80510a061d12365c1451e290fa626f84e509c6256c4da8e6b00261b2c493837907ee1c1c1f4821b11f9256e27284e30d96249c25584ad184a0fa410d837907ee289c3838957828a034a365c4e309ca0de41fb86cb0e0d249e25584ad124d252e31286130a89251635d893b9c66145a494c14701a5249e4fb8c25135122d625584ad1376309453648a1895612b445a8c25114123f625584ad184a194c4d648db9f3226ea383c4ab095a23f2365c0bf0cab009c06a419f806613e4300819e87d312ac25683e88c9301640e3449d9f32186c50c8217044227f424e8a2a8c3716ec75144f589ea085c11089f089eb283c10d89ec896b197436543fd86de2a3a1fbc121124613341bc88db095212b4494861b12c20fdc4a28e59127e0db41cc893b12ae0c9401289ca87ef186c4b083fd1252048449184cd0c920de446d84b51c6613d41fb893b1f7e255c2f2837b0ca913d6491861b02421334494864912c20ff4383871106e2150c49384f48c370de446d81210c360fdc4a584db1275186e4948121124613341bc88db0c3612e426d893b004a25444a2837705b61afc3428e4e92a312a4256805b06d524a62818505128a3ee4494494b861e0fdc49d892d80520baa30dc61b12460de446d81210c4a184c254892d1276271c4ab893f128a115c2a2854310f524fe25484ad072e3962496c4cd095212b4012892d128a39641b68e2505b524b62668649004a0ddc16d86b70e0a151c35c87111d1616842be4927896a38cc2b5851687fb12ac25485490a96252c1fe892c9153397c7878e30913f0c741898a5090af131c4544835828a0aaa3ddc2530e3f03e439a82c28c373e5c4a543798c360de40908fb912d214142638b850e3e1994739889e8f0f3c3c7454777806619323b5c6bf0cce19ea30dc61b024214142668b8500421334510461b86f23ee409086250c36184c0bb89290ed61ddc14089cf0a8a150c3c3828d0f751dde7dc802102421dac41a885713be1ddc26686250c2615142a18e570952120443d48579f723e6433c89d913d2215c1ca840913a9215e2548496906b12a41b68393092e277a3bbc021099a12a425687768ed700842668fb9095212b408d876b0292277c1c98777832e1a0c34086651c6601c4024836b09fe2e123b5cfb90c3605dc14089cf044e086c4f4884d13991b560fa81b103c91b0e00a800d01ad0df61d5886886f30de43b5837f0a061b0c09084c71f321894309837d0bc6147c38f866500da151405786d486fb0df409084c70d861dac028837f0952126408d80710cce1c847bd474589521a0c34086650e891dae3618121098e26140cb8121117619fc38888570ec7131c718475f865a397a3a2ce3300e2147c08d8fb08dab131c25588bb1182014428185431ef6) (ReplayFast.packedGroup 6 0x13645424ff385b22162407c24d101d37666ee8dd910593fc61938d229563209c558881a9fdf209c40e83cd10353fb63c282890f713d0e3198589049a3d0a7eec07700fa37a27eac16902f202d240ccfd506851e3640c828b052e1e3240cc81905121e825f8c61902223f741414aa9910221b41e3884292d313a455440c997e20e4c06446b3888625a22d5c6b30b5518b6359862c9fd3111c7f44feb8e1a37ea01bc03703413fa602280fa824f121c093471f887e1c7a757ceaf09853f9e17b8434896b03fc45488b5083212d27f2c3c510d53f8e3598f3e8e7f06340c2873e9d773f7400b4dc58c4e18946e28ebb035d3f8606583fa80870c0c0214a3f830a28fa7efc2fb00853d3e3188f4e9b87186430f8dc29fbb189c31280c3154d20ae229837490231e44408829110553f6e440843f10e93f6620e833c9faf13a41864fd585ee113a7e9c09b07713f4631988269f9f0f0c3cc4fcd812e010a6e2c03d1f112d7e6e2833306322d7a6e2cb6d063637127e5cdbb043e35127e4c80106e93f1e23d88249f8b13a41824fc38022002c0d48de900851a6634c86ac9f8309644214fbf830a1e4238fc0e30e3d211e31a88469f7702fc2e54fb9904e20841e1881c9df302fc6ea44898912120442a42c383120a4c1618ef9024504a60c4829302520b0a7c4c6270c3218943088f889f6714241b34fb180ae01540c14faf8052020a7d5c00b001a029a7cdc0c704da082a7cbc03b06113e5628581c69f2301840c14f899d3e06ba7c1c12d01153e06005801101153dee0788e03048d1ad612c84450d693dc628581c48de71bcc3584f4f81c6161c718c44504ae38c27a6c4451c613c7e30c86110bf53c4614981049e1f092c3d64ef3817e3d82161c18905260b0a76cc4bf098214f20aec293030a057416146b5831a0a5c24386b502bb1abc35886690ce605722d4c0e10b1216a24fbc27d13ee09fa745ce8b048d3a8622287f49d27040c14681269d1705c414145eb8a1619220aec15d01f109a61348291020617aa382c5370e0938960788e251bf539ae31386251c253986129871e8eff0a643bf4e5782320a9a723c44508861f6a38fc18d0e3d38c62b785a89c4b158c123471f85261c7a702c431085a03bc1844e038ac6130a6ffc1350115337666e831519a9180e6f584328b5f155c2be45ab8b5e180c2d54de7814e060a6edc39317c52e162198b85085921262b788489b8711cc0b884349b63043c24784708e5f124476445a98e5e16a26d7c26b03890f861f08434999f005400980a6995303c41234419915222d419080fe81cf039c20c4c7584ba170225ac0351eba12d40234c118c22187c13085c0970b03ac1fd4b6198da31d41898c8891b7005408588da846303841184b5d88e211ac08983f88e6b1cd44334b4f8b0e106a454c8a9183522d645a8c1095db309419e4ac7865a0c846674abf806a28c45224ab58d0e03ca558c3c710412ab613b81828b5b162412885ac95530bdc29e4aa7818e060a551c3c70fd92a762f485e71b0d192e00e89d5064200d43254a9981e2091254ace050cf92a2e14f85fc950b009455445198a321a02540c7190e42381c3428e03032d228606388a094fb03141fd415980422bb433d406f80422bb403740ff9f062bda07dc0ff02b203ea0aec15d024d29ee0a582aa94eb0e6c1734a71891a17e2536c4451101299e08c828294b716246ff80fc94a300cc5134a4d89ca3a24524c60109ed228613682108d9331c44508c908c5b18b42b685a88d17002c7d746578d161b2432b4a4380ae04cc0454a3f81f205740914a3782960222518ce95008d28ae00a80828257061409540738b76114a037c073000601ba513c01f008e398472f47bf873238f2147c28f050f0a5414387be851f1ecc14787ce94470e0c1c58b96944301640434a1f828e243250cc5710ade1fe2507c0c3041d28160c8814c93fb3e2416d49f780c2071a4f8c1e3038927a61b88f7093cf142476149ad8b2a26b236bc18f0dad224e4a3889293cb134c7bd49df807a32a207ec18b01f91d0e22287428b930ae42e448fb898e23ea4c3c4d1130d27662638f7a937b13644de452981da14a24eac01d1c9d2576012895c939f16547a64269852209a24e6c48f1de5272e2468e929393123c76c49c581361c9a4e0c4a91bcd26f601282da93770a944dcc2ab021a0a0a3afc4cb0ebd26d601483970e6d1ba602786e8936711741b449ad9bd6005c17f843293530d5404f83b8933b167478f42318b1208c24a8c9511e9d262e087846e930b187c30c85651d6525fe4bf833306322d724bfcdc306362da24adc5d712b525e601f830692d336bc5af831116a925960b88169029d256e08783ef091e11ba4a8c95107920f4c43549518ede0f1c3bc49278a120daa482c48f07f5240e274830891fb00ec0c148f99bb61da41e4884a91db23b43bc83cd0ed123b61e983cf10b114a60d48244875b024c29483ac91cb30fc10d8c168daf0b0472386d691b703540a748c18322025c0c148a18822323244fc8a11182227c18c8b5891832304450c3271141230644f8b4e91770c6c66e48b5987a087c63c48a99886087c64848a186660c6c6d8489f864a0c445b0489391da23d243bc55d0421219e0c680f890c713c47214853894a21da41dcb09164e086c5a3474587c611ec64047438876)) (q (ReplayFast.packedGroup 6 0x3db477f88bf002e152405b83ec8dbf150c36f8fff05e11b7e46188b3066e2102245c6e10e2a13f2170c54305c213144af84a707aa1b7c37e811b09161bfc47888de92bf0e2c1c388df121e23c611388f102922362245c4a30dfe243c2f2848a85c312ec25389e311be150c1c583d50db21b0470582f1069225f44c182e1147620b41ca8995080e2624206895f124128ee19b898f080624846f6898885c30b84171882c93c7278c51d802b11b128ee46c821f01ae02fc47549e3898a1bfe253854307161be61ea86db0dc21c6c38a8f7e869b1374162834d122a1be4262899b0dfe087c4ac8a09137f00ac6f946ff87161bfc55e87e9844e25640a48a348dff046c01084a7094617944df848b15261bfc33389a5044e278c51a8e8d053e1fa237cc99b122a0e2c25182dd0df2046c37d8abd0bca122c37f868520411bee251848f10791be6069895887af37b44ac434d89ba1314162834d06da0e6c1cb8abd152617941f08e0b0e3238421a6c4dd00520b142518ab702362b1437d8abd0bca0f5c245804900b61be45498e0b06991bee0a58a3b146a179c42e43d7894e128c2f2848b0df61b6c72d83d6958b0e1c55e814712b12ade26e8029094e128c045804900b62a4c2818371069e1b3c36d8ab707ad1cde49c80270e6d2b062a18a589557246c55580849263100c49c893114952ade05480889557009c49c4a97815e22ba53fc05b010d20962538383104929ce20e83f494bf39544a14a3b8946124442a4349894e128c1a449a1828e3c522f4c45d15260dbc72f85e90d6d257e7ab898e927b0ccc457491b828e24e2469c41114e6395449e42c5858a257a446c05500b637da1f0c4a709460f82412c54307a91bae272876285e3129c25282f0869301441a442c5858a2b122f4c4a70946382c1f0c503068d0b161628a971c5a129c2518503068e382c38c89d8858b414c52f802b058a0e546bb9055134219fc810904f12350b16716905314be00ac2538ac1058a35dc176830f09762b142a183d50db21b042f48ab707c23a941ff8aaa8bd3129419b88d31eba29fa1f0cac1094e2adc425885907fe3bfc1ae8aab0182005a162cac120a6297c01584a7094a0b141ac835706a221846f583e1156e0ffc55583ef082620cc1978ac488270b7475743e19c5a414c52f84a7094a2b142a183e1061e0cdc1ea88d314fe1b643608f5c87c3129c419904d11a50b16560905314be00ac44684a7094612840ad8605094a21c443283551bd6415c21b8ac50a8621ec29785450c1e18e4320887f104a121c2f482c50f3a28ec357812f02761bac0c1841307620f8282bc02b156e0ffc55580c11d4a12ec4d682eaa0ab0c3c71684a70db60f542a18ac49c5b0dc454b838b1236016c7168147070e2b02716d05314be00ac71650539342234c82689d789b2275a828c027209d3f8e2538fe2a09f051c39b504d86662b122d3c5a7066a13f21a6c5030699412e00d80469ef33de441650498ae615d438250478576164c3144a5b888e296a722c0651c8941160209044a08716442e04dd79bae06ba66ecc0f043e30ea563d043158e3372822c4f10611410e5868b0106262c0a820c59908651ce61398738a07f157410648498ae221222adc55f0ab618a21c7c38f0ebd3f8e4de83d50dba1aea50ec5550aa618a250dc18f0c663f8c16347338baa0a0a049c0930e651ab650e8a1b030519be33786ad058140f62c7858d098503f60c7824d1e1603f26becd7d1b0a10246b6503b8b2240e617b872302f20ef270bc06d1c2e2b8281bc0e30c661cd41634b4f81c610fc5a7503585ee0d02814c1f5014a14ec81450338ba6173c30b8449073e15d45c282fd1c8540c631b85f8a05f0bdc79a502d8ae60e7a815c4ed0c513bd64e085d31dea17e2814c3bb1d1a0792183c03b060d409e0c782c4a04b063c2d550238aae0fd23eec7c1052a1f726bbc02b05cd20460d8824680030004090478d8f1a204214bc84510360a5c3c94d679ace35c41888d7693bf030c4ef473f83161cfa7e8c6311fa108c612882309c4b167471249f18a1627c2810c4d3119d1cbe2e9872e9533167454c49cf81d6273a4e6c5db13993cbe14f8f2e9c4f134c7134bcb87160dc45e5501f89d2130a5efc38307160dc45ef4f7b87060e2c5e34d6986e235a23b5c76b05b51cde1cc87369bbb3dec70c470385ee267233ac7030cea100464243c19bba0f0280ec35d092d406e60e840918291a7e34f82c090170384071880a9a2f140c2828d16a0330f0c4365017872a3eca80acb370666360a809cfed0f9120560298814990310342018c8099cf1004673501189aa33ca64bc033006a325a807cc4918ae1024627500d873617e2805c5fb138e17f2804c6190c22386c2fc428995d22bbc2048af682070a2408150078a66387c7e9500598e20c9c57a4ff19fe22c541928b189fe30ccc7f85003a0062d2c1928b3ea0070ccc1938d9283c7078c7ca5001875e02325b5c401081e2daa7f0c5631fc13ffe360870f11f51e063c087c09f7f10742264dd9831a3efa3dacdd9108221641e0c3c110d51e063c082890f69040e0818e489f9f3f3c3cf4d67864a0c646b345a984a216a22d5c6330b560b1a7fec1910169381630f84e91c0a3f127a1c8031e86210a53ec6270c4a29f27fdcc81081231ba7fcc4d914a13fde31a82c69feb) (ReplayFast.packedGroup 6 0xf021edc4a7094a0f6c1a888610e6e0f6c1a88125016e0b8416284a70da6112443643db89460f6c43e87378ade0b1237cca7906222962371c09b07790f6e09283db016e0b8416284490da72af420883e794b22564174c02b05d5049625184a5024a0ba443884a7094a1b4a174c0b705c20b1417483e708ba0f741e0833c87bb0cdc1ee43e7824a0f6a174c125094e128c25282e907ce213c42f8837079a0f3c43989c50ee119c625384a510a2218441c83cd079e21d44e2877287cf117417082e507cd16b61c1838b11ee24e40138e6a87cf02dc16283dd954a102452c42e9824a12944288125094e1294174846107ba218441c83af0b5a0f9c1e6887487cf0b84250844b207a0f9a2d6c0b711150f7625e835b06090ba609284a3094a20dc1e683cf10e607cc3b84125816e0b8416281250b5a0f743388369001a1b8c1748a588dc7128c371467187ba02dc33846c58c3e0ebc21a43dd8b5a0f7420e82c509461b14372c83d0dc7112436cc56f10f91b16188832711650f7605b83dd058916b616280b70b5a11741ee45ad816e16b4338c39514b116b605b82e107822962245c027071623da1e0c2b112b10496286850905e211741ab835b09160e2c1c1847505c2129c2508125089220cc17283c1110e1152092c437016e0b1425384a102be056c0b1860510da15ac43789c10f32049433886690e5603e42d682591012208415d859d0c7618a2245c4a710950f762048aa485e3128c3f840b7858a1fa41ee86c5016e0dc41c58a4705e223da1edc4a3094a21c2178c7e912361cda05bc6c507ba0bc424582c50fd2128c25283db11ee1b8c52386f90db21b944488a4b0a920fb448d80b71baa24e2448c41d12411be63f48543094e24f41ea46e38fd2150c49e895e87b71b1416287e90a86129c3718a4707c21b3c36d8a9707b51b8e36282c50fd2150c25386f907aa1b8c37086670e2a22bc73989d30a2201943b184e51c1226c237cc6c5058a1fa449e46c587ba0bc424582c505c20cdc70d82e505d60db401586c50df21bfe19988968df3132437f46c5899222fc44843dd85e2122c17083dd066e1b141b683870716385448746c587ba0b1426488bf05e2122c19b82e105d600ac44b43dd858a1fa4529893d058a0e1c2f285430992129c1ea86db0dc21c6c38a8e5285e30b143f48543094e0f7436286f914a629041c382f10c9f193c1ea46f98d8a0f7416284c905c21be436ec36d070e0e2c1768029121d0f761ee86c586320ccc45943dd858a1fa42a184c905c2257c1ee8a4114ca0e5437f88c687bb150c4af82c50fd20b8425382f10d8a1b741ea83dd06da0e2c05488c7148e23dc02d8aaa918f0ac470d88d889170b143f4848b11be234c4638407081a2a6a46fca4f0806292a469c48b11a60ccc19788c291a7150c170895f11a62a241ca82b1129d234e2a1895f05c20b14201894915060e5415848c7955e100c550448b858a150c26484a7118e0cbc2d188d309160f52469c543118e0cbc4af82c50fd20e1c1c588d3148e294c47b8f6d098224c2469c38b070e150c463832f12be0b14469890f120211747f088df043e23aa469c36d05c226da463c2c50fd20b8452788c7070e0e2c5578e1b1211231e46182c5099222fe19986f88fd3150c2648325070620944af840f0db21b6c36086b90fd239d472f84110812008c448834f1186102472f88d3117e104472f841d118e248625184a50732117442748d38812234c53547e986320bc2369c35110c11b1e206894e8c9f1b74362434f92022a3452f8a82869b129c25180530a0e0d3a171c4a70946129443882f710c90b8616284dd05c20d3417183d795660cc446642e3869a0c3c25d82e307ae2a9400382e687af0c3c173800f119a0fe418d841d14f10b8e1a6899b098a0b8c1eb8395157a101c5528f5512b10f5e1b68a930a060f843698e0b0c9e1c647388a350d8e2a941eb8abd0dfb179470843d78fd20f5a363c4a3094a152420383ed157a02dc3ff8958869b0c3c262831906660cbc2a186c70dfa001c1a6836d117215c449046fd913a1bf41b688b907c2382c38c89e49243140c1f08df90a2d1bf625b89208d8f0cbc1998319061e12dc36386fd12430b9c00588b3118638dc45f46fd896e12ec459892106a21bf2490c3051186107445f46fd918629cc45f46c78666001c203834d072a231a1a6c30f05cd0b8626e84c5058a0d3417085430d8e1bf44998943028e24824a1c95f136a260a499c4c505c21bf42a1895f043e089c4a189b5028e052c499494393f228a44a1814b1df11bf62a1895f0dfa26545468227145e25540a289b48df3150c25386f892bf129c1b883e107aa214e36d86ce8dfb150c25383870bca0f5436d86e10e361c5436fc51709661d8a363c34d058a13742a182e1094e1b1c36f836d07360e5c1ea86d91c160f842068a8c8dbf0b1426e834d0d8e1b7c2d1843710a61efc37e884290a7129c252886110a623c6297886b8c7a151237ec2c509ba0d34363843705c212e437e47bf8c7a16442df46fd894e0d0417b8e3d10960dc445c46df869a10dc2a184a7094a210443a903510d51b1e36f88c30a860b8425c84a70d8e0db41cb83d50db2382c1f088b88d8f150c01486c705e222cc19b82e68d8f00a425384a3094a1b1c362864f0dba0f541c38371118e22e4173805b0f7e)))) (q (q (q (ReplayFast.packedGroup 6 0xd441d7831106722104220c82d07e30e0c5604317816e0c5c2ab870487cf02dc26d833b068e291c5278a59065e150c4af434787ae0d1c1f08a931306150c7f143d7864a0c8c55943479c161adc36786db104a26f44cd433b816e136c16c43178c3e111c2f442e18bae18a46fb859508810b661b88383148d0b16308860f2071049625f8301067502de09280b7058a0f5c2d682c505c2049416c83e707e20c5c05b89590cda00ac06082ed068e1a9c17d80170bae3c6a1a3c02b068d16b616280b70b5a049405b8ab28cdb0d44176802b0d8e255422e894f080625221f8c3e7062e049417c834087cf129c17080b7024a0f9c1f882c515662334549840d157a386c48a80af0036385a2d6c403154915ae089801687e30f9c25384a510c20c5c16c8125016e0b841628ab30682100c17f82fd154a0fc41f7845d09860d8400b802b0d8e25521f3c12506860c5a1ebc66d15650d1e2478dec862f129c18b8833024a02dc1eb431785b2049417082c5094218141f385ad07de0c5c382833b084e0c042eb84c306b60eec6fb87fb02e605fc04d84710c521d841a3884107a220b437d89cb108a15ac421863f10360a5c81386ab0a261a5473c434789421c0431e884886771c141db83bd06b605e482084c2862f0f9c16c85ad07de0494170833b06220b941a8872e86230c5c527831114dd0c5e18b832314810cee1f382d90b5a0fbc1708301088216b418083e705b20fbc09282e1094e128c19d82e505d60db400c84c309fe19c41988a89068e263a338c4a7094622e444e83479c4e0d1a2d6c125016e2acc2528839066202dc46644d589aa293c19388c289ab0cc419188ae888f18641d78f4b08610f9e05b82e107ce0b12220c35b09850b8e0b983b108e50b6609280b705c2129c2518605094a0b6443888651c32203422085e905c620f422385ad0ce210c404d85910eea135443e44478946049416c84a510e2129c43285e905c602dc30f86110b7e111a338c4a3024a0b642528871094e21942f482e3107a0c0422080b705c237dc2d684310b2a130c1a98855079a0f3c43d81f30ee916b625184a510e2129c432830105c620f4250817b085639b42d645e9885e10b40bc861f0779110625182d9024a0b84162844110fd111e251887d107a111c55944d584a2296a220c4a3094a21c42b5887d0b2210b4171883d08862a6c2048a4f05d2253a19dc125016e2acc1918a5885b3049417082c5094e128c252887110ca0cec41e84d506060c0421385e905b205fc04d809f0eea0f4c43d8671001e0fec25184a10882156c31e887c8ce3128c25288710942005c1f984c30e0221fc2b587bf10f90b662f484a3094a21c426a8427067620f409282e1058a19c442a83cd10f61a9416c8ea505ca24e2352c4a310aa20f4250855f08820b9443e82d90c7a21ca338c4a7094621942f48df70676049405b82e10ce20b12220c4a3094215ac220887f111218e42ad46718da62acc1ca866d881e29622f4c4a3094a21c426a8427067620f409280b70c22128c2df85ad9566110443e44d589460cec41e8125088629bc18d88c28677128c253886505c60494252887105c20b1419d885509aa21ec1e8877501360ef430f90071faa10ca26ac4a70946219425288710a5e40ec36c433b8946129c43282e3094a21c44d484d51bd60b7c19d44d5a0821c8c30f8595076e0d3e1a984c2824b0b1425384a3094a04941a7887110ca135420e83b71fa614bc3ba887b07a61b9226ac125094e128c1a78865094a21c405b82e1058a122c17183e7954a10241f3448b876e0ee430f83dd82f210d21a7c125016e0b141a7848b09aa0f741db83b90c3205cc23944d5869e049426a83b7024a0d3c26a82e10a5e16b441b84a50cda21d226ac48b061e02dc162833714b2233426a84110bd22af2336c4a51fa61a9c3b9848d07a221422d6c34f05c20b1425288370ae221e2245c34f024a0b84252884f091616b4336883710f119b61a78125109e122c2d682e10cda1a9c24688370ce119b67df848a8b5b12946fb83b702e6026c20e877310f220e41e789cb10a1122e427834f024a0b8442f87e9069e0494427885f0e6e0f041708619076a392c23981670916211424682e50b5a20b2245c1250c3211cc725834f109e217c39b830308460f041b9848b079a0f4c336848d10121df2336c61908ea0b84303815f02b61e5c40b87050aca07dc749828d0d4a19b2245c1250c3211cc0898117069e14bc427885f0e6e0c0c1e082e11106005c24682e510b23fcc245893890bf0f0425288791072174c246847310a205cc1e68df70a5e21d2427c57105892026089811702ce213c00b472f8e0a0eda353c3b70772186478943c188d611b430c86a6869f129c162834f0ae221ba1b9c1191d9d0dbe172836e869f129c09280b705c20b1439785d310be1234425880908e60f04089834f148e24e41b980d1004e23da404c4a7058a0b8405b812510be12344258809069e291c49c83731caa23da439c8870c51217e25284a710c21b4c224856f10d9213e03e8e64906f0fbc382436f95260dbc52c4809824a02dc17082ed005224541b98a92869f0e04204838506de0d3a3f4c3b71bee107418081730ee3175c23947379b860eda2ebc5d70bb6130a1edc52f1bed049609280b7058a2af41ed841114b10f6e05b83db05c2) (ReplayFast.packedGroup 6 0xaa454242d986f22442154c32d024102161cb802901090a5e26c832b1509057e26689d51dc23d4a0adca95032d041623d81050dea041a093c6f70ddd049615e85390c51045e08b856a82270b842a240b98c1a3bf205bc0b7094e1fb205bc0b702be181405c860d05e20b6408982c5024a136c1a481270c72190440d815b1e2e0cec23a882d13920e843c9829700d239220adc0b7024a049c16c83490172044c1628641103618f426d82f10ace056c1a8882d07e2117470c8e471e85049e16c8125069202dc26d80b902260b141788841024e0d44220412785b204941a480b902260b14420833b0551049616c80b902260b1417881270c22049418b83e109860d6c6fb809b060723b418143e18172049c17080b6862f02e41788127016e3c642f8857e85c318f431c857685b30bc405c86110c1a02dc2db82d906a20edc171841d089d0b6605b80b90b6e049c2be80b90c221294170885107c2107417883b706b602dc09384b709b60c5c16c43e1816e02e430786110b6e0f02170c0b7017216dc17881270c22183c17085f10aee0cec22e83c188a6113c17b83c085c30fc417080b6871338a4180cfe11c31049e09380b70aae12ec05c86110c1e128c252887107820bdc41e8301086205e46fb83890886230a1c4c4a3008a13543ba8dcf1fa90c0609384a30172183c30880b70aae129443883890781049e05b855701721844306860f094a0b8c1a8830108de262c0b883ed07c210c4093879b090a2a8420089551d82294a1f0c3ed0172183430880b70aae0b8c1a8830108de05cc1de83e107e10fb605c860d0c2202dc2ab82e306a20c04237817102e60ef430784a510a20e2421843e1866e0f9a180c0b9016e17c430686110aae0b8c1a883e1060218f42bd42e3876e0b8c6fb4301894a21d4180887887c302e405b85570c22183430783c105ee0b8c6fb8351071202dc1f385f10af618f426a83dd9082211428a882c871316dc1c443c187ba0ef21c4c2f708a50dbe17b833c869302dc26d84d4868f15542ab898a8603145442842e189b61b720b1c1190bbe09fa05cc0b9022712943f740b9817205e404d811302c6128c3ba887d04a20b8441e42518b2211243914163894602dc0898301107a0bdc1b780b70c12128c0ad81630c0a09442d085af1bf50c0608980b90946026c3ba82e187a61c9443d4127816e2abc1c08389149e242426d8dce8227044c05c812705c20c041db835b0b3205fc25080b7143a026c1a384c306de02da1a3c0b707ce0c5c2a28303905a1d841e888408603185c21382e285c3026c0bf8179094218a4170830107620bdc2eb833b0a8a23b441642e1886a11941db42a9816e136c2a1834714b1049e0898351076e0bdc05c817313960db40bf84a1016e28740938e470aee114c26d8347149d049e0898351076e0c0405c8173139605fc25080b7143a05e40b5860702be056c30285910e3a18a42ed83e1024e10c422f839c824f0c0417b83e106a2159c20e85bb0782123c1f681270552400a093c28505aa1e32089c0b902f205cc05b85670c0e057c0ad86050c3e186429b8533076a0ecc21984350aae0b8422483e102260c5c41689c913961e4c4228299024d0b8630f80b902f20ed421a80b70aae10cc0b982e1139615dc26d833d08a50b8630f80b902f20ed421a80b70aae0ecc04d852f0a6614dc05b88ed02260b66181882c82270cec38240b9816e159c0ad860505c210dc1a682f105b202e422482f707720d441ad885b0226155c181c36f0985044e6fd85a9100d02e616c82f105c202dc1a4841d084602e46fb8351105a0f9c0898a590a8a150c42c411389420c94552888b080a18a42308abc81730b8422982f10c320b8416c8349083a0ebc2398113022e059c1b983c11c9614ec297853306060d3405b85670c0e057c0ad8605088e12341f6801708b60f8401586ff0171116e22d801687db21143c983ed1025116e05b85bb08b60e822d6c80f104d116e03e82a905aa07d2223d049093d0d2605b83b9077a0d4441683e706910b66170844708920b62223c44705e20b8422982f707720ef405b845b0d8a155c22e870509b60fc222dc4211382034c22d83831271116e05b80d309b6373c1c588d8888f0b8405b82d9089215ea1f8c3870b590b661b682f105c202dc1f382d908b616c41f884a1070e111c31484610b5b0e0c52943f1816e0db41f3852f075e0c5c1f8884088b7114c17044478706221a093c487024d0fb62438291024f116c09343e789b60b921f0c4db09850dbe26d833c869b14dc18083bc86930ebc18bc6f9064a0c645204251901a09447a640b9816e155c2ac84bb0a8e02e41b6836e8173128c2528a9314122a9405c83ed0dce1b441f042e1816e128c25282e1062e14cc297853b07ce151c2ac85570bd20bdc1d7883d10f60f342218a891536280405c83ed0dce1b441a6834913ba192448443e78c3e14cc05b8b8505ee0ebc1f384db203d0f9e29784a30e0a0cec26a8347158220fa18bc2e1016e128c2508df7077a0f9c17b83010622135441e431189b60d3c17242e1862237dc1de835105ee0c5c17043e7943a155c22342e1877a0c046fb835b016e12841f384c305c2111e2a9817b08610f9e2ab84c2862f02dc26d8545062e293c52c832f07af150c420431787060f5c4164311816e14bc18b84db07ce)) (q (ReplayFast.packedGroup 6 0x8843498a3d07c60aa40a484a9092e035c46a836d0056298418a8ff4922f245c4a58a0c8ddb000427ac4f507ed19e6491822512c113d6124862102fa0664122861309ea170475182490c4205f40cc824509ea184c4c885c30dd913d612483e30552379433c84f512da08544ba4991957208944c8492f924624bc1108934929708944b649178432085c4d146ed89561d0a1f1c3f707c6034a312c00d002a03521f1c3e3122e11e451a84750c4a05bc0bb84ad029e01fc3aa87ed0fee0f2c09387f287c7252c0a28f990dda12ac25487ef07c61fc24a5ca3b08ea05dc51a8f49122e12b423c886f0efa0f2c4a58882947711d47d04807849a201a40fc25304ae207a47cc1f311f128be5178854946b0e1c3f14a2f88f22172516c00b14ed250e31f894307c128a609f852093a32744075842e944b04642ef8f8f04fe1444366837294372e4c5e9821f177128262e98a709403275433e867f12d737c43888f67045a25aa4ffc6f504c527e66438dd318dd27ce16481f493cb07c4155472d891e043c39649e388761fba47ec03f11f9277677b814e8e5b064439649db86d214342fe49d38146005a4e8c42d133a165410749cb8ba617ea4e2c0571f051a963529045153126c630f86110b8126ae129843b01c61cd639a82c08caf01dc05a44fd80563d5201bc657006d13ee27e84af09f5041e274902a81cf041c073462d84aa18b47a849a786fe0e4468448bb91762c324afc95f0741266e2c884491f1923260ba88c8932f0c3449cc44f06811aa614286a88dcb010437248f991f23de238fc6330e3d1366088893887fb13641fe408580b602124cac58d2059263e02c873886bf14cc1af498da00e1b8a38fc2590e3d0576129815c9313134c54042078b2e081a4c1c4eb1b8925f60518fde92ef0624788495f874e123c1b5495989260e8a4aacf4900fe3b124a7c38b1779253604d8df69293086c60f494382d20b5249fc7330545049e31c8544820f049c083493d9b56332410f8d3c9273080c14149379d8a01ec77b4933854239ea498c41d1d8d248613f827b1237143c32448d9821a236414085610c1a083c12d8232922b16c42db86289223139426684f8921f187c30885be921311cc23685d3093d0b1616287248b173b140a640e78b16039a483c63d0b8124062c9824491ef0a6c11948f58b261702475c56f04aa286a46fc18b0b51039e1f180e691b30a6c46148d387fe31aa3f4c7e9081e10046bf48cd9b4210046ca469f8d3e3c72464c1770c51231e3df8be29187043413d48bf844e322a45cc3831ad922ce698821f1b0922be00e84d314d1139e268851b1c6a397a01bc4e7006d22b62e086c78c2e17ea33ac4370ce919463638650914b064c1508e96913b33c465882191975225e0b8816902a1224e29783b6912307ac0e3488f844e32ba445cfb50e1a031c06c48898abe0fd2443ced31aee053a43ec4870f2d1aa635482270ca11aa660e821d18110eb635483ac90e70e4448948718c6e11342e3485f80c60daa427cfb11bcd212617e859d1bb9210e6458c17043e30fa420c2250442369a41fc23d155920f631b85c6906f1bd4419c0cb1c31209607587229027187c30885c686bf027c1af480f89a613442638cd4901b15cc2ba84c2894318fc250480998c231642078c668ff718ec7bb47e99ad6100c6b947bf87e22fdc2048bfe8f57071c0e187a38a1e09fa3c3c4ed0b220c323b0c38500460b6a39bc30d097a0daa391c59108611c7604d809506cd0fce17e80eb08620fcc26146ff899613944fe435f86be37da37dc70d1c511be62978fd6800f0b9c00382e48def124c1d346f58b3a32a2377c32d0f0e1d7a373c45d1fc11a4634889248bbb177414146e589e206c471481ae8dbb3a5427c46d98a1a11841b4451180ca14440e346d38ab60fea368c4db0afd1b3e22e83fa8d8f087c1138c388ca3319c10d8c448463038432882308d8b147c346c68d1cfd1a967f58e288d1312e4260857e8cbb1a24516865d120e0ae415b82a3028a253232ec98d0cba008435289db009e1b143418665071601c2362d02113191a964c6802109a61a9432e8689145a0ae415e82b70a9a2a1c152805106fe178c77446a585720af4282850313b615345434689929a263415c82bb1e42086c4ff467187360ac2336c5570afd197608d80d31299182626083fa8c0f12ac77246058aba084a2f4c68701a91696797827f0bb215fa2b5c50306e2147a26ac35716b9129e2ea8e7a894b12dc25f857e8947070c02e8f90894309742c985c688cb3f846fd40fb81f6117e0c68f0a88b716945f7444791262372220cab5030510ce66e8c7287fb132c80843f18802103c5fd43ed857603a455383e18b26090a0ffcef70299066e49b897707c20084452819b04020ae415d8f2113e607e40ff8a57115a00cc3448f6687c3066c15c82b711ea251c46b89ab13e6274413389a71449066e49b83e112ee080415c82bb057a1e8c0cd83ed114a008479089f303f6191433e86a1032d0fb64bb88f5128e27cc1f6821b14490fb615c82b7134d0f8615c82bb0f550d26269888f20410cee282851e862f3b9c4d242a98552265a178c65d0e2e1d8a16cc04f0c890aa609082a914aa23244ea86811c660b6449f89d9151d0aa616c82f105522322178c4a9095a0db472c83fc82b302bc0ac42a989b2) (ReplayFast.packedGroup 6 0x9c4c04e5384de0832728c07500f6005a35ac6b50f9125861558961054938de22187d69c5b18642fe4e27832201fc05a4789852a0a4c3c44e17968e0ccc6d24e1385ba0cf249fc93f055538467a38ead14cd12b610084ac9c1304cc5014dff8a8a1c944934df988c212526f7cec51bde0e8a35ac7f70fea1ad43c24b8580522e126f7c511050526ae0c689aa9bcf11e43f844c98992228a544c2fd05fe2a226eec11708d924de49b8150888f111c46b4dd7857637a400b8183018e091a6e2c07f10ab3b1455c447b90aa11ec3cb4dc38c66040a6d5cfdd1fa92a9e52d844e8b33113c1a142a78b322a9a08ac0671dee04541534da18572060a6c0c80d0bf535ae0008aad07d134f631c85450c32402a698c6150c4e1512524c4e514923d9a684c4cd114532be6578333064e35c266ec60f1f0932be5988325167532a625e830c991f0dc45f94c85804a1bfa55fc4cd157d2ee62548dd4957f007455f43d987160f625bec4b71d79118e1b58463074d2c0e1998b0295c30c6418d8b0c90a70c9c7fc43d987562b8442983d895d70ae413b8bb884e32bac15d827304e22df2575c2bb038a128c2878aea98ef16440794c7582f237da635ca8d048530fe135820d0982115a61cca8d048d273e28984c2935b01840e443f3935a0fcc4e74bfb8d5a15f24e2c027138920ce4198e2897ef17641414be38c2e2f8a538ca7109452fbe03a8e5084e7143c1394be38a262a325dcc183018625d2533c5df14cd2e16376808a94ef004453b4b7d83062bae11d83f6958b04cc37687ff0016021a139c27303892b061aa8df68df71bec70c4abd8846113a52fc26114bd235631f88d4957306440a74ab78c2e09bc1234ab5895a1a4a4fdc9fb041d2ace5ae83f4955f2a341fb4aad867a0d0c2248fd6955718dc34349d18d9a2742303c6070b32130a3b9c43b0ee52a9e17e84f2954b20344d84aa18ab62a6e06283f8952f2df45c5840917052a560a181949527041c1844a8f951e31c457a831518ed2a3e547832d06262baa547cae9064231a2546c59b0b2e130a544c5d708e3045c2384a878a1a0fda542cdf50b892a0e4069008950316cc2dc83f694f310cc07f832d115129de00a80f2947718a409d812f147529ce13882a294e309c40c14a6f84c629ae2da85bd07ed29a607b8c60885700fc2154a6580ba029a49dc93b0e2529865328a6116952996530831b1b2d298618c83331681297e81e85c094b70cf4212834294b3016449081c294af015c0414a5580ae37fa529c1990402060c6f48692949f18dc2fd4a4b82e605ac0a84a478c2e18342e04a4194822c041998cd494830c941938b0c947b050409a81828a9301642a48f148d470c8455f461b8d463b322a4c0590a9204e401e861a947703cc0c14a39a07a12aa50ec1af0d2604347c04a1799860eac66049fd899627f2451c03309ca228a50ac6ed010d284625681ae941b02fc00b4a03816602c40c1466d89b619b24f7c4d3098e2e8a4f6ce430bf1093e3a6874b049e1d5a1e4c3c90ea926e66f584349347045c2374991818603ca1e4c7d707921fb24bbc9e9204110be6f5842e8cf7140c1a442d98cf60b6432f49758aba083a1e3c3c70f3125c6286836a88cf119c46446c58a0a1b124b6c5d708e10d6608b835900cd044608a8111002d170e2e1858d041d10ae2158f06819b03a406645cb8b9602d213ec9b904f925860c8862092971944606493581420792497c1d50a21248e01e8039030524762648dee922f0f0c3f64915886203ac06a490b9472087c4f748fd91fa242c642841118d5242e202840718e523f67fd8c8e91e73dd412f8e2891c301840c148d58b2631d2460c193021a0a6c0a648a786ce0d94286846e9133060c77b867890ef164422485c6909f305c56e80f71815000600088fc820f0004083483f80022452418c001207d1ffe000884e8da700043694709800220fa220c001088117a600085e889470004251460580021812092c00102490fb600083ec8e03000443b46ed80023ec22adc0010ab51ab60008a1c8d2700046eb46878002411a33cc0011c2519be00088c08b9300042e44455800211522aec0010ab918a60008f328c43000479e461b80023602062c0010189184e0008ee28a93000438444f580021c02256c0011d3d12ae0008e6c8953000434343f7800218a20c1c001030506260c482930cde25da1f4c00111fa0c221f1c5111ae90d2e259834a86f319fc3888a448553152442b4181897e15f20bbc049038d000633c800082430e447fa40018d260f8c1548001114e226405f8f6110610006090817700021a4c1f182a906f20fdc30d8a031de6242a090c6ed02420cd41f484cd088a13e40bec7170d0a27520bbc1770d2628344b080bf07c60aa47b08379123905de27a869307c60aa4113896d124602fc1bc8f6111c105be05f87fe81af00540e440018002188430985c101ae12ac0c0817d02de05dc3a1844f0d59000606b869313da0f8c154817d0956188425484ad0ab204840008199048a37941078015002624bc4b885f71f3a12dc25c84db061a0dac5088a15142e0ddc1898ff48d271a4c10d86ed87c60aa41fb837912522382349c4f50cf30fdc1f18ebf055113d649a83e305520de449488f281af0f8c15486ed0cf2035c4d182231d7e25d206bc6ed0cf2245c05f84f5044a))) (q (q (ReplayFast.packedGroup 6 0x3e167c2870c8b0f250c7cd8ab4893b1c146fb443f9142053a20dc8a9066603fa071c43f0b0e038c24e841a92db3e4c087896c9cc7098c70c843c88cf41141dd903487fb134c1fe8e62883f108420f8466a08f08dc13783f69bdb274c1de4b238572082a560c6c31bda396a42ec01713a62b02165c2cb0c850c4e1898b2288ff217423f887e9c4b113c7128262a083017481fc03b014d10265b7840916cd252e0c981fe8eeb1df423c8774919b252c466503b81a620220aec63502b940e600f8adca06f3ba42be50359d8e38647ba496d9d3a3e4c25f896c9e3b1074756476f883a309230dc61b1e391da63b78768a05b104462c502b93fe113a61cc5251872098a813c17302d6053280dc17104da091a7d0c62501aa37a405f82469e7b0c8c7d048219996331c2d18ccc8ef30f2c410476f9e7a1dbc1e18778a0230ebc19e48838efa0f4444149d3813e274a805c039077918160618604a013066c32e832b0652232a671c607086125ce671840919d9242e485897286470cc4191832f16b1401e09e813103053ffe37a888f1c313fee58280af1735369e0338dea9aaf0c941938b649a7702bc44d415b89ca056a2b0cf210b02158479d4cf19bd2091a444c5d311112d3e0578b948ab7156c74e46f38de62d3a66bce190e8511ee23d8477090a1e72658c10f08d92c3e2ea8830927b030c4ba488f9fc23e3c38647998f3224f210ecb0f043a2bea3cfc3f51db2335a3ccccb119e2086c6ab47478e8e1e6410e888e8f33355410d8cec8e8f369c69d821f198d188e3cf874707961e62303c6170c3e188c3034da19b42083a71ec1990402050409a89231fed14362868e3c9ff304e450a4ff7828204d43ff4e359c6a146a3d8c24b04ae1ec23f3c38d07262b4a287c2570fcd09e66488c83081231c206bc50f04f2035c3024ff38c7202e42fd487d90fa21724adc9cd12b6130a7f5ce430bf5238602e88e0879f0f3c3aa4a2b801e28aa7f2c44d152610d27f1c013014e030a7efced10b913f062f7883e9f1726c44354ed18a5614b455248079e2e127a0b1c807103903be0b18494808703bc0214b5787222d5a755c2271ae5010e051804290373f0440d4e359c6a0b6a73ac74d04b21d5a6c8c5d5054535f60f5851097b32f645ea83931b21251626889451ce91fa63f48d7c99af156c1fa4cad995a086466b4d9d9b3a089410c8afa9b3b2cb410b8b0e9b1f369c6c784091b3932de6978cb7043e35ca6b6c0411da135a62698f8a9173141445745198a32065a3efc8b90fbd1f861c18d688fbf35b47fa8cb88f6f356c7fa8cb4830f029c25441058ea21f7c3c187e10f6e061c08246139d56184c7464305a08a0c126afc0c3041d21064208d5e9faf136c4e14fbf8a0a0d227d8cced19d2101c67141bf837e0792233c46703053e0e7c18c4892f3150c27d491d828a0222182ca99060a25e427682448c033a24300891c9f3314ec7cc4fa19f422db41928b549f430ccc1938db89b8f0ddc6e34f99814a07927cac05b12e13e461fb81070b3d3e166ba8fe09f07103c62b4f7f9baa1b0c05e80bb14063c52109c0c304253de65448ea49eef0b7c03e802c9edb016c1ce4f6180b23d760ec8f949ea31c144a64d85818e0a02420c841198e088c6764d5f9972357c1138d849e9b030c1084f4b8c7e08ca6e9c20f0d9a20924fccff7058e3f4444048d39ba6234c4fc4f4998da31fc2028c8688c30e9c1d0846112e13d0e2a18da497cb0e0c5f24f3d87a23f925f2c38707162f92799c5450e4a3eca60ad01b181d21e62018c1490df220c3be83cb10dd10ee21d887890d31b044344d8d8df21512669c23504da060a668ccd119ad2f862018be099a3334c2018cd09297103c2018d8c8d531aa44a54f1b8876214278cc53b1fad0d3e17c834e8ecb05c43b24f17828604dc0c14f13822e11ca788c13f0266060a5f1c61f17c53c3e232844e9cdb084476c87008187030c7364f0b8a5a13ca72ccd89043e34d21b1ca8706c526ce2f7857e8d9f26cc26086ce88cf119c72c4f079bc615646d0c0c7018636841064eff950e0da277ec6370b813be640684989deb094c5584ef38afe3ba676c86ac950f14245434ee592e2249c3434e238a1214345354911922213347114ee38aea12aa767c50f0a162a025d3c38b174d2abe15d8aae90eb3ecc1b383650bb62a020e5c2770396084a42cc3530619212e21d88748ed31da442583cb10b13af630b860d0b7d3abe30f86190aca1c122a6c54d07410f1e3c983c70f3d3a8e38283bc9d3f18641de48eb98ca086c621476582d205322a4c7650a9110e621c88ea85670e441594e53831a3a7a55fc321157d29d6269833a8caf025432b49438ac2394a273c02914e9097612e894288bb11741ca84b906d2005425d83fa895b066425642b38a0a139a118c2b30461169608685a48f7706343dd4e9f887240da46cc29b11b11c2615d8708909321244ce4105851a041274ac4911de93a4e24187a09cf3089c62b4d6f870e35ba231c463074132c6113821d1961370e6f48242902f20743cb88171b86216a401c2531e1d0936401824d103535be1c18d6e9cdb031c0c1406d80da3b9c71f4e6b91ca31824e5c5ff1396125a72dcdeb0861273e75989ce9cb3031436947cf8b2220f23c4c7f504b21f22303c60707ed1dfe3c4877f0f9d395631c85fc9303) (ReplayFast.packedGroup 6 0x1cd2138c0b112c201d403d82399bd2098a021c04304e208e412f8637016202cc78f893d0d510b0e31b89ca847309c402181ef036202c405982630d5201840618235046e280c376823900fa005c7e382c309123ffc3a142c3889e0bfc22942398d52098c11a86ed020201a40f9808b005208e479e83430f263fbc1f2882d108e31641c08e488473098c11a86ed011600a403481f30472046422782c307ca0cf417b8eaa87cb3fbc14990830f250b0e24b847b18c508e60808263046e07cc3868f4d097e12ec11c8453089e3fac2ff82f70c5611d47dc8fed1c923f3c40b427180860924142827103de097c31b82a30baa07a405880b3058609b40618da1140625d44ca845100ee01f48068ebb1bd600041f24451932a10dc06d84bb098218dc0348f81132217e45418449084a11d444f812b0f250b0e05980b10546175431b8451073e1644161900d08f90b0e15182c3005211f679e8343063a210a228c2a30baa18dc53585eb17e21ccc02b845100fa40341b683fd0152106c07f84330bb6289a228c2a30baa29ac2f58a670c6e125c2fc4271808607bc0d881e9016202cc151826319a6098c37a902b08a211f4307861f1d6209c41cd839909ba2f8a23ecfdd048d114615182c300520d0c21e88428587290c16143dd80b23c22161c08b00b21cca021c1ef1e0642343bf804303d202c405982c307ba097c70b8a2520760e6c2408c6287bb42347818043016202cc06182c300ee01f400b81b107ba32a445f43dd9c8e1222161d08d1e06010c05980b103d21dfc161825f1c2e289424d847d18c50b0e13182c3046a2e12161c34307b9010e781908d03e6399c03b807d0586097c2de85b5036207a405880b320ee36840618e171552176400b8043050205c44be844c8587399c03e8077211a01a412482631a8208d411b8a03016202cc0808dd7210a07cc22880430585399e0f98e66a11f12dc25d89faa11b3c0c354508b836240aa844c3430f69421e03f858aa10b113c654c2ff1951162e0c8858a87bb3cf41ee5083a1061f8a800c4e920010f760f983dca1070f343f9508183e63aaa83fc02914aa280a7ecc1f31d560bdc3a14fcd807e03ca75bc54311451b763b284a30eca1882030c23500c2060a20cc8b501fe22a420c84e3006a011c26386dc87c70f8c5334ce78b220e7a654cdeb1f991ece14682930f651c7604b809b19521c7254dc44f1fb2114a210c42115352b361c58acc99a3243c2df897500261e1a504ca0912e217e2518ca3109f103be79780ee92e7339c4b98cd08f473adc3d184a2a0fb150c6754be18a8613223dfc7bf17c141ee2e2883d0afd339e6738cd0a033041c1854f458dea3d141864b5388062d4a1e3c4d3078d23262fa82ca910340644404277892e2f92031c06304ee2322232c4651c5141e63248a5909823682833c041002d3fe60f48f9a9f8f3f346eb446989b60ba213bc46906d1060625b818080c3018413b8e2b1e991e467e387909db3181c21a4d5f8ab24182554c0c31abd211e7e888468d8b0ddc362421d843a086c1138b2c85870b0c7e88aa89abf357c76c89749e0707bc1554ab183e62ac26dec8eb183533ce76381e51f323f12558ce650f690e4e1c98be7071a30021c9c393072236f22edc02f002d11861d084610a220a021e3c4c7099e33ca161cab105860f1a235cf471d1a07242ed846a9aa3087c6a94ce99aa2372c10f8ce89d571f8c48b87f28397060c06181ca9c4b357c75b8d848eb706340c5875a8d331a641604b2387222e224e8c39116e90a9e29682a68f8f26744e844df89be0c323e2c0890282285211cce25089e098c11c84348ef31d6c3bc88268f5b097c22740e78f8a1eb43e380e70f650fd647e86cd07ea1aa470882a492eb2c8c4ba48a78112009c7fc446d914e11b237cc12f019d03b630f86f5048e03b437c4109821205422cdc055014d04962cd81249a5f35cc10f8d2e977f2dbc593821f16111e865ff8bbf043e2e7a3cec4ad035d11fe19b83b888fb11fc3cb87a108fa1e72532c0d51eaa419a500c1e114c921fe17c8ea2890731946068c3115ce2dec2668158830f133450040d18d86061c068447788ee120c43f4e8f84423aaa469c43711a5072e03081ca9ca709647294d8181463c0a0dfc29b1d1d027604e81be8ff70a743fd4115802204526b5c6271ad52a0e25f8a8287e712ec1f94a1d8572287249bc191126d297e31f8a5e93b7016c4ed4d5b8c6e36023f8c2251ab512063fb87f109021e1283bcf5d01ad41d67ba83409bdb0bec42e496d92da12ec74e42fb85f637b2839c7f30eaa0f2c3f64da782e205e46d3507183ea41be0d381e4a0db06c47cc81f4a0d73d741fb436f86de113a6c2c20f1b0a0832834c78505261f22833c0bb0869419605d8c6aa0c738a42274ce7881e339a06bc0d707ed0f461e887e29f273e4c0fa5061841e08340638e90a0bf068c0fa505d83621bd282dc1df03e941660138e0101a90f463aa83d10fe5415e1a19055a05e113a73cce7920a7414c6068223183939e66238e791815181e3078606a0a708841128c66a09f06bc0d9504d8356091281ac1ab03653e6e19e8f750365385e061820a917f1d0c244cc61117e305a216c969085911fe244847e96cf042c70b44d796ce135c56b4f939cba30940f2487990f23072085c32f06622d2a033c10b00cd)) (q (ReplayFast.packedGroup 6 0x1aa2415c3f7107e3c040ab4389886e0e243a1424d9e7a0932363c60f0d8d1f6e1c189448f83391c415474f8e86113c1ba451989a6146221cc7d30e9e1f0421c87da908f003c0098e0113b9207621f8e010421205e2ea8a8a887f10fc0aa4811897a12e478089ec8fcb380407941a5834a07d23dfcfc304c51eee0fa87a583b606ca3cfc53503e91e0e21081828e77204413147398392070c25e850b057a12aa39aca470bf11cce1828dfa8d3f262453a461b83ea098445245f58b763ca206ec0dd118d17766838c93043e33da2edc23f035d17662a183251c6916d63668f471e4516061998a4c8a4f06641008ee28a1b1a1c63b44c5838e24fa25acd530436369224dc20b041a0054715448f8e7241aa0dcc5050371120e75f83a688c3094c40e43f18b2226e216cc2d917f90f5e3088e2c85b30e346ed427b87ee08dc418423989260552073cf75201606ba06ec3f10f7e2fa2066c80b0f75010e11c82d901ba0dec10481e9019a097c0f780431d8a389c04a80e704f615842c084c11d7109ee3d5827b051d039e06e823905b2255424782091c4e02540c881e91dae033412f81ef0086039c1d0900312be388c1bec3430fad039e23a80951d8a13f401585cb1f761eac13d837d01ce10dc41289e281cf1d1c22487ef1356039a1bec2e90fae12dc1f48a6086f7124c2ff42d98472033402180dd0292082416c86371dae389c1d1809514110b6602180dd029208e410481ef054a07a476b8e271e720e9c1d1809509fa00ac5068f4712e237ba139d0770f5508e606e815d0413010c06e8191016212a432a416180fe3dfa066c1ef02c2033402181f3036207a40698625055a3b5c76282091d7e124c3218239017e2834736802b08c108e613186f520561d0c3a3420984c63f540698ed7055a0e9c0158f9f0dea40ac7a2874306820df20b0c0cd00fe3dfc02140cd819a03740aecf0d210103760698042819b010c013890d138a01d40f78239140502d61bd8db2808703340ae8043016a07bc0d880dd019a02d4354848908a6097c06fc6371e3e2c3c52740dd8b160c3c6e880a920d209ca05ac0cd008602d406e849310a9037602181ef0362037c06680dd086e02d41a1834105463f540f981610bea12341ca820904be243c1cf894d0b22334442585431151082621b826304121d0a0b0c2dd086e17541d190310832098c3a1820504063864424835707f5057621b8ea119ce278a06fce3701bb1e1406e81ef0f91037602181ef03d2092405a8dd9050a0b0435586950d6219cc357866906da37440f980a90f521fcc2938a3f0c6a1eec0b080df01ba0b6205ac043019a05740c888551e1a02d4248809506ca0f5c3f1415d808607bc23e81e9019a3b147ea848302ba10dc1a084371bb20a1412481f31d563f6404d873b04be243c4a68511127e07dc3e487ef0d3e1eba0aec1f31d56126c23a878503e61f240ae87f28937105c5f286e3066e28d46434483808607bc0f4847d1faa120c21b81f31d56278c04d873a890737641428dd1049207cc05487830f861e943f282c10c6a149c35786b10d56398433486730d2a058406f80dd147e0b6616c81d088fb07cc228d0830fad106675890311f450f5e1c583711701033602181b103de03342c5877f07ae0c3c6e880a904e50f5e06680431cce1aa40f7858b0efe0f5c5b381f30fb20fd62a18c6487af0db40f7858b0efe07a424185110746114c717849904be16f45128f7101ad09ce6338c6518422f84573420986021bd2066c04303d206c40f78fd512c20aac0b58095012e026c066825f04e6082476283a112be12f4711834307d20fd2104c2ab10aa09cc0668fd512c205ac124839507ae0b7c20c82ef066e3af448785cb054a07cc104826b115210ae2a187f284130a944dd8513041207dc20989e30fde186c3d74419850a0d0422487ef13561f221ebcfd512c2026c04b81f307ea3e5c25b84bf05d6003c107841b07ae22a21fac5a11faa374405484190d9a250c71b87d716be16d42de8fe48703001c4bf40cd855621547ea89610136025c0b582a51d8a07cc1318ab704e61cb446480cd0b9600b416f84531c8e2a4c1becb5f0fad033610180cd0dea1e7a139c1f31faa258404d8eaa84e3131c45b40438086064413881e9016209cc1c080b100ea01ec6f48a3d0bfd09ce05881b103de010c138807500f601fc0c8828502960a7c704823904be385c139837d14b60cf47e680c511f90df60f980a91fde0fd4215837d073d0fd607f8433003e26ac25a437d884a1132139c0b1053e064470b814b00f601fc13983f5115203fc20d85a101520bb445a84c51ea6105c81884190e1e1b8c286801d0d82304c1be8c0487eb0cdc1f2cebd206109ce0a5813300fe06444434271808607bc0f4827104e6097c0c880b107031aa470b8da1021a176483c828084fb29640868f5e84e702c403f807500f606441318de9147a188413986a90e1a23f2139c6a91f5a3d32138c1e903de010c124814b04e2097c1c082730d9a23f2139c24904e20e04058807500fe07cc13e82730bd63c24537908884fb0a940a58133016225840f9807f17ee177413e8a671c3e18644a687b514b60fd21c0c0b100f601fc0c883e507023eb46d043e59f5219221c0c0b112c2036c1528133050a07cc03f85dd04fa299c70f86191d7a253421b8fb9031a) (ReplayFast.packedGroup 6 0x5ee2a18ae082db066c014816d1eb1011e47f822f02f6226c100899909ca10644028033061e02a4178804682f708bc20c830f040206640bd82b902fe0adc47f80a913ea06cc1488961051e28cc45585431a110a4615d88ff056e098c117861d05720a445278f5b20610a46117819b0052187415c817f0c2a0adc26d89c705da17f471382a2845f05b447f41b7872a11720cdc19b036e22520cdc1b7140e226c11782910336048418790091d7e01cc462841111a106de0db822f928e111c11788d70832246410f88e8836f08040cd819905760adc0db82bd0152132c2d0826303650af60cd86a1052206dc2a5820103320af4127454b84020cb4272801f0a7e228c27b87170d0a275469d41b7836e0802265c033003e132c272832d14610a46100829109ca066c2ec8947088e08bc46b80251c9e106433e8681123223bc4748e330bce152c4c3885711cd1766148819b05720af42ec84ff0a0a07144b38325024117660cd839100460a442a6c4cb0bb10a460cd82b9057a28cc28e84d1133200940cb86811c6621cc7388ac3088e1f8c03482910a9a2782439c19b10e60e445b541b7836e2662223c44716d7106446b4b2d8bda17c42564b0f883a27aa1d9c3b307452c0e4e983b895ef156436848e38a0e39fc6fe88e28d8b1344362406d8a8602bc03646df9c661c4436f414d83260532570c33306951f1652a8a030f892196802833310c92ade1938e5e955312e449646dda04e1b72551ce430bf92a2e1cd8a368d9f0e2c5458ba288bb1174176800d001e1b3a545cb89070e30041b6802b1d822a2c6014a9f9d5607cc1e24a9d9372071a545c21f044e2f040b78bda892312447f044218282108451e4a83828e127a50fca8306e20e1c6e4836d143e0dc463d4a838716323a1f9c4c107e505d60b98174914f106445348c78c3e231a253c29d094d280601c8a0094ef15e461c4115801a0452274c4e91ad529d621b8e6294e3134471a4a6f89b62fea535c19117dd0d66008835885f7002c17d440996d61022533c4191efd29464698f48949b2e4c7fa8bc686af130c1ab89ce944f23840e348bb91762b845814885880e2bba43dcaa30fe5219657a832515d1020e2a188ae803300640418dd08fa318f46c6475f874e1f4223cc86f08f21dd443283cb10f51bbe74188130a2516a6648888518e60e0c57b8a4d18391506019801f09a21d7c19684e50d6e1bfc51386ef1be215040c585a91ecd29364428c73065a3fd2434c01d032e1ddc33e83cb10d122164428af6946b0ccc32d4885910a150c64848859922221451a83330fb128d66488a4d18f20cdc6458c1d13aa28d4266867f0e22169c0d88c56949b32441bc8c1c86ff0dfc0364a439dce38ea442caf7110a31cc648832d183a290c0908b8a9487324457b8c1d146a06c462b81eb148630d47af8e79042e09ac0274a43910a2bdc639801f0a7e14143b0488594862e2c4428c350a7e07ac2888c7d06fe140c1a48c1c948730740f98885186a00a4510839718fa140c1b68af711bf14fc45748858a0a2bdc0f9853f110a307464888af06f20db41b8838b18f231f45c5804100b600a47008016910b2bdc60e8a351921196e26685430716383c1a441b99c0e06e20d0c01d1c9e19fc38884e5110a11142728033003a393c33e8df1034219fc38886830cb613341968885008e15a431888de946b30b40bec4e502fa1d8a512c217009d282e1c58ac8899302bc528434b815e13220a7c17302d6053a179ce0b0d8200d41d5834b05e50c1e7638f99060e33ca504cdeb1db1277630c898b124d0906612824092d71adc4b586b89217051c2ff465d9dd60f5c25546278c1e185c30f882a8833281c4bd8627040206640bd861d056e034c0a3814508320ae415b828f1215189e15d8a071eca197415b82630c4e05fc069886b1eb2389c494cec1068519761008199125219747b281b2925311a40cd840b0802009c4948f55153d272e54e8d650bca35824e2cde70fed1f1e3e38eac935b115c4d6814c8df3043437c43c58fc61d541e287ec937307540d946f99e0e0a0a0bac17102ea29c205ec0bd0df126be59e821f163922060f98fb904b2216e440885a822f045c1fd49958a8632f24c4c5431ae125fe01089af20411c1e3838e7892e3008448849559f6a39e24a2c1111d2102762618535013924f62fb8efc8a1b187c30b860f0016003c286490d94ee2382463c60f046e25d245bca2d1fee0222429c0bf0b9604ec6f9468f89b624b2325c6e51d8d13e672886c2849f07d416481b2809f35645968cb3009e33f42728333099a093c0be84f6849f150c6ac41b7870a02bc429404f9ab2192c0ea8d13039a32cc2668b2d036234dc0f381e90346231c5e1804f119e19f433f8e070e2206dc259833309f216841274379899a275419083788c972cb40d88d37118e2f0c45b8cb31ab2275434186bd0c961a3a45bc8c7116e2f0a347cd4d0d1e03dc6aa468f9966356426686e51d8e0c3c19b868e918f231c0d88bdc9193164c77e48c7988a05145058f7e809f01440278d4f125e344a32cc0af1ce6196482548bf815e3ada45bc0af1659093e057824e8ec313441c183271c691a3e3b08d488cc70e5c70a4291809e1a3c3318e33124a01c4148833a916b221c5b88b5b06522dba443c88706560cb46e648879b7e0cd46dd48499376))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15d431287390a2e0f5c32e8ddf0fca389c43590708fcb189431b88e91bee2a7a28bc1ad0c6e124c2f68a8107ed06b642686371c4215d430b861f0b2240f47758593092604c409e82ad0c4a11040bc85170a260d9466e809b07a106965378575034a051c32e8139004e28f40d981a70bd202c430d41a5952229bc0d688a50aea28f43dd81f520be27840d281a70cba149c24989130b221f920d6ca6f0ae6064405888ef03d22a4c0f4807500f606442d881ad1b860f5c09a8982952718dc41e8e831dd6164c09a8872835b15d431b85b1105612ac2f681ad126d2a4653781b2950f412428e4a6f84c22a1c5488a6f11a2115a537ca3d0b7615d4537807f136e0d0c2284a6f8b6615cc2ba863703ea27d429a8a6f14952a465438a3d04c216cc2ba86250caa04b439c80bb100a41b48394a878c6e15cc2ba8a3904c216cc2ba8a8707ae05546ef86250e723ff436a4a87892617b441f8a81a0922a7a118ca9b078102de05b82308cef02dc33b4165816e059253fc5f30bde0fda43bce3710ee278a537c5ed07ed29ae5068dc28e6b18dc39a4a698eaa1f5c1e9c3d30fe525ae272896a921705144854a4f9b0e32ec10f8d32908b0aac3bf8845205a319a422c2ab0efe318a3c9c60d0c7226ea243c845090e1e4a51ec63d0ae615d451cceb30a8902d605a8a3894770cdc76d42bb866e0aea268c02309a23d021c6c09b11ba3c3205ac38d016928e66e38db683971884477403d807a06a40e54a3587162b3a519cb311fea2bf2518c0b91c99289e086829b02a1285679a81f487030e0444f4a118c321b646fb4a0784c23d2a375c6eb067d20ce55288329407134c73b819689e73bac2798aa293eb07d429a86d493c307740fa45f98bfe36442fc47c58f8a32042d4499f9c66276229cc53903e9266660585a9043e30da471cc2f18a6313c5bc88e3189914e629c906e910b16a44428af28f8b321c2d4840718fd011e02387c48843011c2104213808e084a313c0470c4d2436023890c8cbb011c32e48b7808e22da470c04711c126460238ac49057011c4154161808e0582247c047091d1b7602386dc8413011c1044273808e09ca06fc04701bd161e023858684f7011c13d4987808e4062030c04700c125ee0238cd292cf011c5dc4961808e40da4a3c0471c2d25060239046925b011c71241cb808e072a068c04701a1248e023907681af011c06b441f808e107a2adc0470ab5201e0238806923f011c8034605808e181248cc0471f81244e0238a3c91ff011c50a48fb808e29ba47cc0471f2123be0238f4c91d3011c77f40c3808e030a473c0471e2d23760238a6a91af011c71148d1808e3b3a465c0471e2123160238a8686c7011c1b148ab808e3ba243ac04710e9226e0238e089133011c51d4895808e2a4a439c047156920fe0238a809067011c51c4831808e248a402c04714051ffe023889887d3011c1f44001808e0002083c047020d1f66023883e8fab011c41847d3808e1ffa369c0470da5110602384408bd3011c2f444a3808e128a380c0470e011bb602386ec8d5b011c3564693808e1a4a33cc0470cf119be023866e88ab011c22a455d808e1572314c0470c51031602380c489eb011c27a44ab808e12aa254c04709510fde02383f68307011c0c147b583ae3eaa18ec44306391e8e0238aa08f07011c3c1474593721a2432446eb868224b236dc33707391ae610b8c428d4308942d4461d808e39b400a8fe28c2b1f4c3a287d48bb30b542dd85fe8ad3418475a454b808e08346f185d500260fdc29a8a108a3f011c15680a70bd1147647c87b48a2f011c0b981d70f45056e266815a8997003c1018dc2893b011c779445f869e127222ec40f0b51111e7ba8e19184908be1178c64856f0e5c53f422f981a2b9c4ea8ae7181a0fd45bd822f18c60e1c199854309a60aa462c86810cfe38cc38888fb0ec615a462d84b31842145c15b85e5066e1a3c2d4422f95ce30341178b7b07eb28d47709020845f150c1fa844718ba0aa462c822f005229fa223c54315ce303420cc50306e222ba1facc0d055231641b683950736317433d8b7a85e3168c2d442a985522b9a15ec38305790aa61548c0c857b150c64242b798c206c462385430b4d0aa6268896f0d061af41c18ab6845f08bc1b6838b06e20e0c1c38b7b18ba3164631845d138e2b9c62f85a9099e0adc6108c650a860ccc272858109ee07343878511055230c215bc047045e0e0c62c837118ba0db41c38c6307162dec4e3805b005241fc6f48deb007a2644354422f981a08bc18780a9056e31644de86b90db631942a183de856f08bc5738c0d003a0c3c0548c650a86342455f8c2118b60cdc53481b1188d08be57383f503e61f641998c648087011c0214201808e289a0cdc221042a30220bfc02b004e0e9a0bdc83320cd05b6776833c808f011c503400980a2140c0044047808e066c0b684db125a08ba0b6c17b02da234456189d50cfe1c44375820082db05ec0bf816d056e232c00e851d032e05fc023819b05ce1a0471986830cca066c1b6851f0bca2aec1cd839512263da454842b782f60adc44a897b12810ade19982b685770ba425d8f568573117c43342b782f60adc100829189ca061a0ccc67f0e22150c2b4417b82f6106448f417b91ba267c4cc82011136006c0bd416d9a6205b20bfc4cd1ef9) (ReplayFast.packedGroup 6 0x159c1d38be5053a0a140fb873f03cb1f0c34c8228824b08344b1829d1ec61564107812504d607942f985f7002a09942da86cd1bca15f440884db1d86238a106c963053a3d8c2ac820f024a09ac0f2801504ca17dc2da86cd1bca17bc3ec81e111c507964b1829d1ec617cc2ac88010aea16c42a581b2824b156450788a1100a00da089c42311f1027601b85f70ab2136c04e8211041a222c00780150afa37d40a683a2813b136c2ac809d1d66136c089409d813a003c13584db0bde049453f8df502ae144c1a99072824b156414e84db0f3d02762ac84db0be628e42ac829d09b61e7c2fb8559041e136c2f985ef0d0e204455740378be617bc053855903ca0a74515820f0032417c0fa8125006e136c04e8fae806f029c0f28a2b053a1564107801920be09ac0fa8f99011217dc1ce805b12a20d0c2ac820f114217dc2f981b3067a250458780d9124d00662ac80a703ca28ac107868b01120a741358069114217dc2f985ef050a159c29f8a3d19ba29fc29185311d6614bc26d8dd5073a016c6ff801901b2384420a8037067a2c3c1a14037845a0db40fb8895113e1f1c21b881b006e08a434e86730cd628fa01bc7410f2a1e3c3c590250dae1bfc01b8c6883cb15640538a2b042105362f985ef0d0e412477240a78ab203cc0a682a10be617dc14f888b0422083400a801301d2029c0f288cb034a29fc11f8cdd205208e20f2c14d053e029c2ac8211002a17dc44585f301e6079411cc81106d507960a682a1053e21342ac85f7087e05ac4458211002a029c0f08e8d041a29fc11f81e503ea17cc39241e18ab2279c49384db0e09029e0a68559053e084410680e9002600542fb85f30bde0a84053823704f6123c0d288cb03c227d483684db074a1da20f0c5591d6614bc26d83a7153d06960ef81e120b5029e2ac814d053e083410880e9002600542f982a1034a232c11c8a7f048a077482d8725014d08e60a6829f0ab2084400a820d01d2069446581bb1c0217dc5f184db073906ee0eb81c2834b05342ac85f701e63bbc0a6829f0bee0a840798559041a0844074800f0e1a15f46fa80c9103e12420a6c0f30ab2053426d81bb109a1c34108820d01d208e40d2836909261e24248c7c10e9e16747f38a9e86d312e44e0801501d20da40aa839d1c010da61b484931dd60f5c122812720bd0d9621b8cd6834b06ec42683650bda292c30681a50c32053411c84b9024e12421b2c14d037608e442684b906ca0f5c72a81551496124622b86d486cb06ec2ac820d046e124c2f883f706ca0f4211cc559041a064c31d825b05a9078629780a68377053425c85590baa07840dd819303ce096c49641bb83c23bc407982630b5a128c0dd862500b2124411c8e191bf6114c2e4c2f7153d16b60f080f3029a098c11b84db0b9216b430d45c98baa39542e4849306c9186e3ad8823104e3d3c41445ad81e61d0c227875b0492159c4fc86af0e561fd479e83431fa23cfc41c44a3894603cc0a684db153614de79e837c8a1310dc3818e46892317542488e5503e9128e0f080f3029a098c11a82031de2175426d8e191bf6114c17b82ff002e1ed42518655123e0e9c72a876889473bc40a684db097200b4324808103d61da20f0c5d51de2053425c81e1114a26e40d981f50c92423c31c8239047e0fdc1b2c52f153d07863128a9c834b205c4268154829b03cc794412f81622372079c5730aea05342fb80f3025e14d42d681a50a123acc30d819106ca06b429b887513ba249c39684fd12bd06960a6829f025e06942f785730aea078429689ce83c305342ba8573025e14d407981e10bee186c0c886dd0686128a36ec5750ae604bc29a814d0c3603cc2fb885507463b022d6c5750ae604bc30f81e120f5128e1d28ab086cb3c3404641bd9bea003c4f5412f829a17bc0de813b025e0ab431b8a7f0d0e0a7c2ba83650b22110481e81790a26075c2514365829a0a842f785f703c203cc53f81bd027604bc31b85911d2a337434385ad0dba18941b283a7068211a236ec0010f0d16b6097813b0b22162c1d880011131162e3718a14837b07840a685ef107e18dc53f8cdd0d0e16444f182a11912150c2d68c5081e7053431b85ef0aea15cc0de8535147a078441f81e90d0e29fc2c8903d026604fc0a285f7036626e43d288310a26232c0798dcf0686211c1a98950837b0534099813f0bde18dc0de883f0d0e21cc0d941bd829a0a842b98575037a078403d807f0aea0bb41a18a8683c305342f7829f0ae615d431b85bb0b621f6476885350c3607840c8807b00ea02c409988ef090706cc6e1887283c305342f787d90b763b442fb861b032206b40f09049153e120c27e89dd074507862dd814d0bde1f64768861b0bee21520d6c00d11b506960ec8f70829b15cc2ba8637034a1754778814d0b7616c44158fdf0a6a3d742f5861b0c4a064436e414d8c6e069440b84931de23cbc2ea814d00b205047ae883f07ee1a1c0d9858f1e0e078450e414d834a3cbc77885d5029a37943128f5d155505360d28573021a17542ba814d140a06b441f85178a6a06f675981f4835b06940868a050c6e3bc42ba883d102640f40de85450c35069653781ad034a1f3c41e859312c6278c73541a594de18dc2ba8573114a06940d681550bda20ac29a8eb30b1607d20d6c1ad034a29bc45286371c42)) (q (ReplayFast.packedGroup 6 0x198a210c01b098e0ccc45f43bd89ca1d8c76a89d8874b360c59b8341068606cc65c81e900823dd41fa8bcd016602c41d28d790106346402c83dd03861c241204373935e2bf2171c02520710b2e069822e842702fc7984209861e082422a88ec84130c3c28e414180ea37a446541358b7a0b2a02bc0291bea015a045c3f704de1c0202bc0290116015c09c86550bd202ec05888a680af022c02b89b70976011c014813502820fec00a8013126e021a0a0c057136e12e470f8ed3008e022c09a8a4b08fe12ec01480071496225c73c86a9039602cc510876919ba02e421a87ad1b0904d60458057136e12e470f8ed300521a640bc847f153d022e02b80070112263454f404780ae125c02b8e1b0972387c25b8e1d005237d400381470282052c24a8d3d1e3e011c1db81790ed201d46f5844f1ab6175447786a880af00a400380571bea386c70e84b90116051c0a08135029611b4058807505c620142108deb089e084c03a8367077a08244d8421386e6084c354446d80ae00a42368179008d157e169864288db0adc02b808b1c3a1084769847f08da392a045c0890052015c52a80570052298c05980b11c3a1e0c0458831002e016c484408b805237d4185405780ae001c4db84bb01160adc3538ec908db02e43b4408b821e02c405980750f06262c74f846c80af00a4044808b1f0226d405880b300ae11c46ee855f0f051a76751846c8d33226c09f88fe88ab14bc05c84548cd7089c2d4446b80ca11ac722430b808606ca003c3371da60b9417380071aee12dc005830b083a19ac34c8b9d160e33941c580af0a8620bc0f9875c8d331a6434e8ad50cb74084770865a8d3b0fd45c1469997f200145b4466b866e001c173800b05ca12dc185841d1aee320c1998aee8c3708945124615836607a46128427088d16d67d082628afb11143bd42b780520ada18bc3171c75141e283857d1891141e16b8c5518920e0c1928c0b137a1afc3428506857b0c9415e45ad9c0631aa2becae518aa150c60583f516f20de462581b3074a1064626454b84d62662283cc0b12de312222bc1e70f3908460c98a2681d309ac22b8059187e13040dd8211114223bc00780e9100a28a2041c50706e2020a29ec0d30b51145e2b885a889db29fc5be44a381a61aa2248c5b314fe15cc2ba853488df008c00f8025159510fe56e86a115c910f643d87d68873009c2549066874b0e5c014805b008213c44da8087025e3bdc059871d03d2294a002c0af09a6233c3268683000a2972120ce29061a13b412043698296052454b4307860e03cc12488c9114a200a183c249114a1e22171c13500f601d46f4880484f717b42f883f6848b16ec021423986b6144a11bcead15321b3206cc46f01b212942eb42299d8200ac2ac8df309261b42107c0111ad90796040807903c908363ce81b283db0cfc26d86ea807300e42cd41e58996005a0f0c3f70bae23a20eec01d15d105b6297835105c61074449414d815e2f3a092c77f01933cec147403d807200f2061c293045d02d67e78796813b07bc01b8559016a098c11a809d016602c406188ef0c423754063d069045d02760f480c70a2202741d08bdf0fc5031e01b80c90ab2213410880c7140a04163c287b3045d03262ea8ec5050102d601b85590b6618dc12f80b4813b00dc2ac8f2b0c6e16cc04e80b5841e418400a8922813b097c7954037824a00dc1a18037024a156445085f709b602742be80b5141e083c36685b50e46003c00a80131bea20141d181e114fe40f42c78859068102d62ac80c90af900de2ac8125006e15d405a80c98b26097c83d40b5806e15d407985f70bde04942ac85f31bca283c10786cd0b6a1c8c0078013130e0bac05a878516c2185205ac0370aea17dc2ac820f001e0bac3668de511a500de0928559006e258c14e8e470afa098c7e44037806e29fc11b823f036500de05a809d006e029c0a681250ab222842fb8ead01b205b4108801503c20e94064810482db09ac14e816d03ea0c1c21e80d316c210e20b6c52f074e0f1205ac0b5029a04942fb81ef087a1564450857d09b61acc40d87c1046a201416c875e816b053409285f7087a15647e28705075e136c79e839d016a20b20a6c1250bee17cc2f785590b3a38644ce8a7f01961c34083881107f635d41d7814d03e607a429e414d8b3a29fc092899d1c321c342fb855901960fec6ba83af0bde17cc44a80111f6615f426d8037074d04960a684530ab208342f985f7029a08a409285ef089a167453f85350e0a03c40f985bb12021ccc35284ad019608e41fd414d841a04942ac88a1029a201411e82350365053610685f703e604942ac88a103ba2134108888b1572003c00a8013029a05b40f285f70be6113c408859d12d229fa0f2c1ed054505362fb85f30bde1a1c824814d155a0e8c6fa41dd841a3f542f985f703e604942f781e50d0e16ec824890103ba12b404683a3153d07962ac85f7053e0a746ec828503ee159c0b68337074e2f9440f81e4847302346ba42298aea114a106c125041a08a42fb80a70546027401b83a7047207c412b8f2c8473079c2f985ef0ab215d434381f10e0a0b3430e42298bee029c106888b109a027401b82a3074e0b2423d8c52841b083414e809d0bee00dc5f283a7024a17cc2f78559103e15d428b8686841b02742fb8037014e) (ReplayFast.packedGroup 6 0x149446887448a1326c4821855a86cb41141dd864a830f139419a8186846f0e2c1c38bce8447105c49a403d8d4a00f40d941cb839639e41568625005628345ee41cb844607bc2e280d303261ce45ee884106ca1f1c2b18ead111e08dc28484291402072a39cc7390d9a2f7239cc7e9022e08844b942239012088c39c40d783b2035a3dac5a9044e2b723d9c02b09fa24523d6c4c10aaa15644fb40878052021a3d2d0490955063e0c787548f473bb42aa85590aa615ec6788e7b04c51e7e76c844e8ef71dec12b85068f2f00844bb4763a09229fa226c44d06e90d2e64e8b0919d60d2c676475d8066056a1c2c327070916f60758a668abf16f42af470192d6397a37dc2d103291bce8018ff48ddb404c2ea877e8c2b0a6411743bf8c6e22b20e0cf050a3901960e0834080bb017403283be8b7f1904392436b943214f218ac63f06d50c4e18a831316550c5618a832d1a9516361cb83b686070c0c5dd425581d63aa2094c63304aa04a22b2cad916163efc58b418d831a1bcc4c944c98b1a15920cec0331df606721c2c3850991045e4668d8e818b060c06281168b5b0b7c1f984128a631d0c1ba445f87062b4a112c45f1d4508664cc85a9044a086223cc75d10f90dae81e85c686b303cc31b84931d6216fa17ec33705ba3c2c261424180521e0c52b828283db016424741c180ae0cf20d2cfeb029627b204ac34306820b7416f804109e2025403b839720ce07a405880b3018a06bc22382071ea102561a084f100820d0c16f82dd1faa07a40d781a504821854612844702f61bec7f085ad012a07041ac41a59d8a3f54020809b08be13041038c6b002a38e410289f110b904b63f3879e81d70bf413082fd0272009c2f4812d01e6129405880eb1eaa035441281a506d6029472e81ed12a10dae09c80270bd202c40d281f4825b010c07582fd004e3d540a281390bd206947cf8147025a242c75e898b06d6029452c906c85fb0bf41f8c0271ea90bf60138f9f01d605140a382fd0c4a098c1b283f11dd610be0d88cf085fb07bc07580271f3e069431282fd0e8605140a383f10c761d1c1eb88fb068629a21f8c57b0e8d0bf60a28139004e17a40a38915085e3bac2bd80b103ce147c17b8e470e8d06960f88139004e17a406a853119ba21ac0d885b481d704e401380eb034a07cc22785bd11e23b2c82c80790a3d0696075844f034a02c40d280270e01069607581a520b227342dd890b004e05140a384c111ae12e42dd8f9f089a1b6c34c836a834b03ac82c85bb1216009c7cf8145028e069417e82b7066e0b744b687970d4e0dae23c879885fb16ec26e80270272297c0fa85e9014a41ca0d2c44d01d706940758654834b009c7aa812d100a009c09c86ed034a0fc42298f9f2116079c28f833d056e122a0d2c12d100a229c09c86ed028a051c21181a505a61d8c22983370db60bdc17e88c506d6256c710873109b91d8e13081a5804e04b44028f9f028a04e400086a50dda060c84581a508921d8c3d1886b03e91e8e7cc81eb12a11d8e0ed88f2881310243b1479f96ae2b62362cd9319fe0a4459f4267980e08bc6048c1304ce1b123cbc96d19611e564e28a191b9515061c885408dff0c941c186fe8f1714445f947879d420dd222dc45b17d91db614280c88ec3034c117874d05270a4c3c247418c3622ca384c7091e01011e1cd80468daf097c464460589a638ea2cac58f0b8d018e4628062878b12dc1e24359801a0d621f9c59507e506ee02e81ba841f002c10741dd804a0772265c015099516be26d85ae82eb059c0ba42fb80260bea298c1f30a610c6e18d88688ba304fc4c8427786da09da068c70b01a1152e0058ca8885b187c21642bf857e27e225fcaeb0c090bce18d82f288c3186c697441f803e1d821e2c4bf10fd0e0620f87a2847f152c73c408b92ea08fc045421984323022181c2c905cf286c30d8741174907260ec81c90ba20fda139c76d103903662478272801f003c1738057000e11241818ec507020f143718fd31e1a187c30889b109b637d40de800d11d2412424f80d8878b07cc28382530dad0e0602b8fd500563b041588f9f055a1c0425b83e1013206bc185430387a223c41e242e7801e0d0474181b300820b9c230863f0942115a173c5c51d82141a172c1e7035d003e3c383e71362001c17282e70976003c41683810c7a0c0c28e4381a0860fe41c043038dc60c0a3c3c3e70b89115e22b81b28f0701647d745f589b617d23b4c99f0d010aa611082a88a4f149c77e476396aa2d4c5ad475f8b1e2cb477e475d890a3a4a3a0c21917211cfe16e83388e733e0c1ba473380820c22396c3b50d5a12ac2bf472b88de2574580801b172d1c2606980f30d111c0e25b84bf0b1e41ea380c0d3032217a22fcc5f905550fae26d85591d6507fe00680110c4a07fa1d2c3a5149d058602c83eb02c2260236ec9570a0d0c261848449061905ee54c817b0c051b5e0f78fb88a6314c42978cce8dab33747c646a7876e2c0c05f8eae8d4b3aa402c812d0272283400b8a5903ae12a234cc3530e5d1a5e7438dac8013006c26380088cef19dc34b81d08cc70b244dd4643a0da3e4a236c45308ab391c1ba443581a6141a20cc0d30f12141a1d2c2490c362272111c2230b510dd659b8d830a86405465c83f5179a0dd420c8d7886eb1f7c1ba82b7074a))) (q (q (ReplayFast.packedGroup 6 0x3b04263836d020e150c34086df0cfd041e01789c708d2136c6e780270dd60c6c07689d500a503b65a38b4907fe2d1200cc0ed003218e40f980890d160e6c08387250172225444f87d6820f00640f980ed01120e6c34586390e4a049c556810701da07cc00c808907360d0a083c0ed020e07c420c410781da07cc00c8089089e0e6c52d86391d961a2c392859b0df6060c08080ed003211d403481f10f0a1fd409487c881db006431c81f30926052c0f580ed020e1c9445b81c100ae2a9a0e0c0190296041c69e8342820f006424981c081db28f47f9401980320f5c0934019946217bc31c801903e60224076831703e628b40f58107105e1c941a185d1084a0c3218bc63900ca20ba076c0190c1628c200cc0ed062e006409343138626351c6a183211641006631c872503e6105c1eb80190a5a18643eb81f303e20c7c34582a31206090444f431f810204fc0998edb07d2227a18bc63903d607cc66e80b9024e28c40f885fd1ec2006418b8079010204fc0998482862f24fc15181710482090c7cd40ed862e18e40f982f30172049c51881f1036217f400c82630dea03b449c4317947a02e4818430188a60c02182c39d1f2a0e9a179c1f30c720bca0e9c4cd13aa0a4433f81d30e22138427b42f38e4a0f22174c511127d0a7e797829f014e17fa161c54309f6131c49d42bb832201fc76b8ec507d109c60c28784841f12a47984147861e227c18281470b26083c0d98ec7071a034c4324147861e114c79e41418a861bfa054cdf90fb1010602084f10611021603d814080a7014c6638aff066202140548469045d02a60178053198e08bc17980851aee150c054808500a62bfc1cd8395172a2d3c661842107b2324c2338cc0815302140298cc7015208bc0158d7705d2030423484bb07f2109c1798905158102a61178cc1005e02a46648053198e021423482708153014c6638aff063e06dc66180a907362e545a7854307b102a60428d77045d02160298cc715fe021407b8cb4810b00bc0548b9515fe108404240a9805e014c66385430152271c1cd822f028e1f0c7f982c314d902a657f8053198e00bc2a184c7061e33241c380a907be1b8438a85a7196a16f411740a980a60d040148cc70152332415d83171b9e08bc18d83ff19890c6e2ab87c6862f014c66382f384e2332215dc053198e136c138c40d199902a60548053138e0e6c410822f028e1f0c7f982c31e5902160d88c9280a708bc0298b9500ae0e6c664839706da00a457f802f010a0aec51d8cc5080e3332042c5430666330c6608a170c9e153a029c22f005e2bfc2108c930a860ccc0348b4f010a014c1ca8cc307b2330419b821306c9014e015802f15fe0ccc664827100a6330451d83370bfe121a029c069005e2bfc2a184c7169e014a138c069010a0e8c0178aff0842324c2a184c706da006c08d892f062e328a042c00700d22bfc5a7802f1982006c138405380361a8a017c84700a606cc41e802f05e60214075822e85e7332c2698053169600740cb86811c66341441e8d9b143e38fc2b5831b1b2e0bcc19b868f008e1a5a179ca1f1996134c0298b4b003a065c3408e331b3638fc33e8e0b1a0a00bc5b38777079608bc40a881d1a41014e029830f14c241141d48b671262367c017883d0412332c2698b4b003a065c33e8e0b108e011c1cb8da91f7a366a029c83d1696193401484f9005e014c02c81b11442075429085e5073607d410881c280a7332c2698b4b003a065c33e864d107a34847058b4b0362358c37e8d9b143e014c40a82f30756365c19b80f71b491bf601782b68c9b332c0028bda89f320f45a581eb09f2140c2828d9b0a22348227cc02f0616237c665430b8d9e0adc50f402f999621545ed80b3016208bc25484d3107a2d2c00e885517b600a405481970d0238cc185864d005e13e400b430b907a00a4187830b09ce3b6c1cb8da91b5a1bf46cd485580d2211e338822e907b2d2c6c9832707063fd466543ab87520eac8228d968ce3332c2698bdb071619c46908159169519c65ed838b1996408434186bd09a620f40d98671169600141878b6700e6084c6d6821f1a7d20f666584d317b6008481089e9125e366a338cd93156e2d2a2f2cccb036638344978a1f097213fc2698b4b003a065c50186830bc61af455b8d930ce236a42f2855b1b591a9601386a4907325540cd482f8e4a1472415c1f30d963db448e482792de1a047198ff50c0a3fc2238c4711d921a2a40ecea901d606ca01ec13900791e3e2888ff08ed729c4372c4b313f919de26d802b0b76189c532844e856b0ad433b451f8c4a147a33ac6e518490ff62278530837718940dd419b845e066c28343698b6616e426d827b0d5a1a2425284c28617015c5b3427990f2305a07ccc150cd608bc60a86a10b9a403c164828507fa23f423a867506160a240ee8279049e14fc1998a491a12062c070822d015e098c07c8a9706d204ac31e886b0cd21a2c39286af155a0b043c7445d95d21174578402380461daa40dccb706560dca40bc00b0179204e12f904c90231dfc086828e8fd3010c131809d20b91f9e486848e8fcb0fec3e247df8b72127231ac6351fa21f3228cc4c71c1e14623e3c0c11ef20fe23e1c39b150506ee504844e80c30b2405f8fa504d604ec0dd8061041505be015816e8e7321ac1f58f868ab7) (ReplayFast.packedGroup 6 0x10c29b839b02c616e4117877f0dda17f20b1c00f0362003c0218537028f01ec1cd807700fa1e8a03fc07f001d0416533807a816b0b24007407b801e02d4164807b055502d603d831a813710dc191837c80f73b14007804303de06c404e809b00f63a6c80982630dea07cc3f98ea1089e3d0a03dc09b03de37640078043013a159c0d881e91d8a3f5412481f3050a17dc17482630746091c37a85830c3e25347dc80b510b624ac38f8fdb00f61d9a04dc00f008602740f781e91d8a18dc2ba85b30ae6026c2fb8a7f05d224fc247850b0746003480f8df50129026e0078043013a07bc7628e9b20260b2a04ac89f067a1f5a042c3cd0fad01fe02c848f0476201203ac00f00fe124c37b8dc508d2010a007c1f3001e0db4228800f06da0214032807503de025417b844f011501ee1e1886080eb0214007836d00ca026c0c8807b00ea07a40d980b11eea0fb4833409b801e0db4042809b0052015c542409b810a003c1b68a631baa01940f481b31eea164c2788f8106860c2404d8105101a2322082c085001e0db45318dd503de040e15581bc813706cc007836d03de12e4260835f0a663d440f08527093e16dc4224085810a003400a85cb0322003c1b681f301360e1c5e582370fe6407448b409b810a0034007836d012a026c6fa831e8137021400680150b96064404a800f06da2f7c80e8be4810b025404281e9001e0db404d8f0d1e120f14081810517ca0c7c26d865d04aa1e12082c09b078a003c1b68497142204142998238820b356c24f410383d2026c7848f0d1d8a003c1b681ef03e60e1c5e582370fe618d43c286d908ea0a043e487b90716040a045c7890a610216042808b012a3c340f78418812b003c1b68a9e811707a47628fd5001e0db40f781b301160f847ba8341012a08dc55c8105028e0ea43b18320812b06cc0f48fd501160f847ba8341012a058c2fb821882c7003c1b681070431022e0458147006e1cd20a3cec51572003c1b68479025104167628ab903de16c475882aa811706cc0f481050c6e1d7c49e85f711ea06bc30f801301150416007836d02ba127a04acfd5001e0db47fc8bdf17ca0d0c19e8593127a112438e8806810b003c042885300563afc5f24085820a3f54007836d03de090c1f08597028e02546358881010a3d441ad82b104ed051e7ea810507c238a40f787890e9d04160f48ec51faa003c1b681b31f3600ac17684b7035e19bc3854095801e0db41588f7a801f07bc007878905d5003e17581ef1006003c0b182eb060e06440a385930a5207bc082838d054a0254265836482c7003c6d583e103de041415580370dad051e00781ef020a3b5c2c982ab0ec62322007c10502c607bc1a68593001e051c81a834303660cf4399808505561d8c36b408581360214786414782c60d34007814710590d3617581ef103d058e0f7816305d504161b3810503de0bac1a690871dae0e343c480959b56164c40983e11202084c19e873301290d36082819103de0bac40f83210b26026c786852907da3942082c34d06ce0c6c17581ef0f1207bc2c986d70a5215d40699035106612ac3d28aad0a160c8416f894502090d361b3831b03de0bac1c687890136164c31b85c110e215d41a687a486370c6c165438d83e63bd21c3c1ef0f110d9e0f7880305d50c6e0f7877e825f0bfc09742eb870e0eac1c3836700520c6c3e082ea86370d9c1c3831b03de003c0588e2709ce00a476d83a8870f0d9c1c380b1071a003c713843487531cd4155431b86ce0ea400783cb061e0c6c03f843487970d9c1d483ab09ce1a3c39a89cb0fed0eae0f9843d1e1a10d21d4c38d08a611541c6c3670f0e0e1c05880b300ae01fc4b38506870f0c3c18d436783e632bc3f989951fea26221b2c6571eee005a1a3c29b1bc223da190c1f304a63ee218fc5c513620cdc371431d863a113218dc1f30fe626542a18bd1000a2cea0dec77f045d041e18f849f07ce0c6c22481bd0b6e0c7c7b78495064237d4006805709b6001c760857f094a1ab43b89017020e3c34441838b0d9e14545058b7f06f22dca18dc31f09b615dc2aa8b7d0af214944e18df5001a002c02b80071d823dac1b38f350636254c831904e86371d9418d431f863e0c862bd85bb001d0c7e6fa800d00ae136c00383e71d8204a423c814f12ca0c6c22481bd08ee043c1a3869c8637136c4e185250f3d095612a8485001d095624f800f1d8204a61c58b86820f18f4799403d86523fd2012caff007a2b440108025063600bc266810713d207ac2888b42807b009401e831f04aa08ba01ec31f005e00940948543036626e44978b430a060dc41a48ad100521e0c13e803d045d0c7e0f9831b885600ba094cb3f07061bca012c02f162604a459f9003004a150c282838314e104a65898505063604a401784cd0a86146c3908685020e284c0148b41045e28ec076412982522d3218dc36d070e0e2c1b88b4915a22d0c0db89c700ae2d145a68403168d0c5e01281c187061532094c21f045e084c58f4107899a27544678ad081db16f409485e3138e11a4017805309b6373c01586eb06360704076810701ee3662083c02f09b6271c6e7802b08d21bac18d80530252178c0e080ed0a86131c0418745020e347c33f87110b4d07065978d5d01061d1468a4129805e136c4e38dcf005611a4375831b01da)) (q (ReplayFast.packedGroup 6 0xdce6ce837285d70bac044417b8b3a05ea1b7c4c10d310d7e47383a286bb0a5402142c58c1e1c92123c1b303ce41d2118c1af102e1a4a0e4c61b10361d020e1c6a1182d06de0e481c2829f029c797414d8aaa26ca08ac11503e2266c35a411581160c3c0d98343067a296c3b781b303e202e40f5811502e60eac01c805f08e6053208ac80f03d606cc05c8115125e392c0a681630a0d05363f083a1145e125403a814d1671045608d81151ef6293454f8a33015e01bc1d3891f1815045611b88cb1ade3cec14787b6811704540a782c50b7e23c40454115829e0b144788743029e0d0c2978127046204547358af70911045629782fb0462049c66e814f0b7e0d0c0d888f104c606dc0f5834105f20b142a282a504ca091c10182351f4e081408a857b1d5a286426b8bff1d0a34a208ac2ab002e274c473835f022a130c1ae84db0f29091e2978793048e144463a41b7911a00a404382b705da005c678839b1bee080c7378a4a829f0dbc0a78cdd11e214bc19b8893036e0f021b7c8f106dd053e47883d106de08c419b872711260adc0a743d191e214bc09385bf0d6908c631287250c82183c478852f0f120f44015823107a200ac1a143d18a5e0bec39286410c1e23c450680171eaa02ec7f383c10e860dd42178262879f239c0c18e5709310e061c5845e85530db412a400784123b0415480070cb6001457a400780ae0aa40038ec11ba22dfc4588b888553015c7608b731d820aa40578adc85530e2c03a41ed98de3064154850683d30f5c27941dd85c6077460741359ec63cf43c082ca8203086c61d406580aa06c4044814b00ca0a7c16481011d5501fe0798f0080cb019402a813500aa0e1c1648089029604fc755853b057602941dd838108d50196032834300aa0b24014814705763aaa032c45100ab00640f482c90172337402a863d10d620bc39281ed0a5a26ec0328aad06121ce202ac0b90112052c09f8019059203ac03f83cf00ae00a4043814700aa0f4437c82a487a300a415b83c9020a26dc25d87e4879f00641e783430af602240a580eb153623f21e7c08901d61f5c28e852f111a021c432407f80fe0d4e3eb824183ea1f8a03fc1e903d609041a98055010e01fa120c2c900320a9405c8089027e07ac465897b01e226ec02c83dd010e166428e400f801e090214fc00f053d0c2e007830a879b003c35243cb801e14e21e4c00f08e10f16007881c8787003c28f418f801e063a1d6c00f0ef5021e00780868757003c81f43a9801e1bea1c6c00f0ec10e1e00789f286fb003c3c142b7801e0ada104c00f04110d9e007857c86cb003c3214353801e166a01cc00f0071029e00780a6869b003c4f04345801e4102191c00f14d10c86007861c863f003c545431b801e417a176c00f1f5d093e007824e85d7003c2e842bf801e1eea139c00f04e50aee007906c8563003c3ad40d1801e034213bc00f0ef1095600783d0848b003c500423b801e1dd211cc00f0ee508de0078e3c83eb003c1e741f3801e28aa0f7c00f1ce907a60078a2c83c3003c34541bd801e21ba0cac00f0c4506460078a9482eb003c3654163801e15220aec00f0791051e0078a20825f003c3e94123801e41ca088c00f134104160078e008203003c81440e3801e28da05ac00f1e2902ce00785208113003c04440b1801e07d204ec00f0329026e00787548133003c3a64097801e1d5a042c00f0e9501f6007875880f7003c3a44077801e1d4a03ac00f0ea1010e3be800f801e01d404281f30fe5003e03a836d00ee0574007807506da0272007c00f016a01ec03a836d02ba01da007c1ef001e01f4021807506da01dc30580650a6e04bc227407b80ea0db400780430c1601ec227853680fb01d41b68077001e3b14502804300f6113c4944075801e01f404b824500fa025c007807701363b5c71380990a6e01d4021800f03e616e426d849c813701f423e409780ee0644229809715623b4c29b40979c8e114c3eb800f00ee2d7c15d807516fa010a03ec07d001e010c04b85bb0136136c1a1409780ee07bc00780431c4e025c76b807b0302265a04dc00f008601dc71380991dae07cc07987de80fb01dc00781f300fa02c402181e901e616ec2dc809b093902c603e80770322399404ec00f0086182c2dd853680fb07bc03e80770322003c73280430c1601fe40c806480fb003c0f98fb910b6394c428804300f7003c3f4857a80ef01dc007804300f6182c29b8073012a16ec2e4844e80ef003c021814700f607bc03b81b1054601fc80d8f6302e2098c05982ab0ae602c453f809d0bee07a41f18a7d0e4601f429b8edb061e04046ec8285020a01a412480e30f220b043588673024626ac3cd40e3801e2bcc6148c8d0522306203fc00f00f6051c0f780430b66098c2ce807701620a8c03e81110f7e01fc546844f0137136c29b407f85de003c03d861f028e07a403b8175008607bc15585ef0a2626d404d8353068a16cc131859d0b0637642b3824903e601fc15f8f730d621ff41d6886c80ff003c0218567049207cc41488231fa2038a03bc1e9001e010c0a3807b03de0aac2f9809d00ee01f449f8805098a07b403f8deb097a1304468859e828f04140f7816300f602c4059800f008606c40a380950b7601dc03e844f00e6108c2a58dd71ec5051e00780430b76051a0b1c07b001e) (ReplayFast.packedGroup 6 0x14fc0378397186614141a48b8880df35f4022836d0a7e30cc30287210d0a25bc638405198f601bc6e4804506da14fc0a481f100a22fcc1a484ff0a0a349c361889080df31ec0f88475008a0e8c028c0191069012e022836d0a7e01dc025839700a22d9403780eb18f501be670837d1172349a028c04b03aa140c022804b03e200641b6853f00a200bc4578af501d61dfa028c045009607c40f5801906da14fc2de80511cde0994619868d0c0901462de80b919ba006432485eb030a0624454404b80a201141d1809901220144022836d0a7e07ac28881b1036e02bc03d84d320420d244bf815900de19f42598501009a012c6958cf5023e37c415a80e11e490266022836d032902465d18b0d00a201141b6853f03d60e8c0d885111942329c01986591ce60cc43338ceb0e4238ec25883c70bc61cc2028c077049201141b6853f07360e540d881f101222e8c6708ca1161a00cc02880af00363da41bf80990cbe198433384af1be2191432387211e4a412c25880e5066218bc15c409180ee01141ca839b01ce2b6c0488b6481cf134c03b804503d60e541cd836d0a7e06544578091015e056427f897f02ee349a03bc1d301ce203c00c804506da14fc2de81db1fea25bc18786811c6638fc0f486c90e6201da0f4c3991aad076e07381d58b7a306a0e9c0e70b7a31c2073c04501ce0e820dbc04506da14fc7df8b1881cf01141b681b103d6203c2888195036e074c1878ff506860cf458680e71941074e0f58511008a0db40ca81b70fae29040ddc53f008a0db441341b7808a0db429f8d231f7e33520cac1eb0301062641f8524830b36bc27a8fa680d7006c0354045818601120c0c53f15b62e8c45785050a061e2c5db4075811a1dfa022c7d7030206142218b6d008a01d20c2c1810fae0c2c79e418184121f5a0afc1f50fad04d66b88cbd02422f42079c125005d039e19b838519a9033607380f3087a3aac06986250e12033419e895f004e04e40d983c303b610e2066c7090c4a10dc07984db00563cc41098a3b09fa189c05d81bb1412090c02e85b7037a15fc45581e704ee0a5431780cc81e73aac07380d30e6203ac37b802b147619da073c43d1d560d0c1a08f3101a618941568709017616b418684a506b2060206fc0d302760f0a02fc05f0755025e30386028123134c3cb40218a0e039c0798afd01222cc459d854301be2ce404b8161159e008432d8d69061e11a459e40fb898e1da40cb40f381e62b3c36e80e681e72bf45888505012e2cec2a1834881cf00940488b310a0e00ac7cf80e681bf141c06f8ebf0049037e0488b3101be08a4073cb1d04362bf206fc50701222cc40158f9f06e5025e0488b3106e228d415b8b3281230b5c0488afd05ae2cc406f80971671037e202850707e22cd204bcb3b1662141c088905100b2345c18b409196622b3c57e8caf0241021610b831280ef15ec36a87d705e615ec398863d0e4a21ac79e866d1c0a110c5af40438b421f247508249023615bc29e85a10af618e40f5807700861c9429f827101a618cc4c98293031216ac35786ab045e1a6c34a85f7054600dc11583e30fd61e9c04881d301f501de08d8099071a06242fb82a3006e0f8c03b40438492010c04d811b04e21f244c986af0cd23fa2021c04303e20f4a021c1850086025c12d808503e203842c487f30c6238c2021c11b01a60b2430a808d0085030e0458a9e814b01742e2408d80ba02341bd8f1f024e0952046c05d011a097c06f84a2811b0efc02ec05d011a128405280c3048d029602e826100ba023416580a50ba628f42b985750c6e1f3c2e3831516ba0fe41ad8eaa814b017404684a10c6e029476d800b01863a0c22b40c384c20172052c05d04c2100c04682cb0f9e408c528408d880618dc2dd808d123215d42d884ab00ba0b2c25383c102d2066c1ee87d4811b28f42ba85730e0a14d431b861905960f5c2018037049e12b404685e3087a01042dd85a10a0e029410b8ae31886057c61e40a5861e306c1618c1280bb017420180a5147a03cc06140a5814a017409a80e70f9e30940d940e7947a039a09ac0a500ba28f41a0843c81cf124405840a5947a15cc2ba85b1014a29fc29a80b0814b16ec16585750c6e17f409a82cb0c6e17f42ea85750cba0f5c2dd840303d206ac3ea819a80bb0b2c2ba8637209202942dd89190fb21754073813503d201740ea8ede826b218c0d940e7814a28f42dd85b104b20afc1e540a5a092100c16585730aea03cc31b81350bfa20fc34387cf014a0d0c126831c814b0fdc81e883f0e061a1c0ca80a501ce06ca052c09d07ee40f441f80a5044a37d4286818314e61bbc1ad847b10ee321a0cacedb0622002c28989b9041904d68248a3d0c6e185c2ea8e83026a06540db82ba832b003400a8df51bda3b6a09ace830baa17bc20180f304be101c09a40c3832a030c13b4407859640cc4448a508597101c2fb80f305950b0e28183710585101e2b98575080e3acc3828122880f17b4079883f01a6141c07980d30c6e17b41fb85910fb208844f18c16880703cc06943f98b22135481e43ed85261f2a12cc5750f49063612c818c87d300dc6af43e788ee28ba1efc0eb1ba901fe03f868887bb163c409436f89720dba1ecc2a10c763882036c38b00d90f4638382188227044c1fb43c18c6e17621abc5d706ad)))) (q (q (q (ReplayFast.packedGroup 6 0x422a03dc0390f92092402f82b105821abc334825f089210dc3e482491016219a028c04300be0144109822e80bf000c01c808b061e006405c8cdd03d6005c29f828500be1684435863d0b76097c27d852d0f922044092871501b214442f586e100220c24022836d06ba0f540578bf50bce089c1618ffa80bf00e403d801901160a3c02f828500060c3c05c81eb002e14fc131877f10220494116827f0a22292404c83371e1e36c454f40998362010c54d85bd0b9901ee00c857a80bf131c00b40558172022c152826d14f60154155808100f204fc04c826300f624e402f897a813337ac131812f05fe0cf478782b70791024600c82ab054a06c401c808b19ba098c1028043066e3c3c54f89cd05f901ee02a8a7b0db624e2028d08b0072022c00c80b919ba07ac435863d089216ec12f852b00a2010c02282dd130a13f435482ab137614443f381430745014601386491091012e01c808b03d619d44ff81b2808700e40458343067a010c22787d110d600442958a9f08c6257c04e84e8808700e41a1833d101e000c045830f003207ac00b8a5b083a112402181b1008a0e9c1d0805f0a7e15ec131822d14921ad448f85cc808b030c01c404380720d0c224801900771e2408a4027804e299c09c83c28007006400180250fee0a543e440038072022c54f8019054a0994021803b0236000c01c80b906da0b7c16e804b13761fdc7cf8f9d1ba215c40228ac8809700e4021803b061e07ac00b851107460524564865b15b9010e01d800303d600a402185eb0c923d7c0a38545097213041cd82e10096058413580fe8097051c32489cd04fa3f847cf8884808700ec00c80b900860324012404380060adc01d80b90296006441a8039011607ac4dd82a500860b747ce8f851109010e175806513be06ca01dc01905561dfc0124003800600e419e880f01160c3c00c80b9002e14fc2d0886b155a13ec008803f00760ab438a87171eba077435e868500860e0416d8e4f1601010e0f088cb00a1000e0218039067a022c18781eb002e275c0018511068a2c1428181c108de0b8c0b183c480070e0c407803901160c3c00c81eb002e14fc57c850500f6012c01287f70f92146c538828b0e32000c0dc407b8e560702025c38305560cf41878133028a04fc0ee8001025e27f452d84de808700e41a18437101e022c1878019002e14fc580804b162a2a7c0f5851116a22c0400b8039061e196c5698059067a0d0c02186da80971fdc54f87f50f920db40c786050c5a1c6c2c288bc807307ac00b853f0fae0c94199803900960e045698a410cf60d245a885050f1d012e01c815d0a5e21ac00b853f0fae0ccc1978019017207ac120836d0096024403d8ad7161219ec5b1409186da14fc1ca851106a212042b2407b874612640b6844a80a30494012404b82ba02e44e487250c5614bc43580170fae0c64199832f0fea1e2401081b10f92026c0c680fd0fde1ebc18086f4808b1a4458d403982ba14bc43580170fae0ccc00c80b903d622341a98039072e0e6c01482ed07b6274c0b9816b014601140258aa90c91012e15284d91002098c0104045804a05441e68124807305741a987d70a5e223400b8333064a006405c81eb148200e480181250a220e745a880438222077407d40398fae05d4432401985e618e43928a9f06da0c3c2f180170a7e00642d084fb0e2638cc29f84b08033337409380b90c721c9427a801903d600e41d183a71c9a395416f80df07d616bc021896513ba004439d81b304861e72021c2e90546046442f40398f12124c21a84930fea010c3c24017809606cc022807b03d6022c00b852d0a56026433a8c250072107470182dd068500e604c807b0096022c0d98c251336024402281eb1eea19d411e80170a56014458681f1061e14fc223833719aa00e46538d7d1c1a0e8201cc01f0a0a0acc3ed8ba30bc600e204cc017008a01ec028804b197a07c405c833d05ba3acc04c8f8b00ba156405a8f5d137603ca05ac6251835026640089391bf60fbc2324017809606cc028804500f632f40f8886b100206ac0d48099067a24e416f82dd1bf638a423280f10196158c4ad801706ae0274470409980a2012c03d8cbd03e2022c4358801024e2c340d981eb0cea08f40488039174602bc0f74039807208dc04e877f079e00ba048c07b0116012c0d98c25008a07ac33a8051197a07c440081ab01220d0c675844705be0b741c48e0302f60d84544409180a201ec677804b011606cc19b876f19aa1014672407b80a21f5c03d852f10d62c34198845319d501ee02581b3208a1f5c02888ba80ef20c404080791c1a3d7c25e81af14a60794162803880a314fc022836d00960144037802f0cf6140c2698077042e38fc45787210d0a25bc03d8b891782084c5f3407b95ea051400c89e480ef140c457802080df140c4578221004101460258051005e01dc0378051005e012c022836d0a7e35f41108bd11f7e346a037c06f00a200bc0f8801900f635f402d80b90eda02d203dc051005e012c03bc2211af501be0378c7a80a301141b6853f00a201bc03b809100f61814282872106921a144b78be681230e64415407b9afa06ec691407780de07c46be804506da14fc1cb80b900ee14145db90210d0238cc10984b10bc626ea03bc1eb008a0db429f8349030101be6be804506da) (ReplayFast.packedGroup 6 0x9ec0d984bd0bb5032614e87ad04b615a47808648818b18543fb40c386a20bdc24583b707de384c38240c19c3216740788dfb08a6247c7f383aa817309440bc873c816f187c0ec8e8a810b021456340b5865635c2058c38b152d02b610c823f1c8102ae79a804480fb16844bc406384961eba02dc07d054218ec1ec806306f61b1c78f836311d20bec006805b0c4a252a031c07d07b20a844528193013a24cc1eb85cf00c602ac15b808101d60c140848dec8157023477686f680c70a8477583d707b218ec0c989db00c6054a03ec0ab00fa0112055c729053e3a3203ec0ad008214ec03e902f00ce02c419b80aa816317141838530815702ac37b8050815b0104817805d014e3cbc7468067016102ae05580ad056e1372055c0ad015502c618383fc815b0adc020902f0686017422740ab808214ec03e82f9034a18dc15b905681473cd4020405780ee015c19b80a3008a0e5c1cd858d13523cd41dc861105da010452585bd0465028e19b805705ba0e5c01480450b1a26a479a872f1b02023c03682071f11007e1c1801f0dca107a04ec04b00ed026e2a18b0c809701441ca83430136017404e804b157a09ea04ec5f100a2123404d83950bda0d0c02e809d20aa3eda04ec05d008a14ec1d886ad1e6e044a04dc051072a0252001c0030199026600182a88127000c1d640918006157a047c003070d022e00187f2810f000c1b3408380060d9203ec0030b1501ee001834c80ef000c191407580060c82037c003063501b6001824e80d7000c15f406780060aea02fc00312c1015600183ec80a3000c12a404b80064002024c0030859011e00181bc808b000c09140438006212a020c003016100fe047818b016d00ee14987850f9a0a3414c87bd0ff61fe2011c4d10d7638cc35f86670d6e381c1c884cf0822008c49289a5067602b413440399606030435340358436013a018c249014a1a243128157062a370c4014027975a0ddc5d5401b850a01d200cc21d0049005e02e83e4800707c4001401187360222001c03900360d04001830f0032005c29f803b0362009c018803500221d0c13184c7045a29245d780051939004643587d100223d7201ac1eb0a2206c41a180b90c920f1401a84c10ab60e6c55987c48063009c01c801b0682022c00c803f006207843e8830d16fa0daa01fc0270076092415887c90072006c1a082ef000600640f5808b061e005c29f87f70c5e0b1c4f186af0d561bc434a87ef0f521fb404d8ecd012602bc4f78a488063009c3e4803900360d0c045801901720adc54f839b1b6200c479d89c513c60a1c6d1403183d600e400d8341011600ec013834300522a7c03c83ab119600fc6f487d104c5009e01c808b153e006c66e8027086205a406d803906820bfc01d81b104920ac43e482af0686000c1878019017207ac00b836d05be396c0248041036a144402c83a31e26126408d81ff050a06140a482c10d621aac34a804300622e6c1de8b8c806302bc0358031006605940e78c991936116403e4043800600e41878005002e13346e881b10072006c1a08003061e14fc025886b0a462dd42c088a301560742020c01b004e337401c834305be396c16e843102d2022c00c81eb00820344081404182f205a403c80671d4e06b2013c03900360d0417f803b03620a9c1a1808b017233740f584290082011416e82df004e256c77b8043008e0e544e785571f0e1cea023c0b90072006c1a1803b03620a9c020804503d6022c1a08429004e0b744ad82ff05be3bdc0218055008e014202ac2df05ba0adc03c83f3139d014601c801b0686010466e87b302a9011e01d80190172198a021c511068a010c465835e80871eac13f80150c120712020c03901162a7c04e803900360d0421482ff007606c41538343011600640f582dd05be01041d583f30189010604e801511c201042ab8f870d6901061ab83fa807700e400d83410686022c00c8cdd03d63e340d984470cea30942148fd7153e0b7c0138ac1055639e201ac059010d009e2b18fe1139a104a00dc0510072022c00c81b300360cf457680410075006e00d81eb007201440018027003202e466e8337056e00a402380570792010c02a8035138a336a02ac1b30e8a3d7c3248907021a12f4260844f00ee119409f89fb14b100d600b89c50069010e05c801b056e00a402383c900720cdc00180270032005c1be848119b600d66e080831a49009e00d80510072022c1878019017207ac00b853f05de000c19e82b70052011c1e48035099a291438786c10a9e009c3e48253189900d602382b7002e138c01a870f0d82153c4e28cde806b005c29f84c709ed006e00180170a7e006c1bc8035003600e4021833d00a206cc045830f003207ac29f8bc900aa14441228beb06e201bc3f18bd707462dfc015807a80ab005c29f8bb513aa141433f88af0e220db427d810708b500d600d8039061e001200dc03900860cf418781eb002e14fc01a801b00aa131c02f8ca50a2201b466c407b8292064433c405f8716290c739405583d600e41878043067a00d4057801b002e14fc26386a2806b005c29f89ef1732291427180350e1e2dcc360854f05ea2e6c20a8511171e215c2a38e9d173a15441098b90808700e419b804280a3014402a807b0122422a028c05100ab01ec02f8039003207ac2de822f00aa)) (q (ReplayFast.packedGroup 6 0x30ca009c041001a004c03b40c784d6126a049c30f1ba2021433f871112f22bd4044c0051711019e32d8ac91ece2eca019c00d0426044a009c3370155003604480e3006600340f381b10d9a024c6f180131bca1564131808d1ec616e42d984a51ba6035c033830d151e0cfc3ee822e812703dc00185bd022e102406e8227110e048408f4089811214dc019800d01c6079c0498731014e031a049c0e304be00cc54d809281c700340f380330366068c07186cd0006379442085c502221004400840f1afd0056794808d1f39003608480330362005408c8123017e3e7c1ef88c7001a046c3668de501ba045c1138121023e0b4c08180d28247005408480330246156408d8a0f00820b441308f010af608041f441238cd6202208fcdbb1b7e2d6c0c38d0c82333cf400ac109006604642dd87311e02046c6f183e9002a071a08dc10904b6010208cc00300d104260848033008208cc5038193114a18340718003039606cc4268de50a4a08f47938620805b00b44a5410981a60422088ce8f0fe23652084c03301c70424283408f8a861462019c0330113000c29b4033806600dc2bd808f006602242ac825f0b72378c4a18dd300260d0c4c386b30fad023e044834301123cf4047815f1fe9022601980370e620222054cbe715a60a445d540898066156408c80a910ca3fd4062836d059a01640718273011102a6088830f023200cc01b81b31fea15ec224836d067a2f7c5f28aed075e02a2062c1b3006e0aac035806f018904660618c70822321943eb408f82222ba2019c033022601941b681190fae3fd404740b182422b22019c119006602c47fa41198066046422e832d0656322208cca8f064e3c7414441158522308a047c30f05922ba40d88c23052231c2019c113036231c45748c2303ba00cc0ad81cd011d044e3508506822339a463640b197ca2f7c37380b0821f16bc02e866c809f013c2d18d46821b351c5de897119f10426110822e820f1ae462a4027934e009a082c43b0a2a010a080c101045d021e1a0874305ee021a05cc1e70f51025e22480b906aa0bdc19c836f0e7e0b7c04b40fd845e19ac13c40f78d521b3404940f181ee141a04cc1c306e902466d38722810b134c0cb406380420094110821515f500e60428d668007014400185bd00ee00e475f808f01e2011201cc039000601dc2de80d300a2039c0488731055a01141a889c500c603f4109879880c704f4098839509ba0cf4808834f05ee0ec417c86130aba113c220825d010500e600180770b7a034c02880e70e6201141d0802b05ba0cdc01c400380ee0c3c15680d30132010408381050e1206cc03589b900f601bc6f28003089201742db87d911321ab446186d10bc20a3c0878441027a04e45ec80630f6d000e03b80410af6016c001410780ee026402080d3008a0eec2b8805b0fed041604c80c100c601bc0d940c1820e022a04cc0d30c4a01dc1878095114a04142bd8a19089e02641a381bf0426137408487b103ce40d410280510182256c752410997a635cc0908cbe8133026431281e7020a113c06988a5143215ec04581070f62143c714870d1f3e03040bf41078a863622082c0d3055a18947a58ebf020a164c535817f00a104160698f4b1d7e034c31f88f71e4222941568105148e14241d2898b1389041625282e50365040e491856081fb0e9c02840fb8cd6306a07cc2171aa503d6057809a81e708d40328e6f0556023c10180810142232a023c517008d03c679a8337074d039e02d8958816b008405a837481cb04ec10740e1996e118465640df865a0cd463640d981fe22a419a884281a3016446040cd80820734272819e819312dc25e84eb09de0c5427640038776000a062c13f1e0d030e2a1808a815b229404a8f4b01b102562de895714ce3d2c4528655017e15ec5ee4093982a01a6335822e80b302b414d829d03e6078406280690c7e375402c8e830126025414184a11bc6170a04ac74507a1024e31f817101250166056829b00d218fc06281e100b205c413a809384da079c1f0820c80b302b414d829d018a01a40f98dd500b2024c31f88d5148e30444ba8282812702b402b829b03e6375403480c5053a024c30c85df04de18fc36984990902141c74c82171881024e05680c5059a079c0d9829b053a01a40f98dd500b2015c0f082830fb2277c0978183076a025202cc98f00b20f440d981e30fb101a60568069053607cc329406981a202b414e829b0112032406f80c5087e033421b80930186120407a80688187030c22740df818a141a034c29b050a01a43c2812b01b7095c3fa40cd81a2031428386a1109d032606880c508a6391c0e1846c818b0b24056c0c5021a281c06480ad04b6079c0d882d312421b342bd80cd020a25d42f588d8819b03ac108839b01f102b606281e7021a23dc30682810c92183c1a38a070192033402c8529040614941e6905301590336062810d11ee183414081e70c9212f40c98693078a03140f3810d11ee18341408649140e03242928e78818b299c0f380cd03e639e4062863f05aa059c0b489211bc6128448081ab00ae036c2f5891b0fb1036e0468e791f1e3b7477c848103d903662bd8e7881a303242bd40cd83e6375413080c5819203143c240c98c760a742ea8e7b0bf6053c14e87fb03c2079c0648e9702ce248474885eb0c92) (ReplayFast.packedGroup 6 0x960528e8313750086006830f0c9600e2009c00d05ce072409080e0801300140068013001200760178221043634d2004c00d000a004c083801909b606cc020807b1372069c004870909850066006861b1cb1004e00281b3001a004c0cd8bdd0006018c4ea867d1c0e010403781cd1372006410d821701da2f143748d14803300340cd800317ba136c0158019011a3a0c01881251a590066760836d001a15ec40085e30d3e3442009c005001a004c0108d9d042e136c0878b2515c6000c0158b27006239f41ff8b288027001400680130056010403589b9017a039449f4013866600144ea867f0e2201f4006821913aa19fc388801d0af6178c04740098aa6155453f89ba800b00340d88013000a079c16482d304c2002401280190436000c2de8045007900260068035001236f401780030b7a0182004c261009e016400185bd101e159c0068009011200fc7fa8027174e102c10d8e470af6012c681403f801a33e410d8cfe801300740cb86830cca19f46f88e070f5200340d089110eee3d9c01f821b03f607e40fe8bd5001224946c585111a3900fe69c8bbd007e253c026811d00e101662b3800d02020684034403584c20034022803511d5011676088fb0af6034c24983d6806b05f40344005802606c401a8005008a01642de801880b3003402c85bd1b79016602785bd00d9013e1878073009d01160028035036216f40228af515be0af45744045800a01941b685bd006a01146388ff5064e31c2022c00500820734032836d006a16f40d880451fea06c401a80050b7a01040e68115008b0774196875d1845001601a81b1001a001402280250032086c001803d96422b34593803d16550116006804500060164017806184362f046a38d530656048202cc0450006013c049800d0522016414b8ba7043604845d44059801a1b1410d8cf8809f0034655832d066a086c6a24045801a04044758069065a0a42002c035002606c40228ebf00c200140968ff516b204b402280611fea196c05440058362004c01a80451d7e01641c98045000601840278297000901660d88035002601140018ebf00c2013c1488059081604845d84059806a06c4009804500c2001600280a8809f0b640278ff51b71013e7fa82911a1501160278ae901622ba457a804506522bc2027c04f00b202140c38c7116460a5a042cc2313a20a5a02ccc8901be0162027c95d101e254c02281970d061af4027829118462dd47fa838f0251013e63883931fe901164a983a7048100d601a82b700820eec0224035802606c40068035009e021404f80991075027e00981b1006a013c0428469061e024c04ccec108d23cc43848625017616b44f14093801a022414884b481130034680821b19f502160068e6b11d6006419a806d852201a60068949045d013e00984db001a013c760802b029a3afc79880d30e1202ec09d862902ae01a441f873a80d30ecc0ef83c2809f013c0d8806915ea2b7c0369021159101b6266819880d3013c01a81b100b202240c383f516e901666448291184d013e009830f08d2013c01a8af1065e2bd2027c013061e11a401a83330662322201ac01303620034019c5bb20550066006802504362b8a009c1b1001a00d400982c90d52177400185bd0e8e0c0c085802f088a25c2009c1b1002600642de84d3001a194407f88a90b5210cc53c8065043e0db43808c1e8033004c01a81b1001a00cc001804f0ce200642ee8cab0521013e0098033000625740d880850d061af402c8f3d009e3fd4207840b1d7e0e4c09681871a1d013e006811f043e013c086405989a600343d08fcb07220162030c0031e7901660068bbf1f96397c1968d51116900ce00685a9086629e410f812116ed004e0d8801300ae134c00685bd01fe22a42d4884301b2087c2d180cd183d004e01a81b1001a004c01980030ce200642ee81870e8d00d60068227006900ce00681b1002601840158ebf00b204ec020800300663af44dd81d70bd100ce009800d1d7e13f41528f47000600cc5df87a119d202bc11d406180563afc00181b1002e3ac42da40598006033c15580bb002e3ac439d4033810e29d2009c00d01fe22a42d4821f183e106c148400d80b2004c0198095001a019c0344059802600cc02c870d012a079c0068057059a0b24167806d0b0e128470c87431e560262019c061001a019c0194061801a00cc26d8559002600dc79580c501e616e42d98041128614d41fb40338066003400980291f3e01a2019c00d0026015c0148041006606cc2e281a3100200841ba8f9f01e100ce0098041001a0c7c0748057005206c42de803301e6105c49a80cb0f8900ce0068013063e16f402b86cd0f89004e03080330026079c00682cd05920b3c0368587022606a411e802b017e05bc0678a0d0ffe06fc04f80748027004c030c55900c20032033c4db00290186368805d1dd9004e0098033801a084c3358b7b004a0fd40174013806600340d88041002600ac05f816f0006018405089350c22243c20b85f9054a04ec4bd8262802701040e680330362134c063822d00262bd45c48c2b033a233a009c033036201040e68077018e08b4009830f1ba2021433e8df100cd004e01981b10082073400980771ba2021433e8df101ae168c04940d795e23a2461340c79ba2031c04580850cfa381c2a18b890dd2))) (q (q (ReplayFast.packedGroup 5 0x3bdc312835905ba3af426480131d7e005a009c3a313160d3c39b40098682002c00381b100420d6416e82df00121a2408785b91f3a15fc2aa86ad00260e5400d801900920764048401b800a3e7402985a5051d006609b814300023c640204013874605544c583af1f6e198a004cdd1061e002400980190086025c0234019800a007404d401780a609fc147400b800a001c0d88341001600ac27e8f9f1d820ab40108ebd002e3afc029808d01de0a3a00bc005002e268c1f38cef1616327c2108ba080170c3c01085c90032006c6fa810f09b60da4005805d092a3dbc252830d075e1dc200dcdd10012004c02180250471006600b8005182e041478d400f81d600d400680a714ed00360438488800f001c00681b1000a000c02b81dd180a306c0a08c0e800f001c0068003036200c2003c005001e0b24006800300a6001c2fa80c301f5001e19b82d30592000c35485bb09b6043c0038f010156113c02f82df13522822007c00d000606c4187800f002300144078add180a306c5b98c0f12d61342007c005001a000c00781b100a600442fa80fb0f6a30142108b72802300140068003001e014c6de854300a9003e0068003086e06c4187800f03ee3e9400880051ba22b746028c1b16e6303c60380230a810046002800f1f4a003400181b1061e0cdc56e8b73005e301a007c005001a000c0d8803316e622a400c80fe801b003c1648011068600141308053137e019c244800d0075004600782c904c2034c01a400f81a60d0c008801b005202cc007802700ba3cac01ac0871cd5009e002805309b61e34740857e801f0aac2f78037001e0a8a00dc0050362009c029801b0041009e00881b100820aac151805d0bde17cc01b8263016e23ea008c00503620c3c008805309121ed402081cd004d00460d88041055600d400881f306fa00a4111403585560ea402081b100120d04010825f121e18dc673839f0b1e397404184bf003a03fa009c00500262e7a018c0051482288c018401f8a86007a018c72b007200d40184039800a306a01ac5430ed500c60028b01192a33542108b96805f325c32c4027800a306c0068c050c0216a2012c00501e900860028087193a33ac5848421173d00760028c1b003310846024013800a41f41a5400d800a0bc460d400996e6001600680050186007400280c3004e000c004809503ce00341668019002606cc0648021046204d401780f88033002416680050186009c00181e7001a06cc0128018805f1284750402589b6032479882310e124192004c005001a030c00e80050186009c0018009001a01044ab81b3137201bc0128801016a04d2013c00d020d) (ReplayFast.packedGroup 4 0x2652004c1cd0f39001e002884e800301dc002800b0006000416882c9000e002402b800d0e6201fc2f1814f014e303c02d89ad04cd003600182d305a20b2435481e704b6034403a89470faa0ed419e40098016000c00082d10592001c813876502aa06c4004873101ce027454f897d08fe00b2005c00700020b24005800d068603ac26d801504c200d2006c007001603ac00082c904c20032005c343000a0004164800705a6014c005810f09b6003c1308044801f005403f876511ca338c4f1400b85920b440ff8009055a00ac506874704c23a82004c8c11b6a1aa412d820a8003001c00081b1001216ec39880a72055002600280010012015c001830f001611240078ead1829003e45480ff003e10ca005c00500ae000c54d8c1480130004001830f001206c400840098002000c003833700a2039c39880a3008d000600380090362002c1a18041010201e4075839b05ba0e5c1dd800106b2011c2dc85b300363e740a6848f0cc5000600286eb04c637a4007813f0266232c00080a11e8a20dc0658f290e863ec2005c007001203ac1a180650052182c0a386a9111e03f2004c343000e002c16f82dd036200841ac8341001213f47cf82ad01aa02ec4128013094a16e42d9857f061a1ab41d7872d123e0e8a009c00509fa0b7c06a8825055a)) (q (ReplayFast.packedGroup 2 0x1400380010c7e3d2c3c280b90c2a000c3858e83094200240d9400b9d42036c1ba4007800a178c00382c90fea15b412b857b0181001e00282c9059e003c2508595000a0b2416680b90366002c003400f8006022c2a18038800b00040d9800500de200a002c0050115003602e88c8801707341184005800a) (q (ReplayFast.packedGroup 1 0x400540038002001400180a50fed000e00080050006141c12587f7001a1eba002c007001200040058005000618543c2819301a202b46da88388013) (ReplayFast.packedGroup 0 0xf0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27776 : (runProg 6 (evenMask 217) (s27776,get4 s27776 0) p27776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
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
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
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
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h10 h22 h40 h48 h54 h68 h76 h82 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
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
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4297 u22 22) u48 48) u86 86) u112 112)
  have u81 := (R (R (R (R Z4298 u22 22) u48 48) u86 86) u112 112)
  have u33 := (R (R (R (R Z4299 u22 22) u48 48) u86 86) u112 112)
  have u97 := (R (R (R (R Z4300 u22 22) u48 48) u86 86) u112 112)
  have u12 := (R (R (R (R (R Z4948 u22 22) u48 48) u76 76) u86 86) u112 112)
  have u26 := (R (R (R (R (R Z5336 u22 22) u48 48) u86 86) u90 90) u112 112)
  have u42 := (R (R (R (R (R Z5399 u22 22) u48 48) u86 86) u106 106) u112 112)
  have good : Claims4 f s27776 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5606,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u26 Z1242 26),Z6431,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u42 Z2138 42),(R Z7031 u116 116),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R Z3229 u118 118)⟩,⟨⟨Z291,(R (R Z5869 u48 48) u112 112),Z291,Z291⟩,⟨Z1497,Z6600,Z1497,Z1497⟩,⟨Z2358,(R Z7159 u10 10),Z2358,Z2358⟩,Z3491⟩,⟨⟨Z618,Z6071,Z618,Z618⟩,⟨Z1808,(R (R Z6754 u68 68) u82 82),Z1808,Z1808⟩,⟨(R u54 (R u49 Z2701 49) 54),Z7348,(R u54 (R u49 Z2701 49) 54),(R u54 (R u49 Z2701 49) 54)⟩,Z3756⟩,⟨⟨(R u79 Z755 79),(R Z6202 u82 82),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1935 40),(R Z6893 u10 10),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7678,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,(R (R Z5078 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5728 u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u26 Z1299 26),(R Z6482 u116 116),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2219,(R Z7057 u10 10),Z2219,Z2219⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z343 79),(R Z5968 u68 68),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1542,Z6659,Z1542,Z1542⟩,⟨Z2401,(R (R Z7185 u82 82) u116 116),Z2401,Z2401⟩,Z3575⟩,⟨⟨Z691,(R (R Z6103 u10 10) u82 82),Z691,Z691⟩,⟨Z1828,(R Z6808 u68 68),Z1828,Z1828⟩,⟨(R u54 (R Z2779 u22 22) 54),(R Z7441 u116 116),(R u54 (R Z2779 u22 22) 54),(R u54 (R Z2779 u22 22) 54)⟩,Z3817⟩,⟨⟨(R (R Z941 u17 17) u20 20),(R Z6231 u82 82),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6913 u82 82),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z3071,Z7722,Z3071,Z3071⟩,(R (R Z5189 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5783 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1389,Z6535,Z1389,Z1389⟩,⟨(R u42 Z2256 42),(R Z7103 u10 10),(R u42 Z2256 42),(R u42 Z2256 42)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u65 Z441 65),(R Z6008 u68 68),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1627 u24 24),Z6699,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2534 113),(R Z7239 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3642⟩,⟨⟨Z712,(R Z6138 u10 10),Z712,Z712⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6830 u68 68),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u54 Z2870 54),Z7587,(R u54 Z2870 54),(R u54 Z2870 54)⟩,Z4758⟩,⟨⟨Z1069,Z6280,Z1069,Z1069⟩,⟨(R u40 Z2031 40),(R Z6968 u116 116),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R Z3119 u116 116),Z7772,(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R (R Z5363 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5824 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 Z1438 84),Z6568,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2329,(R Z7123 u10 10),Z2329,Z2329⟩,Z3373⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z6036 u82 82),(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1754,(R (R Z6733 u10 10) u68 68),Z1754,Z1754⟩,⟨(R u49 Z2595 49),(R (R Z7269 u82 82) u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3694⟩,⟨⟨(R u15 Z735 15),(R Z6168 u10 10),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1917,(R (R Z6853 u68 68) u116 116),Z1917,Z1917⟩,⟨(R u113 Z2956 113),Z7639,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4864 u48 48) u112 112)⟩,⟨⟨Z1167,(R Z6338 u116 116),Z1167,Z1167⟩,⟨Z2083,Z6995,Z2083,Z2083⟩,Z3175,(R (R Z5385 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5628 u48 48) u112 112),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1280,(R Z6439 u116 116),Z1280,Z1280⟩,⟨(R u42 Z2144 42),(R (R Z7040 u10 10) u82 82),(R u42 Z2144 42),(R u42 Z2144 42)⟩,(R u63 Z3242 63)⟩,⟨⟨(R Z297 u86 86),Z5935,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1503,Z6611,Z1503,Z1503⟩,⟨Z2368,(R (R Z7164 u10 10) u116 116),Z2368,Z2368⟩,Z3500⟩,⟨⟨(R u79 Z645 79),Z6083,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1814 u97 97),(R (R Z6759 u68 68) u82 82),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2738 113),Z7354,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3769⟩,⟨⟨(R u15 Z761 15),(R Z6211 u82 82),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1939 40),(R (R Z6898 u10 10) u116 116),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u63 Z3025 63),(R Z7686 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R (R Z5087 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5748 u48 48) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 (R Z1311 u10 10) 26),Z6503,(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨Z2230,(R Z7064 u10 10),Z2230,Z2230⟩,(R u127 Z3263 127)⟩,⟨⟨Z353,(R Z5982 u68 68),Z353,Z353⟩,⟨(R (R Z1551 u86 86) u90 90),Z6670,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7215 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3613⟩,⟨⟨Z695,(R Z6112 u10 10),Z695,Z695⟩,⟨Z1832,(R Z6814 u68 68),Z1832,Z1832⟩,⟨(R u63 Z2826 63),Z7482,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3858⟩,⟨⟨(R u84 Z951 84),Z6244,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1977,Z6921,Z1977,Z1977⟩,⟨Z3094,(R Z7727 u116 116),Z3094,Z3094⟩,(R (R (R (R Z5323 u22 22) u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨Z194,Z5788,Z194,Z194⟩,⟨Z1394,Z6540,Z1394,Z1394⟩,⟨Z2276,(R Z7108 u10 10),Z2276,Z2276⟩,Z3319⟩,⟨⟨(R u65 Z450 65),(R Z6016 u68 68),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u88 Z1643 88),(R (R Z6713 u10 10) u68 68),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2543 49),(R Z7244 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3649⟩,⟨⟨Z716,(R Z6147 u10 10),Z716,Z716⟩,⟨(R Z1893 u33 33),(R Z6835 u68 68),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u49 Z2920 49),Z7596,(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4784 u22 22) u86 86)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z6292,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u40 Z2037 40),Z6973,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R Z3123 u116 116),(R Z7812 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R (R (R (R Z5369 u22 22) u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨Z247,Z5831,Z247,Z247⟩,⟨Z1470,Z6578,Z1470,Z1470⟩,⟨Z2341,(R Z7128 u10 10),Z2341,Z2341⟩,Z3434⟩,⟨⟨(R u79 Z550 79),Z6050,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1761 u97 97),(R (R Z6738 u10 10) u68 68),(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2632 113),(R Z7283 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3703⟩,⟨⟨(R u79 Z743 79),(R Z6176 u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1922 u97 97),(R (R Z6871 u68 68) u116 116),(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u42 Z2968 42),Z7644,(R u42 Z2968 42),(R u42 Z2968 42)⟩,(R (R Z4872 u48 48) u112 112)⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),Z6348,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2095,Z7000,Z2095,Z2095⟩,(R u54 Z3197 54),(R (R Z5389 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5659 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6456,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u42 Z2153 42),(R (R Z7044 u10 10) u82 82),(R u42 Z2153 42),(R u42 Z2153 42)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z309 15),(R Z5955 u68 68),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1510,(R Z6618 u116 116),Z1510,Z1510⟩,⟨Z2384,(R (R Z7171 u10 10) u116 116),Z2384,Z2384⟩,Z3524⟩,⟨⟨(R u79 Z656 79),Z6088,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u40 Z1819 40),(R Z6781 u68 68),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2745 113),Z7411,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3794⟩,⟨⟨(R u79 Z786 79),(R Z6216 u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u54 Z1943 54),(R Z6904 u82 82),(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u127 Z3050 127),Z7693,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z5144 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5762,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1364,Z6520,Z1364,Z1364⟩,⟨Z2238,(R Z7071 u10 10),Z2238,Z2238⟩,(R u63 Z3269 63)⟩,⟨⟨(R u88 Z382 88),(R Z5994 u68 68),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6676,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2510 49),(R Z7223 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3618⟩,⟨⟨Z704,(R Z6126 u10 10),Z704,Z704⟩,⟨(R u40 Z1836 40),(R Z6819 u68 68),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u127 Z2841 127),Z7573,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3864⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z6255,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2016,Z6928,Z2016,Z2016⟩,⟨Z3100,(R Z7738 u116 116),Z3100,Z3100⟩,(R (R Z5350 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5803 u48 48) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u12 Z1404 12),Z6552,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z7113 u10 10),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,Z3325⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z6026 u68 68),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u88 Z1649 88),(R Z6720 u68 68),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u54 (R u49 Z2547 49) 54),(R Z7251 u82 82),(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,Z3665⟩,⟨⟨Z720,(R Z6152 u10 10),Z720,Z720⟩,⟨Z1899,(R Z6840 u68 68),Z1899,Z1899⟩,⟨(R u49 Z2932 49),Z7623,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4790 u22 22) u86 86)⟩,⟨⟨(R Z1153 u24 24),Z6310,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2046 40),(R Z6979 u116 116),(R u40 Z2046 40),(R u40 Z2046 40)⟩,(R u127 Z3152 127),(R (R Z5373 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z272 u22 22),(R (R Z5853 u48 48) u112 112),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1481,Z6584,Z1481,Z1481⟩,⟨Z2345,(R (R Z7134 u10 10) u116 116),Z2345,Z2345⟩,Z3454⟩,⟨⟨(R u79 Z557 79),Z6059,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1786 u33 33),(R (R Z6743 u10 10) u68 68),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u113 Z2636 113),(R Z7289 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3719⟩,⟨⟨(R u79 Z747 79),(R Z6188 u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u54 (R u40 Z1927 40) 54),(R (R Z6882 u68 68) u116 116),(R u54 (R u40 Z1927 40) 54),(R u54 (R u40 Z1927 40) 54)⟩,⟨(R u42 (R u26 Z2984 26) 42),(R Z7649 u116 116),(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩,Z4889⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),Z6408,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2122,Z7012,Z2122,Z2122⟩,Z3215,(R (R (R (R Z5408 u22 22) u48 48) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5704 u48 48) u112 112),Z35,Z35⟩,⟨(R u26 Z1292 26),Z6472,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2212,(R (R Z7049 u10 10) u82 82),Z2212,Z2212⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 Z334 79),(R (R Z5960 u10 10) u68 68),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1519 26),Z6628,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7180 u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3564⟩,⟨⟨(R u79 Z660 79),Z6098,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u40 Z1824 40),(R (R Z6790 u68 68) u116 116),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u54 (R Z2775 u22 22) 54),Z7429,(R u54 (R Z2775 u22 22) 54),(R u54 (R Z2775 u22 22) 54)⟩,Z3810⟩,⟨⟨Z917,(R (R Z6222 u82 82) u116 116),Z917,Z917⟩,⟨Z1959,(R Z6908 u82 82),Z1959,Z1959⟩,⟨(R u127 Z3061 127),Z7707,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z5168 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5775 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1375,Z6530,Z1375,Z1375⟩,⟨(R u42 Z2245 42),(R Z7096 u10 10),(R u42 Z2245 42),(R u42 Z2245 42)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u1 Z426 1),(R Z5999 u68 68),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6688,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),(R Z7233 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3633⟩,⟨⟨Z708,(R Z6131 u10 10),Z708,Z708⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6825 u68 68),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u127 Z2850 127),Z7578,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3879⟩,⟨⟨(R (R Z1048 u17 17) u22 22),Z6264,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R Z2025 u104 104),Z6959,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3110,(R Z7760 u116 116),Z3110,Z3110⟩,(R (R (R (R Z5359 u22 22) u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5811 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u12 Z1413 12),(R Z6559 u116 116),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2313,(R Z7118 u10 10),Z2313,Z2313⟩,Z3353⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z6031 u10 10),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u42 Z1723 42),(R Z6727 u68 68),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2551 49),(R Z7257 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3689⟩,⟨⟨(R u15 Z727 15),(R (R Z6159 u10 10) u116 116),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1906,(R (R Z6845 u68 68) u116 116),Z1906,Z1906⟩,⟨(R u113 Z2947 113),(R Z7631 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4808⟩,⟨⟨(R u88 Z1159 88),Z6328,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2053 40),Z6988,(R u40 Z2053 40),(R u40 Z2053 40)⟩,(R u127 Z3163 127),(R (R Z5379 u22 22) u86 86)⟩⟩,⟨⟨⟨Z282,(R (R Z5859 u48 48) u112 112),Z282,Z282⟩,⟨Z1491,(R Z6591 u116 116),Z1491,Z1491⟩,⟨(R u42 Z2354 42),(R Z7144 u10 10),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3464⟩,⟨⟨(R u12 (R Z588 u10 10) 12),Z6064,(R u12 (R Z588 u10 10) 12),(R u12 (R Z588 u10 10) 12)⟩,⟨Z1797,(R (R Z6749 u68 68) u82 82),Z1797,Z1797⟩,⟨(R Z2671 u20 20),Z7322,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3742⟩,⟨⟨(R u79 Z751 79),(R Z6196 u82 82),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1931,(R Z6889 u10 10),Z1931,Z1931⟩,⟨(R Z3013 u90 90),Z7662,(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R Z4898 u48 48) u112 112)⟩,⟨⟨(R u26 Z1236 26),Z6419,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z7024 u116 116),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,(R Z3224 u118 118),(R (R Z5417 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5613 u48 48) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1273,Z6432,Z1273,Z1273⟩,⟨(R u42 Z2139 42),(R Z7035 u116 116),(R u42 Z2139 42),(R u42 Z2139 42)⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z294 u86 86),(R (R Z5870 u48 48) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1499,Z6607,Z1499,Z1499⟩,⟨(R u42 Z2365 42),(R (R Z7160 u10 10) u116 116),(R u42 Z2365 42),(R u42 Z2365 42)⟩,Z3495⟩,⟨⟨(R u15 Z621 15),Z6072,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1809,(R (R Z6755 u68 68) u82 82),Z1809,Z1809⟩,⟨(R u54 (R u49 Z2706 49) 54),Z7349,(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩,Z3763⟩,⟨⟨(R u79 Z757 79),(R Z6203 u82 82),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u54 (R u40 Z1936 40) 54),(R Z6895 u10 10),(R u54 (R u40 Z1936 40) 54),(R u54 (R u40 Z1936 40) 54)⟩,⟨Z3018,(R Z7679 u116 116),Z3018,Z3018⟩,(R (R Z5079 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5739 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u26 Z1301 26),(R Z6484 u116 116),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2223,(R Z7058 u10 10),Z2223,Z2223⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z344 79),(R Z5970 u68 68),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6660,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7191 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3578⟩,⟨⟨(R Z692 u10 10),(R (R Z6104 u10 10) u82 82),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u40 Z1829 40),(R Z6809 u68 68),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2806,(R Z7450 u116 116),Z2806,Z2806⟩,Z3823⟩,⟨⟨(R u84 Z948 84),(R Z6232 u82 82),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z6914 u82 82) u116 116),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z3085,Z7723,Z3085,Z3085⟩,(R (R Z5315 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z5784 u48 48) u112 112),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1390,Z6536,Z1390,Z1390⟩,⟨(R u42 (R u12 Z2257 12) 42),(R (R Z7104 u10 10) u116 116),(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u65 Z446 65),(R Z6011 u68 68),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1629,(R Z6706 u116 116),Z1629,Z1629⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z7240 u82 82),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3644⟩,⟨⟨Z713,(R Z6139 u10 10),Z713,Z713⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6831 u68 68),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u54 (R u40 Z2871 40) 54),Z7588,(R u54 (R u40 Z2871 40) 54),(R u54 (R u40 Z2871 40) 54)⟩,Z4762⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R Z6282 u116 116),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u40 Z2033 40),Z6970,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z3120,(R Z7784 u116 116),Z3120,Z3120⟩,(R (R Z5364 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5825,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6570,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2330,(R Z7124 u10 10),Z2330,Z2330⟩,Z3375⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z6038,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1757,(R (R Z6735 u10 10) u68 68),Z1757,Z1757⟩,⟨(R u49 Z2597 49),(R Z7278 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3696⟩,⟨⟨(R u15 Z737 15),(R Z6170 u82 82),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1918 u97 97),(R Z6858 u68 68),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u113 Z2958 113),(R Z7640 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4868⟩,⟨⟨Z1168,(R Z6339 u116 116),Z1168,Z1168⟩,⟨(R u42 Z2084 42),Z6996,(R u42 Z2084 42),(R u42 Z2084 42)⟩,Z3177,(R (R (R (R Z5386 u22 22) u48 48) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5639 u48 48) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6446,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R u42 Z2147 42),(R (R Z7041 u10 10) u82 82),(R u42 Z2147 42),(R u42 Z2147 42)⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z298 u86 86),(R Z5943 u116 116),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1504,Z6612,Z1504,Z1504⟩,⟨(R Z2372 u48 48),(R Z7166 u10 10),(R Z2372 u48 48),(R Z2372 u48 48)⟩,Z3505⟩,⟨⟨(R u79 Z646 79),Z6084,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1815 u97 97),(R (R Z6760 u68 68) u82 82),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2739 113),Z7357,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3773⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z6212 u82 82),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u54 (R u40 Z1940 40) 54),(R Z6900 u10 10),(R u54 (R u40 Z1940 40) 54),(R u54 (R u40 Z1940 40) 54)⟩,⟨(R u63 Z3037 63),Z7689,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z5092⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5749 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 (R Z1314 u10 10) 26),Z6512,(R u26 (R Z1314 u10 10) 26),(R u26 (R Z1314 u10 10) 26)⟩,⟨Z2235,(R (R Z7065 u10 10) u116 116),Z2235,Z2235⟩,Z3264⟩,⟨⟨(R u40 Z360 40),(R Z5986 u68 68),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6671,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7216 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3614⟩,⟨⟨(R Z697 u10 10),(R Z6118 u10 10),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1833,(R (R Z6815 u68 68) u116 116),Z1833,Z1833⟩,⟨(R u127 Z2834 127),(R Z7483 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3860⟩,⟨⟨(R u84 Z952 84),Z6250,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 Z1978 40),Z6922,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3095,Z7729,Z3095,Z3095⟩,(R (R Z5340 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5792 u48 48) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 (R u12 Z1397 12) 26),Z6547,(R u26 (R u12 Z1397 12) 26),(R u26 (R u12 Z1397 12) 26)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z7109 u10 10),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,Z3320⟩,⟨⟨(R u65 Z452 65),(R (R Z6018 u68 68) u116 116),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1645,(R (R Z6714 u68 68) u82 82),Z1645,Z1645⟩,⟨(R u49 Z2544 49),(R (R Z7245 u82 82) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3651⟩,⟨⟨Z717,(R Z6148 u10 10),Z717,Z717⟩,⟨(R Z1894 u33 33),(R (R Z6836 u68 68) u116 116),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u49 Z2921 49),(R Z7602 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z4786 u22 22) u86 86)⟩,⟨⟨(R Z1075 u81 81),Z6298,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u40 Z2040 40),Z6974,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3128 63),Z7845,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z5370 u22 22) u86 86)⟩⟩,⟨⟨⟨Z269,(R (R Z5832 u48 48) u112 112),Z269,Z269⟩,⟨Z1478,Z6579,Z1478,Z1478⟩,⟨Z2342,(R Z7131 u10 10),Z2342,Z2342⟩,Z3437⟩,⟨⟨(R u79 Z551 79),Z6051,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1762 u97 97) u106 106),(R (R Z6739 u10 10) u68 68),(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u113 Z2633 113),(R (R Z7284 u82 82) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3710⟩,⟨⟨(R u79 Z744 79),(R Z6182 u82 82),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1923 u97 97),(R Z6873 u68 68),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u42 Z2977 42),Z7646,(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z4877⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),Z6402,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2102,Z7001,Z2102,Z2102⟩,Z3200,(R (R Z5392 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5668 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1287 u81 81),Z6458,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u42 (R Z2160 u10 10) 42),(R (R Z7045 u10 10) u82 82),(R u42 (R Z2160 u10 10) 42),(R u42 (R Z2160 u10 10) 42)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u15 Z320 15),(R Z5956 u68 68),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1512 26),(R Z6619 u116 116),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2394,(R Z7177 u82 82),Z2394,Z2394⟩,Z3525⟩,⟨⟨(R u79 Z657 79),(R Z6090 u116 116),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1821,(R Z6782 u68 68),Z1821,Z1821⟩,⟨(R Z2750 u118 118),Z7422,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3795⟩,⟨⟨(R u79 Z787 79),(R Z6218 u82 82),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u54 Z1944 54),(R Z6905 u82 82),(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨(R u127 Z3051 127),(R Z7694 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z5153 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5764 u48 48) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1369,(R Z6522 u116 116),Z1369,Z1369⟩,⟨Z2240,(R (R Z7079 u10 10) u116 116),Z2240,Z2240⟩,(R u63 Z3271 63)⟩,⟨⟨(R u88 Z393 88),(R Z5995 u68 68),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6679 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2514 49),(R Z7226 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3619⟩,⟨⟨Z705,(R Z6127 u10 10),Z705,Z705⟩,⟨(R u40 Z1837 40),(R Z6821 u68 68),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u127 Z2846 127),Z7574,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3866⟩,⟨⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),Z6256,(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116)⟩,⟨Z2019,Z6931,Z2019,Z2019⟩,⟨Z3101,Z7743,Z3101,Z3101⟩,(R (R Z5352 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5804,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u26 (R u12 Z1406 12) 26),Z6555,(R u26 (R u12 Z1406 12) 26),(R u26 (R u12 Z1406 12) 26)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z7114 u10 10),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,Z3326⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z6027 u68 68),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u88 Z1650 88),(R Z6721 u68 68),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u54 (R u49 Z2548 49) 54),(R Z7252 u82 82),(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,Z3666⟩,⟨⟨Z721,(R Z6154 u10 10),Z721,Z721⟩,⟨Z1900,(R Z6842 u68 68),Z1900,Z1900⟩,⟨(R u113 Z2940 113),(R Z7624 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z4794 u22 22) u86 86)⟩,⟨⟨(R Z1154 u24 24),Z6311,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2049 40),Z6981,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u127 Z3153 127),(R (R Z5376 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z273 u22 22),Z5854,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1482,Z6587,Z1482,Z1482⟩,⟨Z2347,(R Z7136 u10 10),Z2347,Z2347⟩,Z3456⟩,⟨⟨(R Z562 u76 76),Z6060,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1788 u33 33),(R (R Z6744 u10 10) u68 68),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R Z2645 u116 116),(R (R Z7291 u82 82) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3722⟩,⟨⟨(R u79 Z748 79),(R Z6190 u82 82),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1928 40),(R (R Z6884 u10 10) u82 82),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2992,Z7651,Z2992,Z2992⟩,(R (R Z4890 u48 48) u112 112)⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),Z6410,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2125,(R Z7013 u116 116),Z2125,Z2125⟩,Z3216,(R (R (R (R Z5412 u22 22) u48 48) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5713 u48 48) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z1293 26),Z6474,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2214,(R (R (R Z7050 u10 10) u82 82) u116 116),Z2214,Z2214⟩,(R u127 Z3255 127)⟩,⟨⟨(R u79 Z335 79),(R (R Z5962 u68 68) u82 82),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1529,Z6655,Z1529,Z1529⟩,⟨(R Z2398 u112 112),(R Z7182 u82 82),(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3566⟩,⟨⟨Z671,Z6099,Z671,Z671⟩,⟨(R u40 Z1825 40),(R Z6792 u68 68),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u54 (R Z2776 u22 22) 54),(R Z7431 u116 116),(R u54 (R Z2776 u22 22) 54),(R u54 (R Z2776 u22 22) 54)⟩,Z3811⟩,⟨⟨Z934,(R (R Z6223 u82 82) u116 116),Z934,Z934⟩,⟨Z1968,(R Z6909 u82 82),Z1968,Z1968⟩,⟨(R u127 Z3062 127),(R Z7709 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z5179 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5776,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1377,Z6531,Z1377,Z1377⟩,⟨(R u42 (R u12 Z2246 12) 42),(R Z7097 u10 10),(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z434 65),(R Z6000 u68 68),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6690 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),(R Z7234 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3635⟩,⟨⟨Z709,(R Z6132 u10 10),Z709,Z709⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z6826 u68 68) u116 116),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u127 Z2852 127),Z7583,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3881⟩,⟨⟨Z1063,Z6272,Z1063,Z1063⟩,⟨(R Z2027 u104 104),Z6960,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3113,Z7762,Z3113,Z3113⟩,(R (R Z5360 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5812 u48 48) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1425 84),(R Z6560 u116 116),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2318,(R Z7119 u10 10),Z2318,Z2318⟩,Z3357⟩,⟨⟨Z512,(R Z6032 u10 10),Z512,Z512⟩,⟨(R Z1735 u33 33),(R (R Z6728 u68 68) u116 116),(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2575 113),(R Z7261 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3690⟩,⟨⟨(R u15 Z730 15),(R (R Z6160 u10 10) u116 116),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1911,(R Z6847 u68 68),Z1911,Z1911⟩,⟨(R u113 Z2952 113),Z7633,(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4855 u48 48) u112 112)⟩,⟨⟨(R u88 Z1161 88),Z6330,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R u40 Z2054 40) u48 48),(R Z6989 u116 116),(R (R u40 Z2054 40) u48 48),(R (R u40 Z2054 40) u48 48)⟩,(R u127 Z3164 127),(R (R Z5380 u22 22) u86 86)⟩⟩,⟨⟨⟨Z284,(R (R Z5863 u48 48) u112 112),Z284,Z284⟩,⟨Z1494,(R Z6592 u116 116),Z1494,Z1494⟩,⟨(R u42 Z2355 42),(R (R Z7149 u10 10) u116 116),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3465⟩,⟨⟨(R u12 (R Z589 u10 10) 12),Z6066,(R u12 (R Z589 u10 10) 12),(R u12 (R Z589 u10 10) 12)⟩,⟨Z1798,(R (R Z6751 u68 68) u82 82),Z1798,Z1798⟩,⟨(R Z2672 u20 20),Z7327,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3743⟩,⟨⟨(R u79 Z752 79),(R Z6198 u82 82),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u54 Z1932 54),(R Z6890 u10 10),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7664 u116 116),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,(R (R Z4899 u48 48) u112 112)⟩,⟨⟨(R u26 Z1238 26),Z6426,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R (R Z2134 u97 97) u106 106),Z7026,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,(R Z3225 u118 118),(R (R Z5469 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5619,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1274,Z6436,Z1274,Z1274⟩,⟨(R u42 Z2141 42),(R (R Z7037 u10 10) u82 82),(R u42 Z2141 42),(R u42 Z2141 42)⟩,(R u63 Z3235 63)⟩,⟨⟨Z295,(R Z5887 u82 82),Z295,Z295⟩,⟨Z1500,Z6608,Z1500,Z1500⟩,⟨(R u42 Z2366 42),(R Z7162 u10 10),(R u42 Z2366 42),(R u42 Z2366 42)⟩,Z3496⟩,⟨⟨(R u15 Z622 15),Z6080,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1812 u97 97),(R (R Z6756 u68 68) u82 82),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u54 (R u49 Z2707 49) 54),(R Z7350 u116 116),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,Z3765⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z6204 u82 82),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u40 Z1937 40),(R Z6896 u10 10),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u63 Z3023 63),Z7681,(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R (R (R (R Z5084 u22 22) u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5743 u48 48) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1303 26),Z6494,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2224,(R Z7062 u10 10),Z2224,Z2224⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z346 79),(R Z5978 u68 68),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6663 u116 116),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7193 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3589⟩,⟨⟨(R Z693 u10 10),(R Z6106 u10 10),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u40 Z1830 40),(R Z6812 u68 68),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u63 Z2814 63),Z7457,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3830⟩,⟨⟨(R u84 Z949 84),Z6234,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z1975 u118 118),(R Z6916 u82 82),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3086,(R Z7724 u116 116),Z3086,Z3086⟩,(R (R Z5318 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5785 u48 48) u112 112),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1392,Z6538,Z1392,Z1392⟩,⟨(R u42 (R u12 Z2258 12) 42),(R Z7106 u10 10),(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,Z3317⟩,⟨⟨(R u65 Z447 65),(R Z6014 u68 68),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1630 u24 24),(R Z6707 u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2541,(R Z7242 u82 82),Z2541,Z2541⟩,Z3645⟩,⟨⟨Z714,(R Z6140 u10 10),Z714,Z714⟩,⟨Z1871,(R Z6833 u68 68),Z1871,Z1871⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),Z7592,(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,Z4763⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z6284 u116 116),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u40 Z2034 40),Z6971,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R Z3121 u116 116),(R Z7788 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R Z5367 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5828 u48 48) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1447,Z6571,Z1447,Z1447⟩,⟨Z2338,(R (R Z7125 u10 10) u116 116),Z2338,Z2338⟩,Z3378⟩,⟨⟨(R u15 Z524 15),Z6040,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1759 u97 97) u106 106),(R (R Z6736 u10 10) u68 68),(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u49 Z2598 49),(R (R Z7280 u82 82) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3697⟩,⟨⟨(R u15 Z741 15),(R Z6172 u82 82),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1919 u97 97),(R (R Z6860 u68 68) u116 116),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2961,Z7642,Z2961,Z2961⟩,Z4870⟩,⟨⟨Z1181,(R Z6340 u116 116),Z1181,Z1181⟩,⟨(R u42 Z2086 42),Z6997,(R u42 Z2086 42),(R u42 Z2086 42)⟩,(R u54 Z3194 54),(R (R Z5387 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5643 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6448,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u42 Z2148 42),(R (R Z7042 u10 10) u82 82),(R u42 Z2148 42),(R u42 Z2148 42)⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z299 u86 86),Z5951,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u26 Z1506 26),Z6615,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2382,(R (R Z7167 u10 10) u116 116),Z2382,Z2382⟩,Z3517⟩,⟨⟨(R u79 Z647 79),Z6086,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1817 u97 97),(R (R (R Z6761 u68 68) u82 82) u116 116),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2743 113),Z7361,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3774⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z6214 u82 82),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u54 Z1941 54),(R Z6901 u82 82),(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨(R u127 Z3045 127),Z7691,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z5134 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z5757 u48 48) u112 112),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1341,Z6514,Z1341,Z1341⟩,⟨Z2236,(R Z7067 u10 10),Z2236,Z2236⟩,(R u63 Z3265 63)⟩,⟨⟨Z364,(R Z5990 u68 68),Z364,Z364⟩,⟨Z1553,Z6672,Z1553,Z1553⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7217 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3615⟩,⟨⟨Z702,(R Z6120 u10 10),Z702,Z702⟩,⟨Z1834,(R Z6817 u68 68),Z1834,Z1834⟩,⟨(R u127 Z2837 127),Z7567,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3861⟩,⟨⟨(R u84 Z953 84),Z6252,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2003,Z6924,Z2003,Z2003⟩,⟨Z3096,(R Z7731 u116 116),Z3096,Z3096⟩,(R (R Z5341 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5795,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u12 Z1400 12),Z6548,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z7110 u10 10),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,Z3322⟩,⟨⟨Z455,(R (R Z6019 u68 68) u116 116),Z455,Z455⟩,⟨(R u88 Z1646 88),(R Z6718 u68 68),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2545 49),(R Z7247 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3661⟩,⟨⟨Z718,(R Z6150 u10 10),Z718,Z718⟩,⟨(R Z1896 u33 33),(R Z6838 u68 68),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u49 Z2927 49),Z7604,(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R (R Z4788 u22 22) u86 86)⟩,⟨⟨Z1129,Z6300,Z1129,Z1129⟩,⟨(R u40 Z2042 40),Z6977,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u63 Z3140 63),(R Z7847 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z5371 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R (R Z5833 u48 48) u112 112),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1479,Z6580,Z1479,Z1479⟩,⟨Z2343,(R Z7132 u10 10),Z2343,Z2343⟩,Z3451⟩,⟨⟨(R u79 Z555 79),Z6054,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1763 u97 97) u106 106),(R (R Z6740 u10 10) u68 68),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u113 Z2634 113),(R Z7286 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3716⟩,⟨⟨(R u79 Z745 79),(R Z6184 u82 82),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1924,(R (R Z6875 u68 68) u116 116),Z1924,Z1924⟩,⟨(R u26 Z2978 26),Z7647,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z4878⟩,⟨⟨(R u88 Z1216 88),Z6404,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2109 u33 33),(R Z7006 u116 116),(R Z2109 u33 33),(R Z2109 u33 33)⟩,Z3209,(R (R (R (R Z5393 u22 22) u48 48) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5674,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1289 26),Z6460,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2189,(R (R Z7047 u10 10) u82 82),Z2189,Z2189⟩,(R u127 Z3252 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z5958 u10 10) u68 68),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1513 26),(R Z6620 u116 116),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7178 u82 82),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3536⟩,⟨⟨(R u79 Z658 79),(R Z6091 u116 116),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1822,(R Z6783 u68 68),Z1822,Z1822⟩,⟨(R u54 Z2767 54),Z7423,(R u54 Z2767 54),(R u54 Z2767 54)⟩,Z3799⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z6219 u82 82),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1955,(R Z6906 u82 82),Z1955,Z1955⟩,⟨(R u127 Z3056 127),Z7696,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z5155⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5765,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1370,(R Z6523 u116 116),Z1370,Z1370⟩,⟨Z2241,(R Z7081 u10 10),Z2241,Z2241⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z5996 u68 68),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6680 u116 116),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7227 u82 82),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3620⟩,⟨⟨Z706,(R Z6128 u10 10),Z706,Z706⟩,⟨Z1838,(R Z6823 u68 68),Z1838,Z1838⟩,⟨(R u127 Z2847 127),(R Z7575 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3868⟩,⟨⟨Z1023,Z6260,Z1023,Z1023⟩,⟨Z2022,Z6937,Z2022,Z2022⟩,⟨Z3107,Z7744,Z3107,Z3107⟩,(R (R Z5353 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5807 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u26 Z1407 26),Z6556,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2295,(R (R Z7115 u10 10) u116 116),Z2295,Z2295⟩,Z3351⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z6028 u68 68),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1655,(R Z6725 u68 68),Z1655,Z1655⟩,⟨(R u49 Z2549 49),(R (R Z7254 u82 82) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3668⟩,⟨⟨Z722,(R Z6155 u10 10),Z722,Z722⟩,⟨Z1901,(R Z6843 u68 68),Z1901,Z1901⟩,⟨(R u113 Z2943 113),Z7626,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R (R (R Z4795 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R u88 Z1156 88),Z6312,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R u40 Z2051 40) u48 48),Z6982,(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,(R u127 Z3154 127),(R (R Z5377 u22 22) u86 86)⟩⟩,⟨⟨⟨Z275,(R (R Z5857 u48 48) u112 112),Z275,Z275⟩,⟨Z1483,Z6588,Z1483,Z1483⟩,⟨Z2348,(R Z7140 u10 10),Z2348,Z2348⟩,Z3458⟩,⟨⟨(R u12 Z573 12),Z6062,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R Z1789 u33 33),(R (R (R Z6745 u10 10) u68 68) u116 116),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2668,(R Z7304 u116 116),Z2668,Z2668⟩,Z3733⟩,⟨⟨(R u79 Z749 79),(R Z6192 u82 82),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1929,(R Z6885 u10 10),Z1929,Z1929⟩,⟨Z3002,Z7655,Z3002,Z3002⟩,(R (R Z4894 u48 48) u112 112)⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),Z6414,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R Z2130 u97 97) u106 106),Z7015,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,Z3219,(R (R (R (R Z5413 u22 22) u48 48) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5721 u48 48) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1295 26),Z6476,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2217,(R (R Z7052 u10 10) u82 82),Z2217,Z2217⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z340 79),(R (R Z5963 u68 68) u82 82),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1530,Z6656,Z1530,Z1530⟩,⟨(R Z2399 u106 106),(R Z7183 u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3569⟩,⟨⟨Z679,Z6100,Z679,Z679⟩,⟨Z1826,(R Z6806 u68 68),Z1826,Z1826⟩,⟨(R u54 (R Z2777 u22 22) 54),Z7434,(R u54 (R Z2777 u22 22) 54),(R u54 (R Z2777 u22 22) 54)⟩,Z3813⟩,⟨⟨(R (R Z938 u17 17) u20 20),(R (R Z6224 u82 82) u116 116),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6911 u82 82),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z3063 127),Z7718,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z5183 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5779 u48 48) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1381,Z6532,Z1381,Z1381⟩,⟨(R u12 Z2251 12),(R Z7098 u10 10),(R u12 Z2251 12),(R u12 Z2251 12)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u65 Z437 65),(R Z6006 u68 68),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6691 u116 116),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2530 113),(R (R Z7235 u82 82) u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3639⟩,⟨⟨Z710,(R Z6135 u10 10),Z710,Z710⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6828 u68 68),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨Z2855,Z7584,Z2855,Z2855⟩,Z3885⟩,⟨⟨Z1064,Z6276,Z1064,Z1064⟩,⟨(R Z2028 u104 104),Z6961,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3116,(R Z7763 u116 116),Z3116,Z3116⟩,(R (R Z5361 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5813 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1427,Z6566,Z1427,Z1427⟩,⟨Z2326,(R Z7120 u10 10),Z2326,Z2326⟩,Z3359⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z6034 u82 82),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1750,(R (R (R Z6731 u10 10) u68 68) u82 82),Z1750,Z1750⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R Z7262 u82 82) u116 116),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,Z3691⟩,⟨⟨(R u15 Z731 15),(R Z6166 u10 10),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1912,(R Z6850 u68 68),Z1912,Z1912⟩,⟨(R u113 Z2953 113),Z7635,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4859⟩,⟨⟨(R u88 Z1162 88),Z6331,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R u40 Z2055 40) u48 48),Z6991,(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,(R u127 Z3165 127),(R (R Z5381 u22 22) u86 86)⟩⟩,⟨⟨⟨Z286,(R (R Z5864 u48 48) u112 112),Z286,Z286⟩,⟨Z1495,Z6598,Z1495,Z1495⟩,⟨Z2356,(R Z7151 u10 10),Z2356,Z2356⟩,Z3488⟩,⟨⟨(R u12 Z590 12),Z6068,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨Z1799,(R (R Z6752 u68 68) u82 82),Z1799,Z1799⟩,⟨(R Z2673 u20 20),Z7331,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3746⟩,⟨⟨(R u79 Z753 79),(R Z6199 u82 82),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1933,(R Z6891 u10 10),Z1933,Z1933⟩,⟨(R (R Z3015 u90 90) u106 106),Z7673,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,(R (R Z4900 u48 48) u112 112)⟩,⟨⟨(R u26 Z1239 26),Z6428,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R Z2135 u97 97),Z7027,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R Z3227 u118 118),(R (R Z5504 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5621 u48 48) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1277,(R Z6438 u116 116),Z1277,Z1277⟩,⟨(R u42 Z2142 42),(R (R Z7038 u10 10) u82 82),(R u42 Z2142 42),(R u42 Z2142 42)⟩,(R u63 Z3239 63)⟩,⟨⟨(R Z296 u86 86),Z5915,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u26 Z1501 26),Z6610,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u42 Z2367 42),(R Z7163 u10 10),(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3498⟩,⟨⟨(R u15 Z634 15),Z6082,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1813 u97 97),(R (R Z6758 u68 68) u82 82),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u49 Z2719 49),Z7352,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3767⟩,⟨⟨(R u15 Z760 15),(R Z6210 u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u54 (R u40 Z1938 40) 54),(R Z6897 u10 10),(R u54 (R u40 Z1938 40) 54),(R u54 (R u40 Z1938 40) 54)⟩,⟨(R u63 Z3024 63),Z7684,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z5085 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5747 u48 48) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u26 Z1306 26),Z6500,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2229,(R Z7063 u10 10),Z2229,Z2229⟩,(R u127 Z3261 127)⟩,⟨⟨Z349,(R Z5980 u68 68),Z349,Z349⟩,⟨(R Z1550 u86 86),(R Z6664 u116 116),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7199 u82 82) u116 116),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3595⟩,⟨⟨(R Z694 u10 10),(R Z6108 u10 10),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u40 Z1831 40),(R Z6813 u68 68),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u63 Z2815 63),(R Z7465 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3854⟩,⟨⟨(R u84 Z950 84),Z6242,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6919,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3091,Z7726,Z3091,Z3091⟩,(R (R Z5322 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5786,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1393,Z6539,Z1393,Z1393⟩,⟨(R u12 Z2262 12),(R Z7107 u10 10),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3318⟩,⟨⟨(R u65 Z449 65),(R Z6015 u68 68),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1631 u24 24),(R Z6708 u116 116),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u54 (R u49 Z2542 49) 54),(R Z7243 u82 82),(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,Z3647⟩,⟨⟨Z715,(R Z6146 u10 10),Z715,Z715⟩,⟨(R Z1892 u33 33),(R Z6834 u68 68),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2912,(R Z7594 u116 116),Z2912,Z2912⟩,(R (R Z4764 u48 48) u112 112)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z6290,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u40 Z2036 40),Z6972,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R Z3122 u116 116),Z7808,(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R (R Z5368 u22 22) u86 86)⟩⟩,⟨⟨⟨Z244,Z5829,Z244,Z244⟩,⟨Z1452,Z6572,Z1452,Z1452⟩,⟨Z2340,(R Z7127 u10 10),Z2340,Z2340⟩,Z3380⟩,⟨⟨(R u15 Z531 15),Z6042,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1760 u97 97) u106 106),(R (R Z6737 u10 10) u68 68),(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u49 Z2610 49),(R Z7282 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3701⟩,⟨⟨(R u79 Z742 79),(R Z6174 u82 82),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1920 u97 97),(R Z6869 u68 68),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2965,Z7643,Z2965,Z2965⟩,Z4871⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),Z6346,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u42 Z2090 42),(R Z6998 u116 116),(R u42 Z2090 42),(R u42 Z2090 42)⟩,(R u54 Z3195 54),(R (R Z5388 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5647 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6452,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u42 Z2150 42),(R (R Z7043 u10 10) u82 82),(R u42 Z2150 42),(R u42 Z2150 42)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u15 Z308 15),(R Z5954 u68 68),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1507 26),Z6616,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2383,(R Z7169 u10 10),Z2383,Z2383⟩,Z3521⟩,⟨⟨(R u79 Z648 79),Z6087,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1818,(R (R Z6763 u68 68) u82 82),Z1818,Z1818⟩,⟨(R u113 Z2744 113),Z7394,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3793⟩,⟨⟨(R u15 Z766 15),(R Z6215 u82 82),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1942,(R Z6902 u82 82),Z1942,Z1942⟩,⟨(R u127 Z3049 127),Z7692,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z5138⟩⟩,⟨⟨⟨Z88,Z5758,Z88,Z88⟩,⟨Z1343,Z6519,Z1343,Z1343⟩,⟨Z2237,(R Z7070 u10 10),Z2237,Z2237⟩,(R u63 Z3268 63)⟩,⟨⟨(R u40 Z366 40),(R Z5991 u68 68),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6675,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2509 49),(R Z7222 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3616⟩,⟨⟨Z703,(R Z6124 u10 10),Z703,Z703⟩,⟨(R u40 Z1835 40),(R Z6818 u68 68),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u127 Z2840 127),Z7568,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3863⟩,⟨⟨(R Z969 u81 81),Z6254,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2015,Z6927,Z2015,Z2015⟩,⟨Z3097,Z7736,Z3097,Z3097⟩,(R (R (R (R Z5348 u22 22) u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5802,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1401,Z6551,Z1401,Z1401⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z7112 u10 10),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,Z3324⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z6020 u68 68) u116 116),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u88 Z1647 88),(R Z6719 u68 68),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u54 (R u49 Z2546 49) 54),(R Z7248 u82 82),(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,Z3663⟩,⟨⟨Z719,(R Z6151 u10 10),Z719,Z719⟩,⟨(R Z1897 u33 33),(R Z6839 u68 68),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u49 Z2930 49),Z7611,(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R (R Z4789 u22 22) u86 86)⟩,⟨⟨(R Z1150 u24 24),Z6308,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u40 Z2043 40),Z6978,(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R u127 Z3151 127),(R (R Z5372 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z271 u22 22),(R (R Z5834 u48 48) u112 112),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1480,Z6583,Z1480,Z1480⟩,⟨Z2344,(R Z7133 u10 10),Z2344,Z2344⟩,Z3452⟩,⟨⟨(R u79 Z556 79),Z6058,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1765,(R (R Z6742 u10 10) u68 68),Z1765,Z1765⟩,⟨(R u113 Z2635 113),(R (R Z7287 u82 82) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3718⟩,⟨⟨(R u79 Z746 79),(R Z6186 u82 82),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 Z1925 40),(R Z6877 u68 68),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u42 (R u26 Z2981 26) 42),Z7648,(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩,(R (R Z4879 u48 48) u112 112)⟩,⟨⟨(R u88 (R u84 Z1225 84) 88),Z6406,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2121,Z7008,Z2121,Z2121⟩,Z3210,(R (R (R (R Z5404 u22 22) u48 48) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5676 u48 48) u112 112),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u26 Z1290 26),Z6464,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2191,(R (R Z7048 u10 10) u82 82),Z2191,Z2191⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z331 79),(R (R Z5959 u10 10) u68 68),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1516,Z6627,Z1516,Z1516⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z7179 u82 82),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3540⟩,⟨⟨(R u79 Z659 79),(R Z6092 u116 116),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u40 Z1823 40),(R Z6789 u68 68),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u54 Z2774 54),Z7426,(R u54 Z2774 54),(R u54 Z2774 54)⟩,Z3800⟩,⟨⟨(R (R (R Z887 u17 17) u20 20) u22 22),(R Z6220 u82 82),(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,⟨Z1957,(R Z6907 u82 82),Z1957,Z1957⟩,⟨(R u127 Z3057 127),(R Z7702 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z5161 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5774,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1371,(R Z6524 u116 116),Z1371,Z1371⟩,⟨Z2242,(R Z7095 u10 10),Z2242,Z2242⟩,(R u127 Z3291 127)⟩,⟨⟨Z406,(R Z5998 u68 68),Z406,Z406⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6687,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2525 113),(R Z7228 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3632⟩,⟨⟨Z707,(R Z6130 u10 10),Z707,Z707⟩,⟨Z1846,(R Z6824 u68 68),Z1846,Z1846⟩,⟨(R u127 Z2849 127),Z7577,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3875⟩,⟨⟨(R (R Z1046 u17 17) u22 22),Z6262,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R Z2024 u104 104),(R Z6943 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3109,Z7759,Z3109,Z3109⟩,(R (R Z5354 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5808,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u26 (R u12 Z1410 12) 26),(R Z6558 u116 116),(R u26 (R u12 Z1410 12) 26),(R u26 (R u12 Z1410 12) 26)⟩,⟨Z2300,(R Z7117 u10 10),Z2300,Z2300⟩,Z3352⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z6030 u10 10),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1712,(R Z6726 u68 68),Z1712,Z1712⟩,⟨(R u49 Z2550 49),(R Z7256 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3686⟩,⟨⟨Z723,(R Z6156 u10 10),Z723,Z723⟩,⟨Z1905,(R Z6844 u68 68),Z1905,Z1905⟩,⟨(R u113 Z2946 113),Z7629,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4797 u22 22) u86 86)⟩,⟨⟨(R u88 Z1158 88),Z6318,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u40 Z2052 40) u48 48),Z6983,(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,(R u127 Z3162 127),(R (R (R (R Z5378 u22 22) u48 48) u86 86) u112 112)⟩⟩,⟨⟨⟨Z277,(R (R Z5858 u48 48) u112 112),Z277,Z277⟩,⟨Z1490,(R Z6590 u116 116),Z1490,Z1490⟩,⟨(R u42 Z2353 42),(R (R Z7142 u10 10) u116 116),(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3463⟩,⟨⟨(R u12 Z585 12),Z6063,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1796,(R (R Z6747 u10 10) u68 68),Z1796,Z1796⟩,⟨(R Z2670 u20 20),Z7321,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3735⟩,⟨⟨(R u79 Z750 79),(R Z6194 u82 82),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u54 Z1930 54),(R Z6888 u10 10),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R Z3012 u106 106),(R Z7657 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z4895⟩,⟨⟨Z1235,Z6416,Z1235,Z1235⟩,⟨(R (R Z2131 u97 97) u106 106),Z7022,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,Z3222,(R (R (R (R Z5414 u22 22) u48 48) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5723,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1297 26),Z6480,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2218,(R Z7055 u10 10),Z2218,Z2218⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z341 79),(R (R Z5964 u68 68) u82 82),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1536,Z6658,Z1536,Z1536⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z7184 u82 82),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3572⟩,⟨⟨Z686,(R (R Z6102 u10 10) u82 82),Z686,Z686⟩,⟨Z1827,(R Z6807 u68 68),Z1827,Z1827⟩,⟨(R u54 (R Z2778 u22 22) 54),Z7439,(R u54 (R Z2778 u22 22) 54),(R u54 (R Z2778 u22 22) 54)⟩,Z3816⟩,⟨⟨(R (R Z940 u17 17) u20 20),(R Z6230 u82 82),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z1972 u104 104),(R Z6912 u82 82),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3068,(R Z7720 u116 116),Z3068,Z3068⟩,(R (R Z5187 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5780,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1382,Z6534,Z1382,Z1382⟩,⟨(R u12 Z2252 12),(R Z7102 u10 10),(R u12 Z2252 12),(R u12 Z2252 12)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u65 Z440 65),(R Z6007 u68 68),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1606,(R Z6692 u116 116),Z1606,Z1606⟩,⟨(R u113 Z2531 113),(R Z7237 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3641⟩,⟨⟨Z711,(R Z6136 u10 10),Z711,Z711⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6829 u68 68),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2859,(R Z7585 u116 116),Z2859,Z2859⟩,Z4757⟩,⟨⟨Z1065,Z6278,Z1065,Z1065⟩,⟨Z2029,Z6966,Z2029,Z2029⟩,⟨(R Z3118 u116 116),(R Z7767 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R (R Z5362 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5823,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u84 Z1429 84),Z6567,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2327,(R Z7122 u10 10),Z2327,Z2327⟩,Z3372⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z6035 u82 82),(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1751,(R (R Z6732 u10 10) u68 68),Z1751,Z1751⟩,⟨Z2594,(R Z7268 u82 82),Z2594,Z2594⟩,Z3692⟩,⟨⟨(R u15 Z734 15),(R Z6167 u10 10),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1913,(R Z6851 u68 68),Z1913,Z1913⟩,⟨(R u113 Z2955 113),Z7638,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4863⟩,⟨⟨(R u88 Z1165 88),Z6336,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R u40 Z2056 40) u48 48),Z6993,(R (R u40 Z2056 40) u48 48),(R (R u40 Z2056 40) u48 48)⟩,(R u127 Z3166 127),(R (R Z5384 u22 22) u86 86)⟩⟩,⟨⟨⟨Z288,(R (R Z5865 u48 48) u112 112),Z288,Z288⟩,⟨Z1496,Z6599,Z1496,Z1496⟩,⟨Z2357,(R Z7158 u10 10),Z2357,Z2357⟩,Z3489⟩,⟨⟨(R u12 (R Z591 u10 10) 12),Z6070,(R u12 (R Z591 u10 10) 12),(R u12 (R Z591 u10 10) 12)⟩,⟨Z1800,(R (R Z6753 u68 68) u82 82),Z1800,Z1800⟩,⟨Z2700,Z7343,Z2700,Z2700⟩,Z3749⟩,⟨⟨(R u79 Z754 79),(R Z6200 u82 82),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u54 Z1934 54),(R Z6892 u10 10),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7677,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,(R (R Z5077 u22 22) u86 86)⟩,⟨⟨(R u26 Z1241 26),Z6430,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u42 Z2137 42),Z7030,(R u42 Z2137 42),(R u42 Z2137 42)⟩,(R Z3228 u118 118),Z5589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27776 ok27776)
