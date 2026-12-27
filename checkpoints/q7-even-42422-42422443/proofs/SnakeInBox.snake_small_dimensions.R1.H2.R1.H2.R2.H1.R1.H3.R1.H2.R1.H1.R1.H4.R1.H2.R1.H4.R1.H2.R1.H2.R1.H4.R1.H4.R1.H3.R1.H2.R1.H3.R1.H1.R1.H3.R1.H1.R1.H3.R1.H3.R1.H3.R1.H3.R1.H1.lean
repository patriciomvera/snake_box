import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s33664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244397) (lf 1062950674377408548) (lf 57349)) (node (lf 15772016811) (lf 102258473926680) (lf 15772016811) (lf 15772016811)) (node (lf 1062962225558880396) (lf 112163071623232) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 70926084186217) (lf 134153237332072) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624254603) (lf 107214463729692) (lf 990883183661285414) (lf 13624254603)) (node (lf 64324987412517) (lf 1135020364117164056) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 9298239996915272777818) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389615707) (lf 97863514603528) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220629) (lf 927848738507571264) (lf 7969903274725300846660) (lf 1220629)) (node (lf 9224227823600260169882) (lf 117653516222492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369885) (lf 122605479460884) (lf 8389369885) (lf 8389369885)) (node (lf 2105597) (lf 945832893064970252) (lf 2105597) (lf 2105597))) (node (node (lf 1564833) (lf 6715398548333900709904) (lf 1564833) (lf 1564833)) (node (lf 118211393151111) (lf 963882482523619380) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 105015306682418) (lf 16577781959) (lf 16577781959)) (node (lf 3326259) (lf 801722104512135188) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1597575) (lf 3342709) (lf 1098989367538040868) (lf 1597575)) (node (lf 16040452267) (lf 95663149137944) (lf 16040452267) (lf 16040452267)) (node (lf 8781650092016033906830) (lf 927853686846767176) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 801722100888010760) (lf 16846332147) (lf 16846332147))) (node (node (lf 13758472331) (lf 131954482479132) (lf 891806191687614506) (lf 13758472331)) (node (lf 101167217918100) (lf 1080959575597105180) (lf 101167217918100) (lf 101167217918100)) (node (lf 9076798002144061571222) (lf 107764957872136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615709) (lf 990899676335603720) (lf 8389615709) (lf 8389615709))) (node (node (lf 1237015) (lf 963880284506996808) (lf 9003002007648207601732) (lf 1237015)) (node (lf 516155) (lf 837765193840148526) (lf 516155) (lf 516155)) (node (lf 1585317652275527712) (lf 122608834625572) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3293449) (lf 828739304229896204) (lf 3293449) (lf 3293449))) (node (node (lf 270365) (lf 7896017190651223769104) (lf 270365) (lf 270365)) (node (lf 57729259986953) (lf 837769591886659638) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 1004413780731969604) (lf 15906726059) (lf 15906726059)) (node (lf 3547567) (lf 909808493958610964) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 878297594512916496) (lf 1098999263142838308) (lf 4630683653)) (node (lf 131954281660560) (lf 927841584031383576) (lf 131954281660560) (lf 131954281660560)) (node (lf 63227757748243) (lf 9298122893429356281928) (lf 63227757748243) (lf 63227757748243)) (node (lf 13724936101521842143284) (lf 111055640756232) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 13892706443) (lf 837768497676632116) (lf 972875381953134642) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 1135007169977434140) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 134153237331976) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975708) (lf 118753162035208) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 84628054144109948558278664) (lf 1080981571400237142) (lf 8707854105766852788298) (lf 84628054144109948558278664)) (node (lf 614467) (lf 1080959575597416494) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 134153237332004) (lf 1925351) (lf 1925351)) (node (lf 3473689) (lf 1062926485121990668) (lf 3473689) (lf 3473689))) (node (node (lf 10773348927598900822020) (lf 7379562399781945344016) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 118760746303684) (lf 8855364996966898057270) (lf 118760746303684) (lf 118760746303684)) (node (lf 139104396091627) (lf 1062958376529264710) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293515) (lf 990873288862040084) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1140924423) (lf 98966985670680) (lf 7748434242956652068902) (lf 1140924423)) (node (lf 133603213631667) (lf 1135012667535654936) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045651) (lf 1135039061183922288) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781975) (lf 990883183660941320) (lf 16577781975) (lf 16577781975))) (node (node (lf 87970662170764) (lf 1080971125167358006) (lf 7969903268128231079992) (lf 87970662170764)) (node (lf 106115288719541) (lf 112163608395804) (lf 106115288719541) (lf 106115288719541)) (node (lf 120410684874907) (lf 105013292859412) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 129749620686856) (lf 2056439) (lf 2056439))) (node (node (lf 15944730714125) (lf 1080943082922508304) (lf 1099008059235991632) (lf 15944730714125)) (node (lf 918844288368394372) (lf 7379562419573154644020) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852630117) (lf 1004410480452206634) (lf 7852630117) (lf 7852630117)) (node (lf 3424553) (lf 6567788569145960087572) (lf 3424553) (lf 3424553))) (node (node (lf 7046897703) (lf 1080976070419546128) (lf 7046897703) (lf 7046897703)) (node (lf 8043708269824413548682) (lf 9298059835337991585850) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211023) (lf 1004421478253002834) (lf 7584211023) (lf 7584211023)) (node (lf 3539291) (lf 909820588183601188) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548869) (lf 3285391) (lf 945863679390810148) (lf 548869)) (node (lf 1400973) (lf 113254932381720) (lf 1400973) (lf 1400973)) (node (lf 44535523139655) (lf 1135019269169315904) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323242064) (lf 76968229961736) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13624369291) (lf 105557411520540) (lf 8117540261217354580006) (lf 13624369291)) (node (lf 7852204085) (lf 138546787287064) (lf 7852204085) (lf 7852204085)) (node (lf 48934106488855) (lf 105013292728328) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980599027) (lf 909828284765110280) (lf 16980599027) (lf 16980599027))) (node (node (lf 46730922074117) (lf 963877535526600768) (lf 990899676335702084) (lf 46730922074117)) (node (lf 3959857181) (lf 1080983764853276700) (lf 3959857181) (lf 3959857181)) (node (lf 14832845004) (lf 1099000914557960212) (lf 14832845004) (lf 14832845004)) (node (lf 2105537) (lf 6272640659568023879692) (lf 2105537) (lf 2105537))) (node (node (lf 1564827) (lf 918829991159250960) (lf 1564827) (lf 1564827)) (node (lf 8486466154191170060422) (lf 927840484922605620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243913) (lf 882810542673657912) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522871) (lf 828743702276407316) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335443) (lf 3219847) (lf 6979977252) (lf 1335443)) (node (lf 96218744414351) (lf 819754091852234776) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465169) (lf 1135019269706186824) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 945837291111350280) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758472325) (lf 878300895061114926) (lf 990885382684540970) (lf 13758472325)) (node (lf 134152768102548) (lf 900818886352863260) (lf 134152768102548) (lf 134152768102548)) (node (lf 5973401685) (lf 111063492804616) (lf 5973401685) (lf 5973401685)) (node (lf 8389566557) (lf 108857020432392) (lf 8389566557) (lf 8389566557))) (node (node (lf 12282159251) (lf 13690896419) (lf 909835983359918150) (lf 12282159251)) (node (lf 1564859) (lf 8855301942174068244526) (lf 1564859) (lf 1564859)) (node (lf 843877) (lf 12818448420) (lf 843877) (lf 843877)) (node (lf 3326221) (lf 9002893890470824935436) (lf 3326221) (lf 3326221))) (node (node (lf 4362346513) (lf 6863008529720864587792) (lf 4362346513) (lf 4362346513)) (node (lf 57730333745221) (lf 918839889314185270) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846250155) (lf 1004423676336767044) (lf 16846250155) (lf 16846250155)) (node (lf 3260741) (lf 972858889278717972) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221666949) (lf 878301992559493136) (lf 6567806593440074252326) (lf 13221666949)) (node (lf 63225878454323) (lf 112162668757016) (lf 63225878454323) (lf 63225878454323)) (node (lf 133605361377491) (lf 963883583645859918) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980549861) (lf 120952453365768) (lf 16980549861) (lf 16980549861))) (node (node (lf 7600842263877932630150) (lf 981891933230809140) (lf 1098976173398556722) (lf 7600842263877932630150)) (node (lf 9076653868811560468630) (lf 102260219002908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626072694859) (lf 122604942032908) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056891) (lf 134148203872264) (lf 1056891) (lf 1056891))) (node (node (lf 84628054252200188107194376) (lf 79166716444688) (lf 990907372917112912) (lf 84628054252200188107194376)) (node (lf 1663171) (lf 7084369478396991160372) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1004410480183771174) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 801722100888141844) (lf 3359007) (lf 3359007))) (node (node (lf 127005875364007) (lf 7896071233846752313360) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979639883) (lf 8855401025763917086774) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726093) (lf 1004421477716131914) (lf 15906726093) (lf 15906726093)) (node (lf 3162451) (lf 765703198936973348) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1677860873) (lf 107215269134360) (lf 828753596270444582) (lf 1677860873)) (node (lf 8929043885775664726162) (lf 963880277192015896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135158293) (lf 1135020364117213262) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896633) (lf 828755793682972680) (lf 16577896633) (lf 16577896633))) (node (node (lf 5570207763) (lf 878307492936286266) (lf 101162049732664) (lf 5570207763)) (node (lf 105565532897460) (lf 981894675969933340) (lf 105565532897460) (lf 105565532897460)) (node (lf 9224371956933029675162) (lf 1004396185324437524) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023663) (lf 6124985642184786214924) (lf 2023663) (lf 2023663))) (node (node (lf 6241361933) (lf 819734300642738192) (lf 9003002015344788996178) (lf 6241361933)) (node (lf 1630279) (lf 7896071253637961613364) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 1004423674591936554) (lf 7852564517) (lf 7852564517)) (node (lf 3309867) (lf 7969741118750436147220) (lf 3309867) (lf 3309867))) (node (node (lf 7046733833) (lf 8855364976076177129488) (lf 7046733833) (lf 7046733833)) (node (lf 121509793849541) (lf 8855364999165921312826) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194347) (lf 1062972121699680338) (lf 16175194347) (lf 16175194347)) (node (lf 3440993) (lf 828760191729549348) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 1062957271447273508) (lf 77978150488493595035746308)) (node (lf 15839084684) (lf 131948911755288) (lf 15839084684) (lf 15839084684)) (node (lf 12322920481182758518798) (lf 963875879145603136) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 17248952557) (lf 76971182751752) (lf 17248952557) (lf 17248952557))) (node (node (lf 15944059559941) (lf 13691543580) (lf 9003001991155533185062) (lf 15944059559941)) (node (lf 3557072917) (lf 1135026961187029016) (lf 3557072917) (lf 3557072917)) (node (lf 12618104419557713788950) (lf 105014500835336) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16846315739) (lf 990893079265738760) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980840614172431630340) (lf 1080971125838446656) (lf 8117513256112264724548) (lf 83418980840614172431630340)) (node (lf 8389140533) (lf 7084360467899201519662) (lf 8389140533) (lf 8389140533)) (node (lf 16913244364) (lf 122606955348004) (lf 16913244364) (lf 16913244364)) (node (lf 3219847) (lf 7453232280287582666764) (lf 3219847) (lf 3219847))) (node (node (lf 1826967) (lf 8855220860888101011472) (lf 1826967) (lf 1826967)) (node (lf 48933166964805) (lf 981883680853753908) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960349040712) (lf 945860937456959544) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3326269) (lf 7969876226739257507860) (lf 3326269) (lf 3326269)))) (node (node (node (lf 872488965) (lf 3383707) (lf 990907372917112868) (lf 872488965)) (node (lf 1433745) (lf 112162266054680) (lf 1433745) (lf 1433745)) (node (lf 62127843385361) (lf 8855365006862502707272) (lf 62127843385361) (lf 62127843385361)) (node (lf 9224480056519836713138) (lf 1062930883167813640) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154255887) (lf 878304193596047406) (lf 945849387216158762) (lf 3154255887)) (node (lf 93696104730989123407855654) (lf 981883680853491740) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401625) (lf 122609640030216) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245789) (lf 1062958370958917640) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429905047) (lf 138552156643452) (lf 990900776652734534) (lf 14429905047)) (node (lf 11806492703664705568800) (lf 8855337970971087274030) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942187) (lf 118760074313764) (lf 942187) (lf 942187)) (node (lf 3490065) (lf 76972793921548) (lf 3490065) (lf 3490065))) (node (node (lf 12886220944) (lf 8855256889685120040976) (lf 12886220944) (lf 12886220944)) (node (lf 48933703852041) (lf 9298023804341949300790) (lf 48933703852041) (lf 48933703852041)) (node (lf 68727060930667) (lf 1099000917779185732) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211591) (lf 1098959680724140052) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4764803079) (lf 900827137522073616) (lf 7748398214159633039398) (lf 4764803079)) (node (lf 92487031301390908245950482) (lf 1135009369000722456) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1089988771729391762) (lf 119860458373204) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135041812513980596) (lf 765703198936973320) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 44531361882121) (lf 1135014320561684532) (lf 9003001997752602951730) (lf 44531361882121)) (node (lf 31339772813337) (lf 900825483422728220) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765696388194831515674) (lf 1004413776973873164) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1007727) (lf 1062964968028782600) (lf 1007727) (lf 1007727))) (node (node (lf 6107127827) (lf 837748699420622864) (lf 118754235842640) (lf 6107127827)) (node (lf 11953940559313576148996) (lf 9297978767246163886132) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990819) (lf 1004421475300212774) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 909808493555646484) (lf 3490079) (lf 3490079))) (node (node (lf 1035927981531652258) (lf 918844284810625040) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12175328513094792527882) (lf 7600923351756606799930) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091597) (lf 1062972121162809418) (lf 139104396091597) (lf 139104396091597)) (node (lf 3424597) (lf 909818389160312868) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79791760533807327459983364) (lf 13086916632) (lf 7748515307749944885286) (lf 79791760533807327459983364)) (node (lf 3825639475) (lf 13690896408) (lf 3825639475) (lf 3825639475)) (node (lf 64327403610181) (lf 9298239990318203011150) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443449529) (lf 93463857414152) (lf 16443449529) (lf 16443449529))) (node (node (lf 12013707411) (lf 1080966176089964602) (lf 972878681561825336) (lf 12013707411)) (node (lf 102816351084699) (lf 13690896412) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869909) (lf 1004410478975811604) (lf 6241869909) (lf 6241869909)) (node (lf 1958079) (lf 8117234002149041668108) (lf 1958079) (lf 1958079))) (node (node (lf 221207) (lf 112159849938960) (lf 1062968266563846232) (lf 221207)) (node (lf 98531217821732469624815622) (lf 918844287226544180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 1004403883919212594) (lf 16443547845) (lf 16443547845)) (node (lf 3440943) (lf 9002758786880050085908) (lf 3440943) (lf 3440943))) (node (node (lf 1333122668064702472) (lf 1080943082922999824) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 121509793849485) (lf 9298239979323086733370) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040943823) (lf 118760074444888) (lf 16040943823) (lf 16040943823)) (node (lf 3539297) (lf 990889780730806308) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335429) (lf 3178869) (lf 108858631045156) (lf 1335429)) (node (lf 11142328850567594852366) (lf 864786790262095896) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998051014) (lf 8855401031261475225664) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679219) (lf 1098955282677071880) (lf 7852679219) (lf 7852679219))) (node (node (lf 1206980094371930122) (lf 117660831105052) (lf 7305793452179133595690) (lf 1206980094371930122)) (node (lf 101716973740181) (lf 864786790262095900) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 105015306240008) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846119099) (lf 891820483057057800) (lf 16846119099) (lf 16846119099))) (node (node (lf 12080816274) (lf 112163609141320) (lf 972885278631592004) (lf 12080816274)) (node (lf 1423205656265441332) (lf 9297969756748374245422) (lf 1423205656265441332) (lf 1423205656265441332)) (node (lf 6241853521) (lf 122607894986788) (lf 6241853521) (lf 6241853521)) (node (lf 3293443) (lf 9002758782482003574796) (lf 3293443) (lf 3293443))) (node (node (lf 1318945) (lf 7379508356586416799760) (lf 1318945) (lf 1318945)) (node (lf 57729796874311) (lf 9298140896832749518900) (lf 57729796874311) (lf 57729796874311)) (node (lf 7181262891) (lf 122607895380024) (lf 7181262891) (lf 7181262891)) (node (lf 3440961) (lf 7969885233938512265236) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 107212047581200) (lf 990910671452045348) (lf 1409392645)) (node (lf 1581201) (lf 1135006070465789976) (lf 1581201) (lf 1581201)) (node (lf 63227757764691) (lf 1080973869248577608) (lf 63227757764691) (lf 63227757764691)) (node (lf 13724936101522781798452) (lf 97859890610184) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 9731956875) (lf 1080971124630487086) (lf 9002839868166017318962) (lf 9731956875)) (node (lf 101717107957911) (lf 864791188308672540) (lf 101717107957911) (lf 101717107957911)) (node (lf 48933972287513) (lf 12818645000) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304224653533) (lf 972888576092618760) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 48929945329673) (lf 119857706909780) (lf 972888576092667978) (lf 48929945329673)) (node (lf 1153027620231119008) (lf 927837186387722286) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925349) (lf 12818645028) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 8117540246923703418892) (lf 3293461) (lf 3293461))) (node (node (lf 417827) (lf 7600896307069098344464) (lf 417827) (lf 417827)) (node (lf 119310502125765) (lf 8855337975369133785142) (lf 119310502125765) (lf 119310502125765)) (node (lf 1639371844329750628) (lf 1004421477447696454) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3457353) (lf 9002956945263654748180) (lf 3457353) (lf 3457353)))) (node (node (node (lf 11208417415) (lf 10938974232) (lf 9002776811174164250662) (lf 11208417415)) (node (lf 133602945179827) (lf 105558753935384) (lf 133602945179827) (lf 133602945179827)) (node (lf 48933972369477) (lf 1080981572004216918) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023639) (lf 891803990382395400) (lf 2023639) (lf 2023639))) (node (node (lf 10035389081661512728584) (lf 878307492667850806) (lf 882806689014251576) (lf 10035389081661512728584)) (node (lf 4362543157) (lf 963875879145439260) (lf 4362543157) (lf 4362543157)) (node (lf 138003542139083) (lf 1004423672578670604) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 1062968266563715080) (lf 2105591) (lf 2105591))) (node (node (lf 12550627467) (lf 927820693310210064) (lf 1062970465587003472) (lf 12550627467)) (node (lf 112713432342661) (lf 837768492375031860) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 1062972118746890278) (lf 7315726437) (lf 7315726437)) (node (lf 3260709) (lf 990873288056274964) (lf 3260709) (lf 3260709))) (node (node (lf 3825524773) (lf 8855337954478412857360) (lf 3825524773) (lf 3825524773)) (node (lf 113813212455051) (lf 9298023806540972556346) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906676941) (lf 122610311200848) (lf 15906676941) (lf 15906676941)) (node (lf 3359067) (lf 91266444738596) (lf 3359067) (lf 3359067)))) (node (node (node (lf 5033517067) (lf 138549404860440) (lf 8707745999584586399782) (lf 5033517067)) (node (lf 3557187621) (lf 138552156323864) (lf 3557187621) (lf 3557187621)) (node (lf 51132995510293) (lf 1080983764853276756) (lf 51132995510293) (lf 51132995510293)) (node (lf 135256306548920) (lf 882803388063301640) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 12013756563) (lf 112163072270400) (lf 7969885260326791331908) (lf 12013756563)) (node (lf 855786745484361882) (lf 138552156323868) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 51133398294557) (lf 1004418175557320724) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067521) (lf 801717702841630732) (lf 8658067521) (lf 8658067521))) (node (node (lf 10551816850932691550222) (lf 981863889643995152) (lf 9003074078436385194076) (lf 10551816850932691550222)) (node (lf 127008023060679) (lf 8855337974269622157364) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 1004418177570586674) (lf 7047274535) (lf 7047274535)) (node (lf 3162419) (lf 7231925398996240449556) (lf 3162419) (lf 3162419))) (node (node (lf 10994736874783047434250) (lf 9298239956233342550032) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 130305886822541) (lf 7896107289032050409536) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040714415) (lf 1062972122370768988) (lf 16040714415) (lf 16040714415)) (node (lf 3309923) (lf 101160438923300) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 90117) (lf 3260781) (lf 1098979471933243428) (lf 90117)) (node (lf 12550758539) (lf 105557411463192) (lf 12550758539) (lf 12550758539)) (node (lf 1062970472097464460) (lf 963882483328925760) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722695761) (lf 134155384815720) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476787339) (lf 100066497314844) (lf 91266445082662) (lf 11476787339)) (node (lf 64324987412501) (lf 117653516222488) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400518164) (lf 122609103093823) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8255332443) (lf 1098976173398310920) (lf 8255332443) (lf 8255332443))) (node (node (lf 46730922074131) (lf 105564055699520) (lf 9002920942854914785348) (lf 46730922074131)) (node (lf 4362559541) (lf 119852807913500) (lf 4362559541) (lf 4362559541)) (node (lf 68725718556701) (lf 1062954525352886292) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050865) (lf 990868890009763852) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826977) (lf 6862972500923845558288) (lf 1826977) (lf 1826977)) (node (lf 8486466157489772093634) (lf 981896881033134132) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577781927) (lf 122607492726834) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 9002812830075578630164) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204363) (lf 3252619) (lf 115454224498724) (lf 1204363)) (node (lf 11745419407) (lf 963865983540641816) (lf 11745419407) (lf 11745419407)) (node (lf 5436465225) (lf 112163608494152) (lf 5436465225) (lf 5436465225)) (node (lf 16443662547) (lf 828743699054886920) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731940485) (lf 138549404860444) (lf 909820590197129258) (lf 9731940485)) (node (lf 134152768102578) (lf 819754091852234780) (lf 134152768102578) (lf 134152768102578)) (node (lf 9076798002144061472918) (lf 122608700391432) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8658067549) (lf 107759119400968) (lf 8658067549) (lf 8658067549))) (node (node (lf 3691192343) (lf 981894683016511560) (lf 1062957271447568452) (lf 3691192343)) (node (lf 516151) (lf 8855274920576303972398) (lf 516151) (lf 516151)) (node (lf 1585337443753328672) (lf 111063492804644) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3178765) (lf 7748515293456293724172) (lf 3178765) (lf 3178765))) (node (node (lf 2214797329) (lf 8043591143241168617488) (lf 2214797329) (lf 2214797329)) (node (lf 48933703852101) (lf 8855274924974350483510) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943819) (lf 122608700489796) (lf 16040943819) (lf 16040943819)) (node (lf 3178821) (lf 7969903248337021779988) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 810727101253836816) (lf 129749620686884) (lf 4630814725)) (node (lf 1466419) (lf 1080963973643681816) (lf 1466419) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 8855419050058031251528) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549875) (lf 5369004040) (lf 16980549875) (lf 16980549875))) (node (node (lf 11745222791) (lf 864790095440904244) (lf 990889780731052082) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 864793387331960860) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278219) (lf 134155384815624) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606910172) (lf 120952453726216) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 84628054252200188107210772) (lf 1135024764781297750) (lf 9003002010946742485066) (lf 84628054252200188107210772)) (node (lf 680003) (lf 1135002771931168814) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 134155384815652) (lf 1990887) (lf 1990887)) (node (lf 3490073) (lf 1098955282677825548) (lf 3490073) (lf 3490073))) (node (node (lf 1368103) (lf 918839886764048400) (lf 1368103) (lf 1368103)) (node (lf 14497161414) (lf 963870381587464246) (lf 14497161414) (lf 14497161414)) (node (lf 132507057873101) (lf 1099000917913403462) (lf 132507057873101) (lf 132507057873101)) (node (lf 3359055) (lf 9003001981259928535060) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1677795335) (lf 102265520603160) (lf 8117369124431514189862) (lf 1677795335)) (node (lf 133603213598867) (lf 112163608395800) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995624981) (lf 963883575726997582) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781943) (lf 91266444738568) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 1135007172595253302) (lf 945857082321141816) (lf 1204243)) (node (lf 12416639157) (lf 927851479636181020) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855771) (lf 122605478903828) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056431) (lf 134148204068872) (lf 2056431) (lf 2056431))) (node (node (lf 1946329101) (lf 1134986279256260624) (lf 8117540285406610391122) (lf 1946329101)) (node (lf 8412634141899923931268) (lf 918839889179967540) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693637) (lf 891817740988891178) (lf 7315693637) (lf 7315693637)) (node (lf 3162411) (lf 7231871355800711905300) (lf 3162411) (lf 3162411))) (node (node (lf 7046750217) (lf 927820693713305616) (lf 7046750217) (lf 7046750217)) (node (lf 8634004080183119200394) (lf 112162668970042) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584210991) (lf 1004423677276291154) (lf 7584210991) (lf 7584210991)) (node (lf 3318163) (lf 93463857414180) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 90119) (lf 3375473) (lf 972885277557686308) (lf 90119)) (node (lf 1941675) (lf 5637373976) (lf 1941675) (lf 1941675)) (node (lf 61028331806791) (lf 927847081992372288) (lf 61028331806791) (lf 61028331806791)) (node (lf 13577380161132323209296) (lf 747674506507681800) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13624500363) (lf 105564055535644) (lf 972868785957175334) (lf 13624500363)) (node (lf 31339638464533) (lf 1080981565829988376) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426781003847) (lf 122605478772744) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599019) (lf 101160438923272) (lf 16980599019) (lf 16980599019))) (node (node (lf 46732801155093) (lf 981890282822516800) (lf 107759119499332) (lf 46732801155093)) (node (lf 8389091381) (lf 1135026961187029020) (lf 8389091381) (lf 8389091381)) (node (lf 16913244378) (lf 105014500835364) (lf 16913244378) (lf 16913244378)) (node (lf 3162371) (lf 6567788564747913576460) (lf 3162371) (lf 3162371))) (node (node (lf 1826971) (lf 7600842263873569800208) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 8043708256622689763380) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584161895) (lf 1004411580903374904) (lf 7584161895) (lf 7584161895)) (node (lf 3244349) (lf 9002839851673342902292) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1597587) (lf 3391869) (lf 129749620490276) (lf 1597587)) (node (lf 131403384971431) (lf 837768490630152216) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843434513) (lf 927851480038883400) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315731) (lf 972858889278226440) (lf 16846315731) (lf 16846315731))) (node (node (lf 918813498284261508) (lf 819750800632234030) (lf 93465468338218) (lf 918813498284261508)) (node (lf 1499191) (lf 112162266054684) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 122609103093768) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389501021) (lf 972886377069330440) (lf 8389501021) (lf 8389501021))) (node (node (lf 14429642899) (lf 13691543636) (lf 972886377069412422) (lf 14429642899)) (node (lf 1564855) (lf 9298023799943902789678) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 14965932068) (lf 876645) (lf 876645)) (node (lf 3375377) (lf 891789697402585100) (lf 3375377) (lf 3375377))) (node (node (lf 270353) (lf 7084369458605781860368) (lf 270353) (lf 270353)) (node (lf 48933166948361) (lf 7600923349557583544374) (lf 48933166948361) (lf 48933166948361)) (node (lf 15772246187) (lf 107764958167108) (lf 15772246187) (lf 15772246187)) (node (lf 3293509) (lf 990873288056635412) (lf 3293509) (lf 3293509)))) (node (node (node (lf 107762072780933) (lf 837759150552727568) (lf 7231889380094826070054) (lf 107762072780933)) (node (lf 63225610002451) (lf 102260219002904) (lf 63225610002451) (lf 63225610002451)) (node (lf 133605361344659) (lf 981897982155374670) (lf 133605361344659) (lf 133605361344659)) (node (lf 16980549813) (lf 6979616776) (lf 16980549813) (lf 16980549813))) (node (node (lf 1187857) (lf 1080962877555081268) (lf 7969939293626715226162) (lf 1187857)) (node (lf 1515577) (lf 963872580610506780) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191374922) (lf 1004393985764278284) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1056887) (lf 972892974139195400) (lf 1056887) (lf 1056887))) (node (node (lf 1269787) (lf 783705503086870544) (lf 115455700910160) (lf 1269787)) (node (lf 1728707) (lf 7379517383576880857140) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 1004413778718703654) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 828743699055018004) (lf 3408159) (lf 3408159))) (node (node (lf 127005338427527) (lf 8043645186436697161744) (lf 127005338427527) (lf 127005338427527)) (node (lf 50033081278475) (lf 9298239977124063477814) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104396091621) (lf 1004423676739420234) (lf 139104396091621) (lf 139104396091621)) (node (lf 3277139) (lf 801731996492808228) (lf 3277139) (lf 3277139)))) (node (node (node (lf 40133852274697) (lf 109964249595928) (lf 7969822193439333613606) (lf 40133852274697)) (node (lf 8929061900174174208146) (lf 1080973869248479256) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133264076869) (lf 8855401038958056620110) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577667257) (lf 882798990016725000) (lf 16577667257) (lf 16577667257))) (node (node (lf 5570453523) (lf 900827140340645946) (lf 1062950674377605176) (lf 5570453523)) (node (lf 1531963) (lf 1080973869248479260) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 860285395295158292) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023647) (lf 7231790286609372577804) (lf 2023647) (lf 2023647))) (node (node (lf 85837127537679366701088780) (lf 837748699420655632) (lf 1062964968028962898) (lf 85837127537679366701088780)) (node (lf 47834058006599) (lf 8043645206227906461748) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778560549) (lf 105014769811498) (lf 6778560549) (lf 6778560549)) (node (lf 3326251) (lf 8117315071340380995604) (lf 3326251) (lf 3326251))) (node (node (lf 7046897673) (lf 9298086833846011674640) (lf 7046897673) (lf 7046897673)) (node (lf 130305886871749) (lf 9298086856935755857978) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194343) (lf 1098993770618060882) (lf 16175194343) (lf 16175194343)) (node (lf 3473761) (lf 882803388063301668) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1098986069003108388) (lf 1106053)) (node (lf 1433647) (lf 138546786828312) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 981890277923520576) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541484) (lf 972854491231649800) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9887580933094851559428) (lf 113260637044764) (lf 1062940778773151782) (lf 9887580933094851559428)) (node (lf 7852171301) (lf 1135039055815114776) (lf 7852171301) (lf 7852171301)) (node (lf 12618104419557713690646) (lf 122606686879752) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16846315707) (lf 101162049536008) (lf 16846315707) (lf 16846315707))) (node (node (lf 83418980840616371454885892) (lf 1135012670153392192) (lf 945863680867319876) (lf 83418980840616371454885892)) (node (lf 8389140509) (lf 7379508373079091216430) (lf 8389140509) (lf 8389140509)) (node (lf 1827035) (lf 105015306240036) (lf 1827035) (lf 1827035)) (node (lf 3227907) (lf 7969741114352389636108) (lf 3227907) (lf 3227907))) (node (node (lf 1564815) (lf 9297942718657935556624) (lf 1564815) (lf 1564815)) (node (lf 57729259987013) (lf 1080962874132299828) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 1004418177973239864) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 8117450179329202356244) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 115455700910116) (lf 1409359877)) (node (lf 1974447) (lf 98961684070424) (lf 1974447) (lf 1974447)) (node (lf 7583965201) (lf 9298086864632337252424) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 1098959680723648520) (lf 2007157) (lf 2007157))) (node (node (lf 5301739535) (lf 864786796906020910) (lf 8117540263416377835562) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 1080962874132037660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106505241) (lf 118760074313736) (lf 48934106505241) (lf 48934106505241)) (node (lf 139105067180253) (lf 1098987168514752520) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 963870385950048390) (lf 113255335444515) (lf 8707854103567829532742) (lf 963870385950048390)) (node (lf 12953526433) (lf 112161863663662) (lf 12953526433) (lf 12953526433)) (node (lf 942115) (lf 122610042732580) (lf 942115) (lf 942115)) (node (lf 3522833) (lf 8117513225325939146764) (lf 3522833) (lf 3522833))) (node (node (lf 303139) (lf 9297978747454954586128) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 918844287360761910) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930661) (lf 1004413780866187334) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293511) (lf 7969939277134040809492) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4765048839) (lf 112161125957648) (lf 8117333095634495160358) (lf 4765048839)) (node (lf 92487031319405306755432466) (lf 900825483422728216) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1089990970752647314) (lf 131955086458964) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986667575) (lf 801731996492808200) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035172900632860393480) (lf 837769597188259894) (lf 1098976173398753330) (lf 10035172900632860393480)) (node (lf 4362543159) (lf 112163071459356) (lf 4362543159) (lf 4362543159)) (node (lf 121510733439179) (lf 122604942393356) (lf 121510733439179) (lf 121510733439179)) (node (lf 974959) (lf 1098993765584617480) (lf 974959) (lf 974959))) (node (node (lf 6107389979) (lf 864770297587499024) (lf 1062968266563715152) (lf 6107389979)) (node (lf 97926681115941660810297348) (lf 7084387492795500675124) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1597603) (lf 1004423674323501094) (lf 1597603) (lf 1597603)) (node (lf 3522847) (lf 81369229459476) (lf 3522847) (lf 3522847))) (node (node (lf 1035923583015338118) (lf 7600959357463881646096) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175328519691862294538) (lf 864793388674187322) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980517101) (lf 1099000918181838922) (lf 16980517101) (lf 16980517101)) (node (lf 3408215) (lf 91264834125860) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1138699) (lf 117658683621400) (lf 7969876236634862157862) (lf 1138699)) (node (lf 31339638579237) (lf 117661435084824) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972254741) (lf 981902372551442516) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248755897) (lf 945849385739436040) (lf 17248755897) (lf 17248755897))) (node (node (lf 14161191059) (lf 1135009371618508858) (lf 990893080071340088) (lf 14161191059)) (node (lf 138001260109995) (lf 117661435084828) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369947) (lf 1004411578487455764) (lf 8389369947) (lf 8389369947)) (node (lf 9445859000902036996286) (lf 666609717644263436) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 221199) (lf 927820693310242832) (lf 1098997064119681112) (lf 221199)) (node (lf 118211393167559) (lf 7600959377255090946100) (lf 118211393167559) (lf 118211393167559)) (node (lf 134156258156740) (lf 882810542271004722) (lf 134156258156740) (lf 134156258156740)) (node (lf 3457327) (lf 6567806583544469602324) (lf 3457327) (lf 3457327))) (node (node (lf 1400875) (lf 1134986279256752144) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 918844288031850560) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943791) (lf 122610042863704) (lf 16040943791) (lf 16040943791)) (node (lf 3162467) (lf 97863514603556) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597573) (lf 3228021) (lf 111056043720740) (lf 1597573)) (node (lf 11142328850567594819598) (lf 900815587817930776) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 999912930287337614) (lf 8855419045659984740416) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986896979) (lf 81366276538376) (lf 7986896979) (lf 7986896979))) (node (node (lf 1206980094170578948) (lf 119857706909724) (lf 882798990822244394) (lf 1206980094170578948)) (node (lf 134702591025331) (lf 112161863352348) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116164807) (lf 122607492284424) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 107757508788232) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 98966046916740) (lf 927851487487967304) (lf 8707836088069808390212) (lf 98966046916740)) (node (lf 1423205655862738972) (lf 819750795330633774) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 8657805393) (lf 107764957872164) (lf 8657805393) (lf 8657805393)) (node (lf 3318163) (lf 801717706465624076) (lf 3318163) (lf 3318163))) (node (node (lf 2214830105) (lf 918833289694183440) (lf 2214830105) (lf 2214830105)) (node (lf 44535120453641) (lf 9298239976024551850036) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 1098983324787834936) (lf 16040960235) (lf 16040960235)) (node (lf 3473729) (lf 8117459186528457113620) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 89619861569552) (lf 118754235842596) (lf 2483134469)) (node (lf 1974465) (lf 864791188308672536) (lf 1974465) (lf 1974465)) (node (lf 50033483997203) (lf 1135017065582329928) (lf 50033483997203) (lf 50033483997203)) (node (lf 13724936101522781667380) (lf 101158828146696) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 9731956871) (lf 1135002774548742190) (lf 882803388868755506) (lf 9731956871)) (node (lf 135802102669491) (lf 112162400288796) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973286937) (lf 14966128648) (lf 5973286937) (lf 5973286937)) (node (lf 139104664527069) (lf 111057654333448) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 48932092846101) (lf 119859854393428) (lf 990902974870585418) (lf 48932092846101)) (node (lf 1597507) (lf 9298086850338686091310) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 14966128676) (lf 1990885) (lf 1990885)) (node (lf 3326229) (lf 972854492306014220) (lf 3326229) (lf 3326229))) (node (node (lf 1368227) (lf 837748701165731856) (lf 1368227) (lf 1368227)) (node (lf 118760746303684) (lf 112162400534582) (lf 118760746303684) (lf 118760746303684)) (node (lf 1639378441600868458) (lf 1004423676470984774) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3162443) (lf 8117540251321749930004) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 13086457880) (lf 7231925408891845099558) (lf 13355901063)) (node (lf 102816485367955) (lf 963875879145439256) (lf 102816485367955) (lf 102816485367955)) (node (lf 64327403610195) (lf 1135024767532761174) (lf 64327403610195) (lf 64327403610195)) (node (lf 2023607) (lf 91264834125832) (lf 2023607) (lf 2023607))) (node (node (lf 10035389081661512712200) (lf 900827140072210486) (lf 891813886658396216) (lf 10035389081661512712200)) (node (lf 35737953542169) (lf 981890277923356700) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733373595) (lf 105012756545548) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 1098997064119549960) (lf 2105583) (lf 2105583))) (node (node (lf 14698111115) (lf 79170474541072) (lf 1098999263142838352) (lf 14698111115)) (node (lf 125907571875973) (lf 7896044232040197341236) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852597349) (lf 1099000915765919782) (lf 7852597349) (lf 7852597349)) (node (lf 3309861) (lf 81370840072212) (lf 3309861) (lf 3309861))) (node (node (lf 2617548809) (lf 9298059812248247402512) (lf 2617548809) (lf 2617548809)) (node (lf 120410282221707) (lf 918844287629197370) (lf 120410282221707) (lf 120410282221707)) (node (lf 16980484301) (lf 12818645072) (lf 16980484301) (lf 16980484301)) (node (lf 3391835) (lf 1062940778772611108) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9597722763) (lf 95668450738204) (lf 9002893904764476096550) (lf 9597722763)) (node (lf 3557187605) (lf 113255335444504) (lf 3557187605) (lf 3557187605)) (node (lf 64327672045589) (lf 1135026961187029076) (lf 64327672045589) (lf 64327672045589)) (node (lf 140753998905528) (lf 891810587452260360) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 14161240211) (lf 112163071483968) (lf 8117459212916736180292) (lf 14161240211)) (node (lf 1126004372998078634) (lf 113255335444508) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725718605853) (lf 1004421474092253204) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056881) (lf 828739301008506892) (lf 1056881) (lf 1056881))) (node (node (lf 1319067) (lf 1080943082922541072) (lf 1099008059235991656) (lf 1319067)) (node (lf 118210990497927) (lf 9298059832039456702516) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 972882534818578482) (lf 6912794663) (lf 6912794663)) (node (lf 3227955) (lf 801722102901522452) (lf 3227955) (lf 3227955))) (node (node (lf 10994736881380117200906) (lf 95660598853656) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306960629901) (lf 8855337980866691924032) (lf 130306960629901) (lf 130306960629901)) (node (lf 8855513644349823500462) (lf 1099000919389798492) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342691) (lf 972878680487821348) (lf 3342691) (lf 3342691)))))) (node (node (node (node (node (lf 155653) (lf 3309933) (lf 891820483057057828) (lf 155653)) (node (lf 15772115115) (lf 109955994845208) (lf 15772115115) (lf 15772115115)) (node (lf 1062970472097415308) (lf 981896881838440512) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13577380161132323242088) (lf 1099008066416705644) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624270987) (lf 107214597963804) (lf 945847188192903206) (lf 13624270987)) (node (lf 3825639461) (lf 119852807913496) (lf 3825639461) (lf 3825639461)) (node (lf 1761367) (lf 105012755791880) (lf 1761367) (lf 1761367)) (node (lf 8255266907) (lf 882806686598234120) (lf 8255266907) (lf 8255266907))) (node (node (lf 29139004497941) (lf 107215269298240) (lf 945863679390908484) (lf 29139004497941)) (node (lf 4362559517) (lf 131948912214044) (lf 4362559517) (lf 4362559517)) (node (lf 139103053766861) (lf 1062972117538930708) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249050817) (lf 76972793561100) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269911) (lf 7084333429808762830864) (lf 1269911) (lf 1269911)) (node (lf 7896134315035445444742) (lf 1080976072835465268) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15503777959) (lf 1098983324385181746) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 828743700665794580) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3449251) (lf 118753162035236) (lf 1335435)) (node (lf 16040452263) (lf 1080959575597105176) (lf 16040452263) (lf 16040452263)) (node (lf 62127843434569) (lf 963882483865796680) (lf 62127843434569) (lf 62127843434569)) (node (lf 16443662515) (lf 882786895388639240) (lf 16443662515) (lf 16443662515))) (node (node (lf 112709673787525) (lf 138551552344092) (lf 945849385739747370) (lf 112709673787525)) (node (lf 1098979476296319124) (lf 837768490630152220) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798001593970114710) (lf 108864469516296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366109) (lf 1062957271447273480) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838675991) (lf 1080973874818842696) (lf 1098986069003403332) (lf 5838675991)) (node (lf 516143) (lf 918839888777314350) (lf 516143) (lf 516143)) (node (lf 1585337443753263136) (lf 122609103093796) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3244301) (lf 7969876222341210996748) (lf 3244301) (lf 3244301))) (node (node (lf 4362346521) (lf 8855247882485865283600) (lf 4362346521) (lf 4362346521)) (node (lf 57729796874309) (lf 9297996782744185028662) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 1004418178778546244) (lf 16040943787) (lf 16040943787)) (node (lf 3195205) (lf 9002920916466635718676) (lf 3195205) (lf 3195205)))) (node (node (node (lf 10000375941) (lf 810737552788455440) (lf 134148204068900) (lf 10000375941)) (node (lf 32439284441139) (lf 1135007169977434136) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020455122562727954) (lf 9298239987019668127816) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662517) (lf 115454224138248) (lf 16443662517) (lf 16443662517))) (node (node (lf 13892706439) (lf 900827139937992756) (lf 97863514849330) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 900822184887795740) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 67626206978131) (lf 1004384090159480844) (lf 67626206978131) (lf 67626206978131)) (node (lf 1139548161054703836) (lf 6979977224) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 84628054252196339615170568) (lf 1135026963804553306) (lf 1062960569982451786) (lf 84628054252196339615170568)) (node (lf 1614019) (lf 9298239972726016966702) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1004400584578973734) (lf 1892547) (lf 1892547)) (node (lf 3391773) (lf 747678904554389524) (lf 3391773) (lf 3391773))) (node (node (lf 3691372583) (lf 7600923328666862616592) (lf 3691372583) (lf 3691372583)) (node (lf 14497161412) (lf 1080963973643927606) (lf 14497161412) (lf 14497161412)) (node (lf 16175177963) (lf 122609103142986) (lf 16175177963) (lf 16175177963)) (node (lf 3457359) (lf 1062930883168501780) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1140924421) (lf 105557411520536) (lf 8707664934791293583398) (lf 1140924421)) (node (lf 6863008549520194945170) (lf 927851479636181016) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327135158341) (lf 981897974504915022) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577650871) (lf 1062940778772611080) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 1135014320695902262) (lf 972878680488017976) (lf 1543675923)) (node (lf 12953526455) (lf 109956800512028) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675210) (lf 1004393986301149204) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056415) (lf 1099008059235991560) (lf 2056415) (lf 2056415))) (node (node (lf 51129237020685) (lf 783705503086903312) (lf 9002984000946279481426) (lf 51129237020685)) (node (lf 1026930679425286276) (lf 7600923348458071916596) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693605) (lf 972882534281707562) (lf 7315693605) (lf 7315693605)) (node (lf 3244331) (lf 747678907372978196) (lf 3244331) (lf 3244331))) (node (node (lf 3825508361) (lf 7896134284241535614992) (lf 3825508361) (lf 3825508361)) (node (lf 8634058123378647646346) (lf 1080976073238118458) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449960495) (lf 115461539561554) (lf 7449960495) (lf 7449960495)) (node (lf 3375457) (lf 972870983906312228) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 155655) (lf 3408241) (lf 990899676335603748) (lf 155655)) (node (lf 15906201741) (lf 117653515763736) (lf 15906201741) (lf 15906201741)) (node (lf 44535523106831) (lf 8855365002464456196160) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577380161132188991568) (lf 828739301008310280) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 7453250302387237781643) (lf 107215269134364) (lf 990883184466690086) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 1135024762163740696) (lf 64325255864357) (lf 64325255864357)) (node (lf 47834326425623) (lf 12818087944) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599003) (lf 945857082320945160) (lf 16980599003) (lf 16980599003))) (node (node (lf 46732801187861) (lf 981891934036115520) (lf 1098986069003206724) (lf 46732801187861)) (node (lf 8389091357) (lf 1135039055815114780) (lf 8389091357) (lf 8389091357)) (node (lf 138553297944780) (lf 122606686879780) (lf 138553297944780) (lf 138553297944780)) (node (lf 3187075) (lf 6789149493632830849036) (lf 3187075) (lf 3187075))) (node (node (lf 1237135) (lf 783705505637187600) (lf 1237135) (lf 1237135)) (node (lf 1646665) (lf 8855364995867386429492) (lf 1646665) (lf 1646665)) (node (lf 7584161893) (lf 1004413779926663224) (lf 7584161893) (lf 7584161893)) (node (lf 3277117) (lf 882786896194338836) (lf 3277117) (lf 3277117)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 134148203872292) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 864790088797028376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583965257) (lf 7896134315027861192776) (lf 7583965257) (lf 7583965257)) (node (lf 16846315699) (lf 990873288056143880) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140973579) (lf 878301994572759086) (lf 1062942977796210730) (lf 1140973579)) (node (lf 31339772796967) (lf 98961684070428) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106603545) (lf 12818448392) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672658419804) (lf 990900775847247880) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159239) (lf 119860458373155) (lf 108858631127110) (lf 12282159239)) (node (lf 1564847) (lf 918844286823890990) (lf 1564847) (lf 1564847)) (node (lf 942181) (lf 115461539381284) (lf 942181) (lf 942181)) (node (lf 3440913) (lf 945832893065330700) (lf 3440913) (lf 3440913))) (node (node (lf 532513) (lf 7379517363785671557136) (lf 532513) (lf 532513)) (node (lf 57729259970569) (lf 864791189650931766) (lf 57729259970569) (lf 57729259970569)) (node (lf 9224444023324234301610) (lf 122608700686404) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342661) (lf 81370840432660) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1105927) (lf 864780748316999696) (lf 7453250308979743342630) (lf 1105927)) (node (lf 63225878437907) (lf 963872580610506776) (lf 63225878437907) (lf 63225878437907)) (node (lf 1089990970954113218) (lf 1080977173957705806) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16443547829) (lf 129749620129800) (lf 16443547829) (lf 16443547829))) (node (node (lf 9346855575561) (lf 1080971125033140276) (lf 9002956961756329164850) (lf 9346855575561)) (node (lf 35737953558581) (lf 1080966172666970140) (lf 35737953558581) (lf 35737953558581)) (node (lf 12765696388745191374874) (lf 1004400582834143244) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1056879) (lf 990907372917112840) (lf 1056879) (lf 1056879))) (node (node (lf 3959660571) (lf 810727101253746704) (lf 1098993765584617552) (lf 3959660571)) (node (lf 1613893) (lf 819754093865517108) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 122606687223846) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 882786895388770324) (lf 3440927) (lf 3440927))) (node (node (lf 127005875298439) (lf 8855301925681393827856) (lf 127005875298439) (lf 127005875298439)) (node (lf 58829979607051) (lf 7379562422871689527354) (lf 58829979607051) (lf 58829979607051)) (node (lf 132507057823949) (lf 111063493050442) (lf 132507057823949) (lf 132507057823949)) (node (lf 3293523) (lf 828753594659684388) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4899086345) (lf 13691543576) (lf 8117396146029278461990) (lf 4899086345)) (node (lf 8929061901273685835922) (lf 1135017065582231576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672078421) (lf 8855419053356566134862) (lf 64327672078421) (lf 64327672078421)) (node (lf 17248985305) (lf 891806189405683720) (lf 17248985305) (lf 17248985305))) (node (node (lf 10134659219) (lf 112162669617210) (lf 1098979471933440056) (lf 10134659219)) (node (lf 3959840811) (lf 1135017065582231580) (lf 3959840811) (lf 3959840811)) (node (lf 9224371956382669815962) (lf 1004400583371014164) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023615) (lf 666609716033650700) (lf 2023615) (lf 2023615))) (node (node (lf 270359) (lf 864770297587531792) (lf 1098993765584797778) (lf 270359)) (node (lf 47834057990151) (lf 8855301945472603127860) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443613413) (lf 1098983323848310826) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 747678908983590932) (lf 3359023) (lf 3359023))) (node (node (lf 1333096278577676296) (lf 963849490866536464) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 112713566560397) (lf 1080966172667183162) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194319) (lf 1099000918718709842) (lf 16175194319) (lf 16175194319)) (node (lf 3490145) (lf 97861903990820) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138821) (lf 3506545) (lf 108857020432420) (lf 1138821)) (node (lf 11142112669538808283150) (lf 810743593928343576) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 113813078204559) (lf 1080969471202066496) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 990868890009567240) (lf 1990771) (lf 1990771))) (node (node (lf 9887580933094851559428) (lf 10939432988) (lf 1098969576328986662) (lf 9887580933094851559428)) (node (lf 7852171285) (lf 810743593928343580) (lf 7852171285) (lf 7852171285)) (node (lf 119311441748167) (lf 105014769303560) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250203) (lf 1062950674377408520) (lf 16846250203) (lf 16846250203))) (node (node (lf 98966046916740) (lf 1135014321366990912) (lf 9002956971651933814852) (lf 98966046916740)) (node (lf 8389042205) (lf 810743596075876398) (lf 8389042205) (lf 8389042205)) (node (lf 1827031) (lf 122607492284452) (lf 1827031) (lf 1827031)) (node (lf 3252619) (lf 8117315066942334484492) (lf 3252619) (lf 3252619))) (node (node (lf 1826959) (lf 6862999522521609830416) (lf 1826959) (lf 1826959)) (node (lf 40136939708425) (lf 1135006070466052148) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742795) (lf 1004423675531460664) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 882786897804951572) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 1062964968028782628) (lf 2483101701)) (node (lf 12953444497) (lf 963869282075574296) (lf 12953444497) (lf 12953444497)) (node (lf 1728595) (lf 963880277192114248) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 91262015537160) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3154239499) (lf 878307492130979886) (lf 1098971775352242218) (lf 3154239499)) (node (lf 93696104730989123407757334) (lf 1135006070465789980) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385289) (lf 122610042732552) (lf 5973385289) (lf 5973385289)) (node (lf 141304224719085) (lf 111056043720712) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 48929945346069) (lf 1080977173353726030) (lf 1062958370959196230) (lf 48929945346069)) (node (lf 17248559289) (lf 1080976072432812078) (lf 17248559289) (lf 17248559289)) (node (lf 106994141370981130044981282) (lf 120959097602084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178773) (lf 945832894541742092) (lf 3178773) (lf 3178773))) (node (node (lf 319523) (lf 7084387473004291375120) (lf 319523) (lf 319523)) (node (lf 57730333745161) (lf 900819986669961270) (lf 57730333745161) (lf 57730333745161)) (node (lf 13429788193594314408036) (lf 122608834707526) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342663) (lf 8117513229723985657876) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208351879) (lf 1080971122617221136) (lf 765703203097755686) (lf 11208351879)) (node (lf 102816619602099) (lf 112163071459352) (lf 102816619602099) (lf 102816619602099)) (node (lf 8929206034056095482002) (lf 138552156323924) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023667) (lf 828753594659684360) (lf 2023667) (lf 2023667))) (node (node (lf 10035389073414974177288) (lf 878304194132918326) (lf 7305793459875714990136) (lf 10035389073414974177288)) (node (lf 35737953558553) (lf 927847081589604380) (lf 35737953558553) (lf 35737953558553)) (node (lf 138003542139091) (lf 1004418175020449804) (lf 138003542139091) (lf 138003542139091)) (node (lf 14093889000144529899582) (lf 990910671452045320) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12550627475) (lf 900799095143333904) (lf 1098997064119550032) (lf 12550627475)) (node (lf 11953940565910645915652) (lf 7379535397975390371892) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8929278100447367282850) (lf 105014501376038) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 945837291111481364) (lf 3178789) (lf 3178789))) (node (node (lf 1035927981061849222) (lf 900799095949033488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 7896071256936496496698) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177933) (lf 122609640030288) (lf 16175177933) (lf 16175177933)) (node (lf 3424599) (lf 972868784883023908) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2885787659) (lf 117660831105048) (lf 8117450189224807006246) (lf 2885787659)) (node (lf 31339638579221) (lf 119860458373144) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610133) (lf 1080981565829988436) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753999134936) (lf 93465468026888) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 12013723795) (lf 900827140743299136) (lf 9003002001051137835064) (lf 12013723795)) (node (lf 138001260109979) (lf 119860458373148) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241869853) (lf 1004413777510744084) (lf 6241869853) (lf 6241869853)) (node (lf 8658067569) (lf 9002677717688710758412) (lf 8658067569) (lf 8658067569))) (node (node (lf 188431) (lf 79170474573840) (lf 1062970465587101788) (lf 188431)) (node (lf 127007486189767) (lf 900818887158333492) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 1004410480989077554) (lf 1892455) (lf 1892455)) (node (lf 3506479) (lf 765693307493105684) (lf 3506479) (lf 3506479))) (node (node (lf 10994520702000933650442) (lf 8855401004873196158992) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130306960629957) (lf 7600959383852160712768) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911055) (lf 1062972122102333528) (lf 16040911055) (lf 16040911055)) (node (lf 3195235) (lf 1098976173398310948) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 972888576092618788) (lf 1138823)) (node (lf 11745452199) (lf 112161863352344) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998050958) (lf 9298140903429819285568) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7718199347) (lf 747678904554258440) (lf 7718199347) (lf 7718199347))) (node (node (lf 1206980094371930116) (lf 119859854393372) (lf 7969876238833885413418) (lf 1206980094371930116)) (node (lf 134702322573461) (lf 927837185984806940) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571270) (lf 105015708942344) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072701) (lf 945863679390810120) (lf 2072701) (lf 2072701))) (node (node (lf 98966046916740) (lf 109964249694280) (lf 9002983993249698086980) (lf 98966046916740)) (node (lf 1423205656265392156) (lf 8855256906177794457646) (lf 1423205656265392156) (lf 1423205656265392156)) (node (lf 6241787937) (lf 122608700391460) (lf 6241787937) (lf 6241787937)) (node (lf 3326211) (lf 8707664920497642422284) (lf 3326211) (lf 3326211))) (node (node (lf 2214830097) (lf 7600869285471334072336) (lf 2214830097) (lf 2214830097)) (node (lf 57730333745223) (lf 7084387493895012302902) (lf 57730333745223) (lf 57730333745223)) (node (lf 16846266603) (lf 1099000916973879352) (lf 16846266603) (lf 16846266603)) (node (lf 3506497) (lf 891794097059708948) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 107212047613968) (lf 1098997064119549988) (lf 4630618117)) (node (lf 1974417) (lf 900819985864507416) (lf 1974417) (lf 1974417)) (node (lf 63228026216531) (lf 8043744296414825070664) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724904574675183108148) (lf 107756703219720) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 13892722831) (lf 819754099167117364) (lf 7969876243231931924530) (lf 13892722831)) (node (lf 101717107859607) (lf 100061195714588) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384969) (lf 129755190755336) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345131228) (lf 1098989367538040840) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 48932092846089) (lf 131954482479188) (lf 111057654382666) (lf 48932092846089)) (node (lf 565315) (lf 963865983540953134) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 129755190755364) (lf 1876163) (lf 1876163)) (node (lf 3375385) (lf 990868890815528972) (lf 3375385) (lf 3375385))) (node (node (lf 1400995) (lf 8855274904083629555728) (lf 1400995) (lf 1400995)) (node (lf 118760746303684) (lf 1080976072969682998) (lf 118760746303684) (lf 118760746303684)) (node (lf 1639378441399517284) (lf 108864469794886) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3195211) (lf 972858890352525332) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13356032135) (lf 95660598911000) (lf 7453286337776762372134) (lf 13356032135)) (node (lf 133603213615283) (lf 981890277923356696) (lf 133603213615283) (lf 133603213615283)) (node (lf 48933972369429) (lf 1080983771027472474) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880279) (lf 945847186716147720) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956877) (lf 107214598209590) (lf 7969885253729721565240) (lf 9731956877)) (node (lf 3825639449) (lf 1080969471201902620) (lf 3825639449) (lf 3825639449)) (node (lf 138003542139035) (lf 122604942589964) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105567) (lf 120953259130888) (lf 2105567) (lf 2105567))) (node (node (lf 14698373275) (lf 963849490866044944) (lf 129749620686928) (lf 14698373275)) (node (lf 125907840311429) (lf 8855274923874838855732) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258181) (lf 860288695306485802) (lf 7047258181) (lf 7047258181)) (node (lf 3326245) (lf 1062930883167944724) (lf 3326245) (lf 3326245))) (node (node (lf 7046750245) (lf 927853683088670736) (lf 7046750245) (lf 7046750245)) (node (lf 129206509461643) (lf 900822185693216826) (lf 129206509461643) (lf 129206509461643)) (node (lf 9298240007368016167116) (lf 14966128720) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3473755) (lf 1098969576328445988) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10403029131) (lf 107214061027356) (lf 7748542329347709157414) (lf 10403029131)) (node (lf 7852171315) (lf 963883575726948376) (lf 7852171315) (lf 7852171315)) (node (lf 64327135043605) (lf 1135039055815114836) (lf 64327135043605) (lf 64327135043605)) (node (lf 140753864687800) (lf 97861903990792) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 14161436819) (lf 112163273834560) (lf 891820485338775620) (lf 14161436819)) (node (lf 1126004372998078618) (lf 1080977167783411740) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8389369941) (lf 1004423673115541524) (lf 8389369941) (lf 8389369941)) (node (lf 8657969217) (lf 882782497342259212) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319063) (lf 1134986279256293392) (lf 1319063) (lf 1319063)) (node (lf 127007083520135) (lf 927853685504589876) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040911047) (lf 1004421476105519154) (lf 16040911047) (lf 16040911047)) (node (lf 3277107) (lf 7748434233061047418900) (lf 3277107) (lf 3277107))) (node (node (lf 12550791339) (lf 98959536390168) (lf 12550791339) (lf 12550791339)) (node (lf 1062970472097464516) (lf 9298059838636526469184) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1974385) (lf 129755190755432) (lf 1974385) (lf 1974385)) (node (lf 3211625) (lf 990893079265738788) (lf 3211625) (lf 3211625)))))) (node (node (node (node (node (lf 286725) (lf 3342701) (lf 107757508788260) (lf 286725)) (node (lf 8633913991695749628042) (lf 13690437656) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 1080976073640771648) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992464) (lf 666609712007053320) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11476885643) (lf 102265520603164) (lf 9002956955159259398182) (lf 11476885643)) (node (lf 3825639445) (lf 131948912214040) (lf 3825639445) (lf 3825639445)) (node (lf 48934106587207) (lf 122604941836296) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255135803) (lf 891813885987192840) (lf 8255135803) (lf 8255135803))) (node (node (lf 46731190542357) (lf 963875884313002048) (lf 972885277557784644) (lf 46731190542357)) (node (lf 8389140539) (lf 138546787287068) (lf 8389140539) (lf 8389140539)) (node (lf 138553297944780) (lf 1098983322371915796) (lf 138553297944780) (lf 138553297944780)) (node (lf 2105585) (lf 1098955282677268492) (lf 2105585) (lf 2105585))) (node (node (lf 1269903) (lf 7379481334988652527632) (lf 1269903) (lf 1269903)) (node (lf 8486430125394151096454) (lf 1135019268364009524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720617126) (lf 1099000916571226162) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506487) (lf 8117396136133673811988) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1597579) (lf 3187075) (lf 120952453726244) (lf 1597579)) (node (lf 16040452239) (lf 1135002771930857496) (lf 16040452239) (lf 16040452239)) (node (lf 7583965263) (lf 1080976074177642568) (lf 7583965263) (lf 7583965263)) (node (lf 16577880275) (lf 81369229328392) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758505101) (lf 810743601377476654) (lf 972870983906623530) (lf 13758505101)) (node (lf 134152566751380) (lf 864790088797028380) (lf 134152566751380) (lf 134152566751380)) (node (lf 1777753) (lf 122608834625544) (lf 1777753) (lf 1777753)) (node (lf 8389566573) (lf 1098986069003108360) (lf 8389566573) (lf 8389566573))) (node (node (lf 5838921751) (lf 113263389204558) (lf 9003074065242245660740) (lf 5838921751)) (node (lf 1581247) (lf 864786791604420654) (lf 1581247) (lf 1581247)) (node (lf 1585337443484827680) (lf 5369225252) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3293453) (lf 882782499758440460) (lf 3293453) (lf 3293453))) (node (node (lf 270361) (lf 9297969740255699828752) (lf 270361) (lf 270361)) (node (lf 44535120437257) (lf 7379562420672666271798) (lf 44535120437257) (lf 44535120437257)) (node (lf 16846250187) (lf 1004421477313478724) (lf 16846250187) (lf 16846250187)) (node (lf 3227973) (lf 945837291111841812) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 878300893047848976) (lf 1099008059235991588) (lf 13221601413)) (node (lf 63225610018867) (lf 864793387331960856) (lf 63225610018867) (lf 63225610018867)) (node (lf 102158438020456222074355730) (lf 113263388557390) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104664576181) (lf 118753161674760) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13892968591) (lf 963877534721294388) (lf 1062947375842721842) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 112162668757020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398278171) (lf 105012755988492) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153060609204256988) (lf 129749620490248) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 84628054252200188107210760) (lf 1135039058432458864) (lf 972892974139195472) (lf 84628054252200188107210760)) (node (lf 1630403) (lf 6863008549512073887796) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1004403883113906214) (lf 1892515) (lf 1892515)) (node (lf 3522845) (lf 765693303332306964) (lf 3522845) (lf 3522845))) (node (node (lf 100617059360903) (lf 864770298930003984) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 1135007169977679926) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 1004418179181199434) (lf 16980484331) (lf 16980484331)) (node (lf 3490127) (lf 1098959680724336660) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1677795333) (lf 105564055535640) (lf 9002812839971183280166) (lf 1677795333)) (node (lf 8929061901273753084066) (lf 109956800512024) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 46734814781461) (lf 1080977167783460942) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577896665) (lf 1098969576328445960) (lf 16577896665) (lf 16577896665))) (node (node (lf 3422724115) (lf 864793393975787578) (lf 990893079265935416) (lf 3422724115)) (node (lf 12953526453) (lf 963880277192015900) (lf 12953526453) (lf 12953526453)) (node (lf 8191345281055680184474) (lf 860280997248581652) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056383) (lf 666609713080860684) (lf 2056383) (lf 2056383))) (node (node (lf 6241361941) (lf 810727101253779472) (lf 990907373722501202) (lf 6241361941)) (node (lf 1026932878448541828) (lf 864790090139303988) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564549) (lf 1004421475568648234) (lf 7852564549) (lf 7852564549)) (node (lf 3260715) (lf 7748380189865518874644) (lf 3260715) (lf 3260715))) (node (node (lf 7046897701) (lf 8043708236831480463376) (lf 7046897701) (lf 7046897701)) (node (lf 8634058124478159274122) (lf 1135019268766662714) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 122609640210514) (lf 7449731119) (lf 7449731119)) (node (lf 3408225) (lf 93465468026916) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155659) (lf 3441009) (lf 107759119400996) (lf 155659)) (node (lf 1941645) (lf 119852807454744) (lf 1941645) (lf 1941645)) (node (lf 12322920481182758551566) (lf 9298086860234290741312) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16175194349) (lf 882782497342062600) (lf 16175194349) (lf 16175194349))) (node (node (lf 1155085) (lf 109964249595932) (lf 8707854085975643488294) (lf 1155085)) (node (lf 64325255864341) (lf 1080983764853276696) (lf 64325255864341) (lf 64325255864341)) (node (lf 12617969311018801217558) (lf 14965571592) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16980598971) (lf 972878680487821320) (lf 16980598971) (lf 16980598971))) (node (node (lf 83417800140907063963435012) (lf 1080969474624847936) (lf 7969939303522319876164) (lf 83417800140907063963435012)) (node (lf 4362510365) (lf 6862999539014284247086) (lf 4362510365) (lf 4362510365)) (node (lf 138553297944780) (lf 105014769303588) (lf 138553297944780) (lf 138553297944780)) (node (lf 3195139) (lf 7231871351402665394188) (lf 3195139) (lf 3195139))) (node (node (lf 1564823) (lf 7895990169053459496976) (lf 1564823) (lf 1564823)) (node (lf 44535120453701) (lf 963869282075836468) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584161865) (lf 122607895183416) (lf 7584161865) (lf 7584161865)) (node (lf 3309885) (lf 7748515297854340235284) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1089541) (lf 3506557) (lf 972892974139195428) (lf 1089541)) (node (lf 1581231) (lf 900818886352863256) (lf 1581231) (lf 1581231)) (node (lf 5436416017) (lf 8043708267617806041160) (lf 5436416017) (lf 5436416017)) (node (lf 16309182643) (lf 81370839941128) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973575) (lf 837765199141748782) (lf 1098971775352045610) (lf 1140973575)) (node (lf 93694038668630720082395158) (lf 963869282075574300) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973401673) (lf 14965932040) (lf 5973401673) (lf 5973401673)) (node (lf 139105067245805) (lf 108858631045128) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429642887) (lf 131955086876784) (lf 972886378143219782) (lf 14429642887)) (node (lf 1581121) (lf 900815588623450158) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 122609640030244) (lf 876647) (lf 876647)) (node (lf 3457297) (lf 990868890010124300) (lf 3457297) (lf 3457297))) (node (node (lf 12953329809) (lf 819734302656217104) (lf 12953329809) (lf 12953329809)) (node (lf 57730333810761) (lf 8855301946572114755638) (lf 57730333810761) (lf 57730333810761)) (node (lf 1941613) (lf 1062957277017636932) (lf 1941613) (lf 1941613)) (node (lf 3162439) (lf 1062930883168305172) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2617319431) (lf 878307490117713936) (lf 765703201487142950) (lf 2617319431)) (node (lf 92484965266054652776169490) (lf 1080966172666970136) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 981902380672499858) (lf 117661435084884) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 139104664461493) (lf 134148203511816) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 18143082815497) (lf 1135006073083625524) (lf 9002983983354093436978) (lf 18143082815497)) (node (lf 3825655861) (lf 1135009369000722460) (lf 3825655861) (lf 3825655861)) (node (lf 12765696388745191309338) (lf 1004403881369075724) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1007735) (lf 115455700910088) (lf 1007735) (lf 1007735))) (node (node (lf 6107144219) (lf 819734300642705424) (lf 990910671452045392) (lf 6107144219)) (node (lf 11953940565910847266882) (lf 8855256909476329340980) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1990851) (lf 1004418176765280294) (lf 1990851) (lf 1990851)) (node (lf 3473695) (lf 891794094777729044) (lf 3473695) (lf 3473695))) (node (node (lf 819750800901554310) (lf 9298023783451228373008) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175256455500754599946) (lf 918839889582620730) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177957) (lf 122609103339594) (lf 16175177957) (lf 16175177957)) (node (lf 3391829) (lf 882796790993436708) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4899151881) (lf 113262784528408) (lf 828753597881057318) (lf 4899151881)) (node (lf 1482805) (lf 113263388508184) (lf 1482805) (lf 1482805)) (node (lf 51133264076821) (lf 9298140911126400680014) (lf 51133264076821) (lf 51133264076821)) (node (lf 17248985273) (lf 909820588183601160) (lf 17248985273) (lf 17248985273))) (node (node (lf 10403094675) (lf 927843788759089210) (lf 8117513249515194957880) (lf 10403094675)) (node (lf 3959775259) (lf 113263388508188) (lf 3959775259) (lf 3959775259)) (node (lf 1810525) (lf 882810540257738772) (lf 1810525) (lf 1810525)) (node (lf 1958111) (lf 7748299120674179547148) (lf 1958111) (lf 1958111))) (node (node (lf 270351) (lf 900799095143366672) (lf 9003002018643323879512) (lf 270351)) (node (lf 98531217785703672605851654) (lf 9298023803242437673012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676933) (lf 860288695843356722) (lf 15906676933) (lf 15906676933)) (node (lf 3408175) (lf 8707610881700160389140) (lf 3408175) (lf 3408175))) (node (node (lf 1333122668064718856) (lf 981863889644453904) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 130306960629963) (lf 1135009369000935482) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175194287) (lf 1004423677678944344) (lf 16175194287) (lf 16175194287)) (node (lf 3514795) (lf 972875381952888868) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 972886377069330468) (lf 1204357)) (node (lf 11142328850567594852390) (lf 819750793317302296) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 131405532684431) (lf 1135012667535818816) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679251) (lf 76972793364488) (lf 7852679251) (lf 7852679251))) (node (node (lf 1206973497100812292) (lf 13086916636) (lf 7453313361573549899818) (lf 1206973497100812292)) (node (lf 64324987297813) (lf 819750793317302300) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748119) (lf 122606955347976) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250171) (lf 1098979471933243400) (lf 16846250171) (lf 16846250171))) (node (node (lf 10000416900) (lf 112163608395811) (lf 8117540277710028996676) (lf 10000416900)) (node (lf 1423172670513905692) (lf 8855247898978539700270) (lf 1423172670513905692) (lf 1423172670513905692)) (node (lf 1827023) (lf 105015708942372) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 747674510937079820) (lf 3285391) (lf 3285391))) (node (node (lf 8191210140627507527822) (lf 7084360451406527102992) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 48933703852103) (lf 8855401024664405458996) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742763) (lf 105015709335608) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 9002893894868871446548) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 109964249595939) (lf 1098993765584617508) (lf 4630585349)) (node (lf 16174669969) (lf 1080962874132037656) (lf 16174669969) (lf 16174669969)) (node (lf 50033618231379) (lf 981894675970031688) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936101522781798484) (lf 93461307228168) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5301985295) (lf 900827139535339566) (lf 828760193340211250) (lf 5301985295)) (node (lf 101717107957927) (lf 837769590141796380) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385241) (lf 122610311200776) (lf 5973385241) (lf 5973385241)) (node (lf 141304224719069) (lf 945866977925742600) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 31337759285257) (lf 117660831105108) (lf 945866977925791818) (lf 31337759285257)) (node (lf 17248559265) (lf 1135019267961356334) (lf 17248559265) (lf 17248559265)) (node (lf 1892581) (lf 122610311200804) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 9002956940865608237068) (lf 3277077) (lf 3277077))) (node (node (lf 352291) (lf 7379535378184181071888) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877768) (lf 7896107283534492270646) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13429788193594314408036) (lf 1004418178912763974) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424585) (lf 945837292588253204) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355835527) (lf 1134996725959720976) (lf 8707628905994274553894) (lf 13355835527)) (node (lf 100617462112403) (lf 927847081589604376) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133264076883) (lf 981902380201885782) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023655) (lf 882796790993436680) (lf 2023655) (lf 2023655))) (node (node (lf 10035389081661512728588) (lf 864791194952532022) (lf 882806687403638840) (lf 10035389081661512728588)) (node (lf 3825655833) (lf 105558753935388) (lf 3825655833) (lf 3825655833)) (node (lf 121510733439131) (lf 1004421473555382284) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105595) (lf 118754235842568) (lf 2105595) (lf 2105595))) (node (node (lf 14698111123) (lf 112159849906192) (lf 120953259130960) (lf 14698111123)) (node (lf 125907840344261) (lf 918836590645035060) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 122606687420454) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 972858889278357524) (lf 3227941) (lf 3227941))) (node (node (lf 8486322024707295297670) (lf 8043681215233716191248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509478091) (lf 8855301948771138011194) (lf 129206509478091) (lf 129206509478091)) (node (lf 16980484325) (lf 122610042732624) (lf 16980484325) (lf 16980484325)) (node (lf 3490135) (lf 990883183660941348) (lf 3490135) (lf 3490135)))) (node (node (node (lf 5033271307) (lf 131954482479128) (lf 882796793409601574) (lf 5033271307)) (node (lf 64325255864371) (lf 131955086458904) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045637) (lf 1135024762163740756) (lf 64327672045637) (lf 64327672045637)) (node (lf 140753999134904) (lf 828760191729549320) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 14161207443) (lf 112163071459363) (lf 891820483728162884) (lf 14161207443)) (node (lf 138001260044443) (lf 131955086458908) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718605909) (lf 122605479264276) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056893) (lf 747674506507878412) (lf 1056893) (lf 1056893))) (node (node (lf 516119) (lf 963849490866077712) (lf 1098999263142936668) (lf 516119)) (node (lf 113812943986823) (lf 7896107282434980642868) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047274567) (lf 1004413779524010034) (lf 7047274567) (lf 7047274567)) (node (lf 3522863) (lf 9002776801278559600660) (lf 3522863) (lf 3522863))) (node (node (lf 10994736881380318601250) (lf 9298140877041540218896) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 121509793800333) (lf 900825484228100160) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 122610311299164) (lf 16040911023) (lf 16040911023)) (node (lf 3228003) (lf 882806686598234148) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 1204359) (lf 3309941) (lf 111057654333476) (lf 1204359)) (node (lf 11745452175) (lf 927837185984806936) (lf 11745452175) (lf 11745452175)) (node (lf 1071978770998018190) (lf 9298239982621621616704) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577896691) (lf 765693303332175880) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940491) (lf 131952334995484) (lf 882798992432857130) (lf 9731940491)) (node (lf 134702591025301) (lf 95663149137948) (lf 134702591025301) (lf 134702591025301)) (node (lf 8191327264458147414166) (lf 122607894986760) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389615725) (lf 972885277557686280) (lf 8389615725) (lf 8389615725))) (node (node (lf 12080816260) (lf 963880282359513160) (lf 990899677141106756) (lf 12080816260)) (node (lf 532543) (lf 9297978763947629002798) (lf 532543) (lf 532543)) (node (lf 1585337443753328720) (lf 108864469516324) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 3211529) (lf 828739302619283468) (lf 3211529) (lf 3211529))) (node (node (lf 4362346525) (lf 810727103401459728) (lf 4362346525) (lf 4362346525)) (node (lf 48933166964745) (lf 918836590779252790) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906726091) (lf 1004411581708681284) (lf 15906726091) (lf 15906726091)) (node (lf 3522881) (lf 9002902902068126203924) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 783715955024183312) (lf 120953259130916) (lf 2483200005)) (node (lf 16174817425) (lf 112162400288792) (lf 16174817425) (lf 16174817425)) (node (lf 50033618214931) (lf 8855401035659521736776) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434676543674628493180980) (lf 108856349065224) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 11745222795) (lf 878301994975412276) (lf 891810589734125618) (lf 11745222795)) (node (lf 135802102669479) (lf 1080963973643681820) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564376776) (lf 129757338238984) (lf 14564376776) (lf 14564376776)) (node (lf 1153060609606975724) (lf 115454224498696) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 84626873552489231146975240) (lf 138551552344148) (lf 1062960569982255178) (lf 84626873552489231146975240)) (node (lf 581699) (lf 981880382318870574) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 129757338239012) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 9003001976861882023948) (lf 3424537) (lf 3424537))) (node (node (lf 1466531) (lf 9297996761853464100880) (lf 1466531) (lf 1466531)) (node (lf 13490503876) (lf 927841584434233398) (lf 13490503876) (lf 13490503876)) (node (lf 1639378441600868452) (lf 122608834904134) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3244363) (lf 9002983966861419020308) (lf 3244363) (lf 3244363)))) (node (node (node (lf 891803995751956615) (lf 95668450738200) (lf 801731998506172454) (lf 891803995751956615)) (node (lf 102816619585683) (lf 1080969471201902616) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995625029) (lf 1135026966556016730) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 972868784883023880) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805715085) (lf 963877534855512118) (lf 891813888269008952) (lf 10805715085)) (node (lf 4362543129) (lf 1135012667535654940) (lf 4362543129) (lf 4362543129)) (node (lf 138003407855819) (lf 1099000914021089292) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 1098999263142838280) (lf 2105535) (lf 2105535))) (node (node (lf 981886983751221386) (lf 981863889643962384) (lf 134148204068944) (lf 981886983751221386)) (node (lf 1026932878649893058) (lf 9297996781644673400884) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047258149) (lf 882810541734133802) (lf 7047258149) (lf 7047258149)) (node (lf 3375401) (lf 1098959680723779604) (lf 3375401) (lf 3375401))) (node (node (lf 3825524745) (lf 112159850397712) (lf 3825524745) (lf 3825524745)) (node (lf 8634058124478226456770) (lf 8855337977568157040698) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1957999) (lf 134155384815696) (lf 1957999) (lf 1957999)) (node (lf 3490139) (lf 828755793682972708) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11476770955) (lf 98966985670684) (lf 8707773021182350671910) (lf 11476770955)) (node (lf 29140480991253) (lf 1080977167783411736) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 9298239994716249522262) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2056315) (lf 972875381952888840) (lf 2056315) (lf 2056315))) (node (node (lf 7748434236364146507923) (lf 927847087293972544) (lf 8707755023276515573828) (lf 7748434236364146507923)) (node (lf 1126004372998013082) (lf 1135020364117164060) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6241820701) (lf 105013293416468) (lf 6241820701) (lf 6241820701)) (node (lf 1056833) (lf 76971182948364) (lf 1056833) (lf 1056833))) (node (node (lf 1319055) (lf 6641611572038928285712) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 112162266316852) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 1004423675128807474) (lf 16040911015) (lf 16040911015)) (node (lf 3309875) (lf 7969795161945964691476) (lf 3309875) (lf 3309875))) (node (node (lf 11745452171) (lf 100059182235672) (lf 11745452171) (lf 11745452171)) (node (lf 990904631520952460) (lf 927853686309896256) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856946281) (lf 129757338239080) (lf 62129856946281) (lf 62129856946281)) (node (lf 3178861) (lf 101162049536036) (lf 3178861) (lf 3178861)))))))
set_option maxRecDepth 524288 in
private def p33664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf8e1a483e287cb0d241f244538696114a24ec5150939127e28a849e89db144c27644e98a2613a2273c51309cd13ae28984eaa4ef0d1c9505273869649ca2a9c55324ed472628a91c8a3f306fc8fc51d98656476295ac04923414ace0a192b18fd21cfe412873ea55f464c1e052ad8c063fe20e9c58503a51d2e3a581788ec320943b047d78f0e1fbc3eb4785904a1e12955c1fd05f14aa631e8353210f1eac40f5071a0e2421a3afd2190ebd4a9e39c881ea54b160c33b47fd8ade1ff2951c5c10b961552950c05d0b0a0e2a94fc1bf0d1e1a24136529d818602fc0164353867a0d4a94dc5450042485294cc6ff0a4546260ac9188a52f4a2c3094ba7974e116c23a84711f1d2e9e5d3846908ca3e425d3cfb308fa443a405cba705be202a5d3ca5305ae2e9a228c34b08a141c694b8f6708fa41c294bc46908ca3d8a94ac46922214a4e23e846922251d1e3d08746a523054c343928f886e1332946c68f05f5499693290091e9a118c8064f139ed2058c789528b8bd617a42aa5289834213fc29152879c2e058c7175285a50a059c0b48e06a50b38b40b18e14a5073e5c88e845d22294a067e1912108ce45a2926c33d00820444926835288a318bc228527f8e06174c35f527d8a2a19841bc84a2a10f3dc4843846720f549ee6848ded08ce36c2228c0fd08a149e61a485ab0aa949de2a2802103a9473e02391ce85fb0ca417e476b8f261daa1b3c3e906cd49d60798452a4e7144c28a844ca4e3160c2bf86f2a4df07f417d425183720942936c45d08ce3a7a935c34b01e61142934c68f05f9499e9338ecd08ba3b52933c46f08c63b2a932d2651eaa117c7ac526588f2119c81843398e0a0ce2931c34b08a1202e51e82d314a51c863f187208edb202c3b652618162086a17fc32905fd497e194868f05fd49760db807503e917ce2fb85f30aa9496e0db807503f5496692c9119074243e292cc3ad072a44ba92bc3ad0aba0d4a92ac6e10dae19ea8d2c3410b32469492852538652188431282faa4a306dc03c81faa49f158c1aa47ab8fc61eaa39bc0e9007e0a5c23491cb0e6e044239cc7e30e7149363d6873b8f261cea76fcecd1dbe1194750524ba49611ec2318ed2a4973b342348edea49315042a1869aa32716148c952478dce1b8c0e5822ca48b1c14361480d905620b440652438df610cc2925241867a158c1a8523f8ac200d48f5523d80ea200291dc5610d4e16f291cc5650b2e06dc03a81c103f248de3b187548e6b186423a80e7022209443bc8734a46b485c38086f2a4670d1c28b8515071548c609c8475022148be03c81f88ef3209c3bc522d817a0382915c5550c861772914c0fd08a90ace19182b28e3f00dc1a880710e3e1e92913c4a9096229c28ffc31f23fd489601b8350a4470d1c02b80c70715074e0dd805d044a074a910c2b72325487e25484b11511487604083e0a43710cc21389dca43320c43b641818302064c0704745905a1d1290bc68b0d12155290ac1bb03a5484e04083e2a32706ec8c95211864e0ce2907c14f099d48362f1860aa417178c0e2821a883b145c063841ca41302041f25207835a47fc29292058f3a1fb63f787eca4070c8c16991fea4031c2434486430d7d47fe0d68330a3fb0ca434b85e90de547ee28983290d321bca8fcc62f01fa09a28f9c53523e616f2414c2df05ae2ea238fc8290e3d47de20490e48cfb1a3c37946798cfa1b6433c51f5a3c21d5a400c03101a2025a38ac7a70c061c5440085b8a3e71ffc41387f2a3e31a9423d863e838306cc01d81c0a3df180c8f6c5950b7147ae0d991e9852607028f3c5970b7147961a885bd23c71e9c8f0c8231001477e14991dd8d4e18fa8edc7ff0b711c5e38b881d0c7d476633281310589475e2c785b8a3ab06cc0e047bb8f76209c3d14365804e00541b251d38ace010423e8354a3a3153c29d91cf87ee0d9a8e6c46901d2044a8e5c569052e07028e4c665026212828e3c1a102f2148c3a488310fc91cde3ac88090e6d47160bc87db105a1d2a8e1c7bb104e1c8a8dfc04706c5047e34684e88233047c00b81188b7f0d248df45bb8b7e14ac2dd51c18b2a16f28dfc5ab01160f8a8dec69705f546ee07780ed032d10762fc841c8d8f145c2fc842086c30d141b046c58d8a1b5c36351a9837e0a748c740098012000c8d451b98a2e10723d9c7e30f65202e418880aa357209c3dd47af868a0d9a386c70d0f5d001e003800504fa46aa8d0c345234146de2cb85951fc11d8e4138762a36b09bc08e51b38f621ef28d8c0070006165c0fc47cb8e2e1f2a8d7c009000246b62bb836e8ffb0fd41b347118e221ff28d5c2ed0c32094a3bec7170ef91ec638887b0a35316541e851a7868a0d928d2c3d123471c6c3b451a18ae20d9a3e0c0f102391c6e38d87c0a33f1dec3b2c8230ec9467606d919b8fd61cbe409872ea33304ac097802ca32f04b4094802ca32b02c406c519380ba07528c8c083043e081a8c7c0f10c4a09a28c6c393075a0ea4755518b8376150c13081d6a30b461413882851fd9462636f86d704060bfa85cd0b9051209c41428ff4a17342e413e82931fd142e680182792171461e21989d0a30b42dc13c8ff8a2fb011c8be5183808a04728c0c45908d63ed28bfd17f230200c401a8ee6a30345fc70d803b1c0d45fe0198039007e38228bec3ed06cd) (ReplayFast.packedGroup 6 0x4c0e0d39302a6f713cc5095379834e051a9bbc0fb01ee065a9bac58f076d4cc60359330a6e717e4063841ea5af030496b46878092046a0a9c68702a54dc637a81ab086613f4991536f833a10cc37d84ff26454db6059819d08524c449b5d19b01ad4da60fe82fe8e9f1d3c06b413583560364395872f0e3a1fac09a8526a49f12c4092924f0a4d1d263a493678e7e04fa9b0d36102ae09929b2c20d05fd4d868fc936104cd4d8e3a18786a6c318b4274535f881e1f163e287eaa6bb03c4132535b8262128a3c4c7890da94d66275818723714d5e0e18826a6ab1cfc3a45353830e13aa9a8c097269f1ca43d6534d808e1ff29a5c697040a0bfa9a4c73f0f320cc29a3c5d30c254d161bb841aa657068425b810726564a229a1d19307854cce1019332a6833b1472181dd1cb54cfe083816aa67b1f6c3f3533b83464ce603480d8a66f02cc06b5335a5fa0d4a999c25f00594cc60918146a65f188c935474f8e5e1d3a955c58f00da4aaa996c52726574ac40a453298db21b8436153278e52201a992c68b040e0842991d30f24854c8632e86f2a63f179c20746298c521bca98ec5e704314c6e3ce87ed0a4d4c662d48206a62f1a5c17f53158eaa4752918c0b10bc648c2989c6e904594c4628086f70a494c3e3f588090e5e1f9490c80b10bc6483441381e301b14c3637182fea61715c48d3530980d60362983d2c10c114c160d5806b09764c0e2939301a562051a97fc04706c14bf63ae87aca5f7466c29352f9a4321caa97bd197058d4bd634c84eca5e7173c2aa52f18146027c01644938ca6049c24952c78bc24b1a977c0b308220e8430552ed808a02aa3a5c7450e95054e0a984cea5d717bc30952e98ade0d7a973c125028d4b962f0840ea5c716141c452e1830e038296fc14f09f64b7634084cea5b707a476352d98aca4a848fa85bca5af0f6404652d587aa1072969c3d502ba1a6427552d186e6106a967c373083e183637484a28c0f18343668606a59b068429252cb8e621e72964c7ed0ee94b1e059840ea58b202430552c38d1a13aa40bc79f102d4b0695c8526a57f1d0c3ce52bd829e1a0494752bb8a4a4ae63f68814a56f179c10d52ab81b21ccc30547cb8f961ea2941c681099949be9219261a33603623b5c7ab0ea11d4e3b58752a4af101420083d50a15493e38e87e4a33b10cc8ce924282f305e43fb523181ae1824399c733102d48be2f6841ea457159c95452258bda184a907c3730945481e340920ea40702cc06c51f18dee140429151eb9c3611a472751e581fa18bc13551df8026007c08e51cb8ada48aa8d6c33d23c91cd60dc87348e3f0cf438f51a5974e4a0a8cac033246120d62b091f0906715a48ef431f863e481a418c329255520b601b9256905701e48d2436786920d9a413c32524c12096196926e8e6f06cc39b4823867a493a40ec33d2449204e2cc922e90230cfc8d647ef807e472a3f1c56923d51f7e37f9202849f06e41274331863e0cc210cc325043107de0db81f683f706dc0fd41f9836e07e23d0c1a923290dc619f8370856b0c8c15a421b864a086a10ac32504290f461a083d085630c8c15842af86460aba10bc325042d07d60db81f484a706e41294351867a0d421a7c33d069d0d5619e835488870d0c221436f867e0dba223c343088d1d363d0874c8f3f1e843cf47898f421e223bbc7a10eed1cce3d0873282f31fbc0bc47c78fde1f1a3c9c7ef0fbd1cc63f787308e871fbc3a140118f2600423c8c7930f211d763c9875c8e531e4c39447818f261e0238cc7e30e311c9e3f187268f9b1f8c3e64809902620423e2c8130f891ee640987b88ee7204c3b947d1904a1f423eac8250fa91ede41287b68ff720b441547db905a1f6a3e7c82d0f9d1c76418871c8fb320c43ec47c390621f0a3c1c8310f051fe6404881c8f1b20243c647bf90461efa3c5c8230f151c9641187248fe7209c3f9470b904e1c2a3e4c8270f911b5641a86d48fef20cc36a45358fee14d23fac7f50a691fce3f985348ea71fec29a47518ff214d20bcc75102f11d3e3a781788e9b1d4c0bc47498e9a05e238ec74902f1004638e80108e331c6400847138e260042387c70f00211c2e3858010a3d306cc2b091e8a53301243d743cf86820f3a1e9c34107a511161a18444a30311cc8c047fd868a1ff2946c1ad253149e6194928c823f144c08f4339864e0ce28e7c345239d49d60de9278a4d30ca49345251869649d2910c5852441490e0d59242a3ff1bfc8ff52478b324942061c0c3248d48761a4921ca45318bc9145209869248228e9c33d23a54a862b281c0a4270d2490951d1808e47428dfc345237d46f619491bc845b0cb411644218a2e10828bec34922f90d8e1a2836289cb144c272435f868a0d7a1f3c34907cd0f861a483e087bf0d241ef518f837e463a20dc5170835106628b8418883f145c20f42c386560b0a163c32b058d0b2619582c8889b0d2c226430186520c0217dc32905f50be619482f883ab06ec0ea41d1837607420ebc1bb03ad46460de919084cb06fc1324269837e09a222ac34b08a9113e1a5844e839f06ec0e74389868e0e22252c5150949128e28a84a28943145425042c186560b02162c32b058909b60df826c84cf06fc133426b837e09aa103c1bd040d0e2e1a3838a870f0d1c1c34383868e0e0a1c2c3470709)) (q (ReplayFast.packedGroup 6 0x35ac8ea875505da1d8c386924706de373420383e2831f32449f58249031e091c909824b16ed2f762a085dc96ef079c0f48c9c849732449f58b7727d20ca4195832d039e0744a0f801d0a82081c12581e91982329464c8c950ce20a7c1c98cb30782322423982ed17b9092e9f5824a96ef2ddc12551d7875a20726e0c57503a12dde021833d03660ca4195832d03d2073c0e8941f280600742a08c99040e186464a91d50eaa1c343f9859923ad1db6194832b01e209b2126d39d0eda209a124cd1b27d2347c69c832b065a32340e781d1283e007400f85410a86344c194832d040e343c0dc8051072615dc19e881d0f461c341b78371080e12141f192631a4634b42cc93ec831f091c0c792131a364e7c9f48d1f1a720e4c1248dc10ce232346708d31078204e45174249848e063c90993e91a3e346c69c83931a2e0efc9d8418fa73e4ffc0c7824724264fa41248dbd03d24fa4652424984920e4c126424984922ddc65c81e7274632725bbc0e703d207946cb932f249a11cc5bb532f82722dde3388df0831f091c90993e927fe0924a029415072a07a467f818f0ce2365ca04820b1ad5063e0c786ed09460f046f88b77090e4cbc6f25415a7d207a46de540986520cac19382ed16a62d1c16a8a2aa80b4fa465c8ca527fe09249f4832906560cb41c981e7039e074464e801d0a8219c410383c1192a0bb45aa53ff849636aa909c26f282a484c68d82791ae5484e137939f242609bca0a8d1304e2345c6e0827b19c137062b693e91a3e323402880371a720e4c2bb818f0dda19c42518d311b821aec69a846b06a61e8c3868371090e4cbc696521384de09e41244dc186560cb4a0e865084935054a0b8d80848f091c124826f0c664e7a124c2491ac736ac68d824b83d23282124c24727d2506430c92130496347c0f493e91b820924a028ca90b2e4ff46b1424ba426092c69e81e91979092e90983930aee18640dc833d06520cac19693ff191a014401b81cf03a200742a082071a1e165c12587511a461ecca0483e2a7ff1864194832b065a07a40e781d1280a00742a08597040e3252909d3e91b7a34e46fe8cb9072a484c66d93ff25415066a0c941f1b015066a0c941f86520cac196941f039d506e3ad940d8f560d42123d3e906520cac1968247281a5064a0d941f803e09b4a0ec54303a1506e195832d039d5066689941783d23262a0ac32906560cb4a09c26704ca150ca08c01f03ad503e1c983ad19495036194832b1b5636f469c8e011b02010c9e9862504ce0a746f2826f19fe119c8ea875b0f560d4c126c38f1bb5091e9f4832906560cb40dc824d1b5636f469c8dfd067a32e41ca921319b620743d187ad0eba4a8412381cf03a200742a08575040e1fcc2cb8d6aa4274fa46de839500a2010c195832d242637340e88329065a15042ba824b1ad6502e03f8206a4274fa4378819306560cb40e88541083e484aa04c40706dd500603a8096849b0934a008ca1197a092402193e923ae32943868393280f1e8c1a8540584920cf4a0181b90fea1ec48ebd3e906560cb40e781d1009a00742a08ca519520f8c1c9840710210926021833d280606e42ca8249048e1d4429a87ab23c2475c1a85403a7d215dc652424980864fa48ea875b0f560d441c98ca4848f0ca41958249048e2e7aa00cc8d049b4fa4194832b065a07a40e781d11a36347c69e804d003a15042ba8037075a081c687824b1a460f8c20388110e1a1e8c40e424b8b2e0cf40dc8329065601e41a887a30fe61c2c126824b173d4ffe3ad87ab10394ff6194832d27f716ac0458206a7d73244195832d27d614dc0e853f98b2e1fca1b1c01306c54fde39c8112a7eb16641e853f3802e1eba9f5d3eb192146569539194a7b7156c14193daa7e31ec438753db8c324f6a9f7c7cd0eb54fb630e87f2a7d70cac19687af0026073a9f4c32b065a161402e81d6a7cf167c90453e58aca47548fa91c0a7c7007405553a786aa4e9c3d653e18eaa1d6c3ab91ab0e4e47841e88097085616e26aac75b0e4e026a685c6030b7132466aa8d0b03d232429efc0790b320f4a9eec07701352fbe182831317dd4f6e23a863ca7b315c48e747438f0e1d0c0a153d78dbe1bb433b53d587f21eba9e9c32906564f4607e862f04d94f3e2cf85dca79b011c3d746398eb21fe431c53cb87f20d8a9e4c003000a07ec8cf8252a78f1d6c3938096a78b189413353c3860a2d7a9e0d32701354efe03a809aa77b1a7432853bb8e4a1d5a3ebc7d727092a965538aa5060e2ad29dcc56f07ea0d7a9dbc3a10aee4ed60288370a4d7125493553b381e6046a9d8c32b064e2d2c51782d516c14ebe31e87f90eb14eb612887792757206431e53a990424e9e3ae91d4a74b188c92853a386564e8619382e8a73f1b7c19586ed064e0ba433b539d8bc61822618cc3116c20c1c5aa4c3186160c445e649d3986210cc21389d2986327642148c30a7372aa45bd830d16a918a63168628a7333e1487682971ff14e5e2b891bea72b178c218860aa63f02dc98f535f835602cc9af8526a727057434c84e8a723069c035842f265902e605c80bb00594e3e9658330a71b176c361538b8dee13cc29253898dfe4e1a99bc1ab08524cda9c3c1ab085e149a9c2c653024e0ad29c1d197005a095c1625381885a108c57e537f884e2baa9bec1310949) (q (ReplayFast.packedGroup 6 0x1e9e194832705221db65ac8b67060a2ab2124c24919d611f42398d851af632f43388d6e8e77165c2de4249801209e439d852908fa11cc3b682ad04911db61048d6d1aba1d963388d648a5315ac0218ce70a52324468185930a7215248ea875723c248ec2de93bd1a0d1cee13c800906520cac19688028dbf06d46898d1b198e1b7c68b873b0eca33843d3847d08e61db46a047a784f6346c004832906560cb43d38d0f10070bb458781c5168d1e9e13d80e70f4d1d960da8d1b198e1b7c39d8d171a260cac193876504fa35043388d3110062ddc122830317592dde68d827d1a8219c4698880306520c9c5e9881b861e2b22401c04508b24ecc6964765865206d46898d1b198e1b7c39d82091a1e0bb41958b4700120cb40e28b0e8e77345c689826f0e76338414f8d410ace18645cf87651a1e14a46488d3d0b26206a3bdc7f910051d9668b829f1a822e7c2b3804504de1d9407181168ecb0bb430c82530efe1dec3bc87cd0eca20645bb4b9f808a11946968b9d81e6045a5bbc63f0d4e1aa469e8d35248e348c1f984c109a61114696473b9a26040439d82a68f031ecc3c7473b9a2e1cec239876d8ce234c239dc0e704de1db4298852d0e7632123b6c26f01ce1e9c68782ed0082094c3c0876c8f4f14a46488d3d0b26158c39d476d8f5a208c64246df998e1db46898009055a082468782ed0dbd1db668982cb0eda09c400482ad06520cac5a382ed0412343a3b6c64b05451b7e194832b064e2e745d28313156d0926194832b064e2d1c5a483051545091e55d8ba9060a2e7a0dad3d3036a091c68d8cc71a5a1b7c137876d1a820a74670824908ce083c67082091a1e34f42cb873b80820ca419383550f5a1e9c39d91e1022616f41898b5f861a2f4a3b6c1b5198e32140da93d31a5a091c66386df04de346c5af876d16ee33825afcc850a923244687859727a634b4232861704de206e353863f1036478491d46dfa7a60ca4195826526ba099c07186251a8234b468d8ce10dbe2d7c642c20f1a791b7e37386df041e1afa5afc47d00820ca419382950d4e32645af8b6f103e0c149fb4b77993234a440f4247836a346c2ae8d38836b091c5bb8c8527a600240da8cff1bca32940048e01195a357e0ec8d969a531eac8e94d1f802e008c0554cc186aa478c2dc47cb8f96110a65ec1d90011092607182489967185c31e4ca5852e32943f74cad86520cac654c6250536099a652c61708d24eba650c2091abd3266234861723b92dde004832906564d7414c8b7703b236225bbc32b06524d74137804327522dda648c329065a502a5bbc00903b20cac194935d053209bc3b6861504862ddc31e832b06524d7414c93d304862ddc2328d90990b077400443f387e64f9a294c329065a1684a05419389860f4a004c0090a52064c64881e9283e3262125d1f50b71063e0288be88013063c004824b07f21bc436f8613065a0c9c6b5424ba746063c0c0832d064e175412040098012328429481e90325002600481930a52157c125827923a9092e0c985290abe32449f4875b0f56503c1a840098326010c01d8035190a32840c783f9032600d401d80430a52063c64893e9194232146528cbd04960fb4656800919512fa6204836e8a5332440c9818f197200d42948cc117d237f41fc8d2897d332e42948cc11a3e36ac65987a723c22fa40c7832d064e16e42fe8d6b814e090268fcbe90a5232449f48dbd197201440c783ed1bb637341cd84091b0235ac03c8d1f07a1360610485289a3f3244195832d0f7a1ec46e0836e9983064c0c782470aca0fe46fe45299972336c6608dfd1a3e14ac2944d1f998237f40c98cb9006a063c6488d1f041635ac2cc8dcd07d634a69098dab23aa4bf4659452999224fa46de8051031e14a412383eb1bb637341cd840900ee4ec41b74d1f998237f466d8193197200d46488d1f23aa507c13c8d809a3f32449f48dbd031e1d543ad91ab0f5632cc6d583eb1bb63734204807707a132ce0c9803519660d42660c5af27452fa62cb85951ad64ff46e6419383264faa408c2ed2791092e1d08399195900262048009236646ba0c9ccc10b5e20440c78c9127d20ca437881930dbe0c9c69c8d1f0496346c1f6841f1a52184c691860308122fa4606830515f93306408818f27d6092c66053eb9022331c0188c8c9983346c1fc8d3c902333040c78c9127d20ca4195832d039e0744026801d0a82081c69c8d1f191a343c68d83a127d6331c03a93ed07d634a469184090b3220429f6c329065a324419581d10a82073c00e82071982343c0c7804d1a724fa468f8d1b191a0e849d193eb87da0fe46948d231a7a16542048079102320449d8d1b307a14e8e37886df0c264e7e196932f864e4cba660ccc11a714cbe0c082409bd715741a887a51b371c442c84cc186520cb4648832b03a215040e7801d040e15d42ae818f27d2503c1a887a50e221eb43948d0f198217f42c84cc1865a0c9c12080cb014e50046634cb399224fa41d683951b7932763119262992b1a948d64c898d564f925bbc32b1b3646a46b7424b808600dc646424981d20ca419593d304da18946f5418fa7d6063c123c2470abe157468d42479b5615ac69c418fa7d6324412392130492063c9f48dbd1b5632e41ca805100860cac19681cf03a2507c00e85410aea3604194832d040e) (ReplayFast.packedGroup 6 0x2a462138a7694132a0477286ef0dba145c5488d011bba184c77c8ddb1b5a0fdc1f48cdd1b9e3dd40b18a089eeb10246df8e190952109c2118df3077229aa77cc51714f6109c5434a91950238642898d891bce3be4548843715113be608c864b0dca1b7435f4a819dca3be47ba83f507f62a046d68cdd0d7600f46c481191c06379c13785670c2e119431f908706a93dd62898a751df238646c48a71086e379a77ccd011df229e46808ef91dca1aec7018f75269a36b423e8a709eeb340466e8163140d3be677283f507f636b466e8ddb02c6282a540cee51bba0fec0ca81830a2e2a0421480e112c53b967728df70a2613cc77c4ee59bee144c7ba8ee51521408628a85131b013dd68108f750231408637286dd0d8637dc68081670bb6281a7cec01507cd3dd637286dd0c961b027aec1111e834a9c31f4a0f941e13d42808a909df313f45424ee589e22a2275ec6250ca138c605b931c9c331bbc36e8e191c62387c6ee4e318baa184a70fc5150a2e29f42138a8a9c3314545394e07834238066de85249bfb010c69d4de583b634ea6edc47d08ce380c6c88de69b9b1bf42f081a9085636be6d783309b831bec21992431b7b4ae430547258e4a1c4a6d7d2c50f3536ae36e86eb0ce9365e15b82e89b0b361466e4d898a2a144c6c44d918c4649ca6c4c0f3089d361664381e9199136061a592289af7144c28b859f07bd35ce5838d6d89e62c0a6b2c69902ba0bfa6aec313061a291a660c5631981350602e92e29a7b4e049bf8ae2941f4dec5074d358e0e19ea33ec7030cf934b60bd92e09a530adc8c58268832701dc0c94d2380ee16549f04cef8ac233ba68dc2b704c9343e38386751a071ba43094cff888600341b84cb3886a13bc6594ceb8d1a1392659c4e509863142656c54303a9328632c849c906b06cc3f748018a8248523e6c5ab07c9111e3838612805f011c024802f002a004c29b85570a7215c42b7835d06b61f3441a84691966200477291eb1c320a44950875723c2111c2988d0b1d91111e950875723c21d543e480e91d9247bc75e83e507c61304223848507124dcc0ee92151ccd20060098015005e20d42348cb3100211a4656480180260054017883508c611742348cb319d6411c820903d1a82350c29c85570a6e200481083e509b207ac0f1900319423f72400c8010e52201c8f7902c900301dc400902c99d7004c00a802f106a11a40f48cb38a6e45ec8228f431dc60a446594ce780ee025a659c01303b6425490a8213043a48e485a48358a6e20d47e28fc71eb638bc779829303b63db490a8213043a48e47ba4917990a1c1c37948358a6e20d47188e1b1c66381c14981dd1c3a4854109821d2472387a41ac5570a6e20d448b8cb3197b07a47af4cb38a7214dc22d846103d23d447ab8f5907ca13646718ce103d6078c7a58f451943075490a8225057e19cc3794c858cb212fa48bc91703d23d7248bc1e9122e46ac3ff91ef1ea5245e2ca8077068632941e98407086e10ec1c38f4f0aee0e840288371122e4fc241ac1e91dcd1f3641a87cd190a32840f48f52994b01dc6814c859c62386c7198e070c2e0a4c95087590ff220ca3e6c557005e004c64287cd194a39346778e088f9b155c29b8cbd19fe07a430b80e90aae14dc6508d0f050632cc3e68ce719d5343e6508fec9a0f15dc1d0805106dd340e2ca83d09967207c659418f8aee0e840c74cff8a6e07a40f581e319fe400466d8fda99ff155c677c2951932058c40f8739239933ae221848507124052673c3a1184532f665e81e903d6078c77d8ef719b70adc0ea4cc78d1e1afa65eccbd05060a5c77c4cbd8c2e03a40f181e91dee3be40ea82ab275932166428e19195b07a47834c85990a411c0f48ee4990b00bc6568e4f052203a46428e4e995b32840f4902c99430ecc6114c91856e09a241ac5370026324441a917b208a3d0c14880e9005e3216950875b0e72058c08948358a72155c29b8013106a410c7708f410366321430b80e9005e00540098443088a1214260838907ca44d48a2805100ee328241ac5570a6e20d2650c2970366185c07483430e164eaa41ac295194a392c30b80e91942110c3e488190c7e20d434e8511207d32866528485071240646509028994b185c0d98297275e1fba648cfc51f8e3d6c7178ef30526324424283891f3a3eb4650c39b1845324630b92a10eaa1d6c3e487270886003c4008fac8e6f04e439b4c85a7de1fba327c64f0d7d2e96332937c8f17475418d878b0ead2e7e01d80351c1d2dde101815905f11d96075827904a61d948ea4b0f807e0bb407381fb0ece1d8c3be875504a614b48ea4803861a18fa3d3c56b008647523b2c7790ea91b7e075861d0889093e35d82498ada19420dac6df001206d40ee8cda836b1b7c0da824919de00fc6b98279041e36bc2b291d50eaa1d8c3bc8ca101ce002417685971006093a124c0430ad6092413782a1054e47543ad87ab0eca33ac1aa84730ce235ea3b2c0430ad609bc8ea87550ef21d8c3d38765161e08246734b0f85da2c3c0fb81f50a622d1e0078252961f0bb41078d030b2e2c3c0fd800f049d2c3e0e280088ecb010c2b5826f23aa1d543bc87630012039c3b282ed049e094c2988803838a07da3b2c20908e61d923d3c26f0a5315ac02193a684930ca412487a719d609e45ac82ed0a51)))) (q (q (ReplayFast.packedGroup 6 0x1aa431b44c98a2a145c6ad92771b8510e6078826a879305e41e48031196d0f266fd8d891bc6185c084855b1b9601dc28e85750872474c6d484650a2a144c28b8c4f18a2311c1aa843f079213243d145759b12378c08486ef0dba14542898df91bb2184c3018c5d18b210dc629451d9bf6042404784031b12378c6e5808f032a060c28b851d1b5201242b791a71bb215d46f783b901c234ea2bac45b14e91476047834d07fd10e60d98d3682f3023c0848dad02f236ec28e8da907fe10e2264d1ab068213241e84439807a04242ae8d911bc601dc1a085150a26145c21c8c4f18a2311c4948355087a10fc1e487a309931c2c3f9804d06da15d221cc03d021215746c88de300ee1bbc36e851508b213246fc8439086e16243098c588b13180c6ec44398b2a15741a085150a2624b462b83d3087246ac38d87a30ffe1d441a885890b7113266c88de30c6616bc62484c9170634da264c515099210dc62d86f70d5a20bc3f6928915e52e0e28a851318ae317c21c851315ea0c3418a876517060a746bf4c498b5e36446f185130a2e174c624843718962bd46598c5c9893145428b8af318923164659c1a10bc2109c37d8dbf0a4114766dd80771b221b946e78ddb0aba00f4659851d1baa0e941a887ad0e5213fc04d4cb388be32ca6edcd910dca144c6d284c3196613fc57a4dcf811e0ffa6dfd2b90c1136ee6c8808f1b8e372c6d0845f07fe14762898c5109ea2bc20bccd91021205e4205851d1bde378c53a8dd91bde042428a8517096e12a46e78dbf1b75373e28a8517081229f253acdd90a2a145c6e78a751b75373e28a85171b7f49dc6a981e3196d14766c8851d1bc22c0e28c8dd48a3b023c261851b08ae375c28e80d11969147604781950306038427f8dbe8a37130c0ca81830a26145c632851b085203844f7451b8a26145463981090a2e375c2438db524ee35340f18cae881737246e585191b8905e604792b5080615c402491a71b22065428a81830a2e0ee40708dcf1906371c6e58dc5195636cc58180d1098e131427889e313da146c28e840b081a122c24681789b9f023c0ca818301c215c402491a70772364428b8dcf1bc6376469dccb71a7636ea6e7c08f032a060c07085710092469c1dc8d910a2e2c0c2618dd5196236dc068840909e2278a581d2b51606144c27f85010bb631ea6dfc51312f136b66c88cfd19ea33e42618dad1a0a15642ca819323561ffc35591c09b5b05a4581c51316062bd427e85db161535de2af81c08dbf130c36f45758aea48cc6dd4cbb8c4a03c414e826a950309e46a58d8d1aee282615b91a88dab0fbc6bd4443834e1d3436a41099bba32ec6f981090a3237da084ca09197637cc08484431b5a36446f385150a2e3dd46e78d831b7e49dc5404d83890e10246c14d998a2614226c1c5150a2e355e25b8c62997732ec0844d3b81a210244f289e294eb121c2048c62888734ec2b58043021236446f3844308b237cc3388d9914ea0a14680d41b23a9110e6808dfd088534062b58d3a888704242218cbb8ce236649708cba8dab102c28d86d498d30fc490e457b80a615ec1b7444394ea0d4c6f987a314121b7428a86eb0a2612c4639867b088631dc279850b1bed110e50484b10a2a1f240848d911bce192c5c78d57088618746c18c691a0204145804c6998d204226abc1091b22379c07480eb1a02360c634d18f056e2a066ab8de5197529d628a838d14ea12fc6f947138c2e3d048e64109950236b438987bf1bee042470186ef0dca1b7428b8ddd19ba37fc35e86130d4a31a42138c7c99bb011c2b793d48f7f011c3fe931c8e2733745408dad0212380c37281950dba060c65d87131b9e376c6ee80e107d20fac0688df71bfe1af435289f28e271c4c65d8cdd150236b408481950306377407080d1081236fc8c587bf1bee1bbc36e89df084e0fd430989f08f7f13bc26187bf1bcd462e2898dab0772108c4eb47bf9bee33746c48d0102ca25d2389ccbb19ba2a046d68109032a060c28b8ddd01c203444f14109868a380c50485150a26462c680810908d211d423d81031bce37cc6fb922924e6113c25f91af1b0614ec8e88017077237fc0dc836719ba37746df8cbb1b9e0cfc028807708121c4c3df8ca4a317380c0ca8515030636246f3846108b637dc6f991dd097e4c741dc8cdd1bba03846df8cbb01a227942048f751b9d279628a85130a2e279421b89e69503380c5408dfd1c06159c1aa87a90ff2462c30b93a70c7b0a5431e53a79c06462c30b856706aa1ea43fc863d1a024e8e1378118a317380c2b383550f521fe428a85131bce0d2c9148d83231618642b382830c794e0636e86eb059619da9bfc125034e12c437b937da566148a9bdc29902312a0623e84651502340298ec6e50dba144c1fb86bf0a0d4b8e26186a518f54b860f28d3aa58b144c35d83fb0a0d4a9e1fc92b4a427034420489e6a3d7144c0b284c308c62c0a8eec3f523a715bc94c51af8a2a144c23e84691b5a379c3fe8017089d462e6c48d00a28b144c58384f518f542d62898517210f022c2d583e6a08f18941354f7587d2376a772c0d112e928262898ee514123be634e850a9c33129c6d54a819b12379a53ac3ab197528265048a811dca386437286dd0a26141c53a8a71086e379c93986230d7d376e289851707c20f7c00a85390f5d) (ReplayFast.packedGroup 6 0x834674807919ee0f4420483ce82f30e340bc8cf10b6b15bc02393ca8793144c1f98cf50682157c0d983c90f461fcc2cc820d19d114d60848ce30abe01c466285130a2e2a0438a8d090a6a33d490e89e507e233dc6788cfd074a010c64a45358e2a34244eb8a810212338c2af81b3079201c466283410a6a4784417817919e21efc67e8cf70d4a180c2da482f99c606cc38a81090abe33dc54083c91a12275c1a087f50e2220ba38ac071198a042438a817913ce15c4678471595021c52617c5130a2e02041f34a818b2a165c67a90b519d1279e1c6817919e224b602391a68e2b24b42d78ce300e2331408486ef0dba144c28b871519e24f6467e89e519ea130c3098cf70c0631b462184090a3233cc1dc8cfa93cb144c28b83ed24391c562af804319ee1c541a849d78a2a144c30b861919f2360467648038aee47ca38dc39d0726369a36ac1ab233918de0db855927f113166e884c31bd1045631b8b0c80e30424289851700e242d408a88030daa35ec2cf83eb07ce01cc26289d71ad2358438d87ad0e521d424ebcc8f1af60fac36a808f021206540c1851701c2275c39487ad0e3636a46d180d102d225cc2ea842712f5275e28985170b3e0f9c03986d5280203443a88dd8925b364467c4803900604540388109216a34442cb85591a56342c4028727247a323a401c1151a7d1eee15b81ce8c6f13d4640411580e242d408a808f0421045601d81090abe04543d686370f75045628980710a2e167c1f3802300e6005436a803b02121ca43ae809b1aee09bc08a816919f91eee28980710a2e167c1f3802300e600546bd83eb0daa04246788da90f761c9c3ad91b51aed1eee01d875182d2026a390c4090af516f6184880289930d549a7809a849f15646ef84c9012b47bc20487ff23563292038c071012a093c390892d0b2a1d4408485590f76275c4f2869d0b7a20143938ce71a5603443d949e580e2144c28547bb8a261eec3ab49d78e424e8c950492d9a4a04240f48caa905f180c2c847bba3c23be42de47b38ab232ac65791ef0ffe20148d58727194a10a46734751807600c46474721997e04240f48d3e8e37157431b470f8dba1bac33b4685858e09a2262c03d1a39093e0388095049e042434291dd1b12082c26246858a261a12127cd890a26093c342c6bb0a1518de1a8851d875a0e9465744c783ce0774540424f821224b401d81090abe093c31b87ad0eba131a127c1090abe06cc12791dd1b42369438d8d75068218741408d770eaa1fcc2cc820b1ac1093e8ee81090dca062c81080f1049e082c17f84c50366157c01d851d0eaa1d6c3d586371b4236c46d2871b1ac20d0430b85990fe518de36e85150dd60d4433a838d097d14766bb84c703ce07741378d9d1a36356a263c2931aed131628a85171a3a350c6978d251a220cf42ae803d0c2e11941aa81b70b321e8c3f9848d8af215dc221cd0d24ee3482127c625053a093a0c9c1ad0dfe0cc4902928c812b01c40848cf500ee02540c98cf10aba00f41c983510f4646ac67b8409194a0f446828599041633a20c9c109079233dc204839903260fd468285590c0632946cd87bc832733dc645808f032a060c28b80d101c227720bcc3ad1915025608485170a2a0f3a038c1090a2a145c0bc807119fa33d404a8193079f33cc93b8ce503c6322a0c9cd0919fa33c423b855b007a0d543d191ab00ee064c1e7840919ed064e23b855b007a0d543d487f90a2a144c2618cf9069648a40c98cec8793145428b85790aee339493b8cf28327186428e409582121b743758675012a33e4261808f032a060c2898cf70792322c07083b30325102e28985170732102461743c999ee023c0ca81830a26145c1dc8cf3191603849094095868a01dc1a085150a2648a46769273089e06e42a180e3003e48cc6458cf319ee00c420480510e1e1ec4683407182f2023c0ca81830a26145c1e480951b1201c46d5848b077203842058dd51b6e32c420480d113c613c44f3440b82f20f2404a80711b56122c20584610885122e28a84be8887377c047819503060ee46e180e11986103620480d113c9102e0bc83c9012a01c4261808f032a060c289851718ca2a1407089ef085201a4657419381a2275a038c0711ba636246e384611906023c0ca86dd0a2a060c37585130a2e19d46e284bf077236cc65580e101a2278c4ad89ef13da10340928685098e122c2214071881636246e38dd30c2e04242ad846106861eec024808f0dca1b7441787510f661c84038856f0d7a374420186a518a901c66e28c83011e065428a81830a26469c1c683b9195603846d9803101a227b40288d07091a122c206807113de131c2628442812b0f240bc81091b1218dc19e855d007a02540c98dc71ba6117c30b83550f461eec3f9882f836634923ddc5150a2e15e42bb8d4b24ee36ca0c9c1090aba36240c9882f03d234ba0c9c03d08be064c3dd8354905f36246584095879205e431b81091b1220bc6e38ded00ee32c46c4809501a2375204ac477007a15741aa87ad0e5205a404a4c498a6214bc67f436d887e0db43854b83a6aa0502417c179021220bc53acd43125b07a46614929885202cc0d592fb01b120be1e4863708be14c401e81090aba0d543d487f90a391c6e28a85170af215dc6a492771b3d18de08485899a3a15d60f48ca28a3b)) (q (ReplayFast.packedGroup 6 0x36440c8851b27b210349e6443d8ae24f32206c9e50dde1b7428a851707f2184c2068dd91bc6372c6fc86030812121c635440d8dde1b74309840d098a2c0c28a848708ae130c63a86031b89103658182518a2a144c243845718e5064600893d913ca364403f851b0a26145c6e48def1bc2130c66e84c71bea375c301840918d9004603f851b067e0f3c38d85890aba0644038817907923624008825119ae34cc6fa8de11afa06cc021861d081a1fcca03440d8b2616546178dc884a300440c881791b1201fc28d871b0792162428d871b067e094468a8d2f081a121c30e80eb08b21f2a128c55d00860d443d2871104a110366478d2f08b220b2128c55d079e16441288603195e0fce0f48d2a802301fc0c88179002246a415b848c879b0a6c1344191812a01fc28d871b06d214541e08191079a12c461a43cd80fe32d403f81e91a65064603f851b06d20f0404a871b14cd01fe0c8807e84a334fc0f48cbe80ff19c403f419183ce07ac647407f9a3207a464f404d98ce10a44f84011809a3544008807102f2332c6868d891a9e01fc1288d5b08ca11846a487bf1aa501fe0268d51002205e40388ccb1a1a06446c48d4f0abe146c03f8d5b0c2e0f346a483930efe4aa21e6cd5b1b12353c37286dd0a2627943df8cdd1a96354c6ac86bd25c5094633881e71a8d06460c882931ab506460c886eb0ce2351c16382730af100460088d5b00ff01346a886711a8e079c6864011812a146c0088d4907261dfc2ae83530f521fe403f8d4f0c2e18f2008c07f1a9e1fbc04a851b0a26145c6498d4d006609446a58409002231942ac84c31ab218546a942519a9a324c0ca81831eea27946a98ccb01c20594772401180a20cfc1e785150a26145c204893318c63194683843d0f6a1ec400883cd0fe901fe04a804d0a36064428a86eb0a26145c1a5843524520b246a68d9124e6113c387854900460b2c1f38d4b0812318c5df8653024e1f5c248404d8a360e74128804d1a9201fc04a8713192501fe28a851700e205e46658d8913ca353c6a584870a3230b2026c2510a360e741e7855d0efe10340388179199634340d983f3067e14542438459123e24841a987a30e1a1f2462483710fe6013430b861d1ab601fc6a2440d8efe1574128851b073a145404a83530f521fe42068d4f090e30d2206c5150a2610323f7c5150a2603a40738d4f1b0235123bfc0431a1910361a592291b2235149ed8d5a84a3094428d8369094e0eea128c40d199609446a98575a7b21efa206c40d0aea356430ac3f51b3115d603880950a3614542d78e191b22353c26384871a9a180c63a451988123532206cd5304a314646a640e383661fbc91b8812812b10344f380950aea279c01f855f012a040428d85150a2611f41c9927b1ab60d2c914844f24e6361c071801f0a86185413f877f04a20aac0ea477fa81a1dfa4f3c095081a347423e8d428f67007c656440d881a02546c88da50f66364c0f58cb08f67364423986711bc1103604a851b08ce11746d383690a2a093e1df84be812b103429d857124e602546a184691a5d025628d840d0a7649cc2b88a810ade4c747ba809508d2093a04ac55f19aa371c6ea80951bd1093e6e98cdf049e3812206c51b032a14540c185130a2e279c8e78f75081a364422780170ffa131c07087b303d233246928d3f105e34aa3d9c10122fe323c6438cab198632fc65781b30abe348c3f7440d820245fc7ba840d190e36641fa87b3197d10367ba8195030607a46648d251a5e03842068d2a93cf29d44f384631a5e07a46584a81950237ec2348de2950311ec2318dec94eb36444f3847b14e9279e69b89d783d232da417c0d10812180c4f4451b8a36110a29ac2950a691c5618281128e2704e453344438a2a145c221448b8772122a36fc2b704d2007c66d4579a35235121e7c5770af2102c0f483ce8a6b059c35487128a3707a420544c78dde1b74309448d8dd61b7433d440b8a2a145c653927719250fce6c48d4e87a307740f48c92879f145428b848c879305e403881090a2636241e48d2f19920fcc95392c51a4a347469b855d08be0d3c3d187c90dbe34540bc8cbb00e23324372818b26c90f260bc83c9079e102c96286e5031609e41e88d7e881701c46c243cf879204240bc80710a2636141f9840b079e131a205cd890dca062c13c8d7907a34d9465d43cf89860f3c08485150a26145c1e883c5187a102c93b851b03d232d228dc51903ba3532205c4c30816121c28c8db48817375c2058db880ff0114372818b01e232ec016807f05fd0f461e4817900e23614022826f0ce2046c078828504f235c21e7c3c902f236240388049256a0fac9538cd119aa0f3c1378671199e046c13980f119990f260bc807102120f246c28d890a260fcc95392c51b4236946d484c307a2144c1f98da10a2a145c6d184091b3e49dc0ee8d4887a3144c28b8b8b0c96319427e8c6e879305e46c48071021214542898517069a36141f981e703ba07a496283d10a3649dc1e48d8b1b2636346c7840908be130c632451b9a8e353433885191aa10f4628983f31aa60f246ca43cf99ae115c28d43c9853e32bc28b851524ee329c1df8cab08122dca0bcc07102123314671853502f23412106c2b704cd05e62af817919ba33c402183510f4646ac28983f319ea145428b83c90a62) (q (ReplayFast.packedGroup 6 0x106a5ebcdc916da2f5c1848adc817702ec02f4de99bd237b41d983991d5537b676b839b225d37a6760912b074245426f3c1ad0342069c5014de5956213cc55a4de3983e0c5456e4de18b4a081a61bc4f509fe30da6efcec1220e0eb48a84ddd826e3ea21c1c57d0705376e05d812d00bd373e29b8dce9bb3041c60a4dd7983e375656e830d17ad307656f84f518392ede0928123176d191e323927e9afb362c6be4dd386060c3c1888ace9ba3301c2138bfe9b9f14e42fd4dcb97360c4c5594b19952a0c4c58c4dc99b922acc1828b5c9b930c3c1818acc9b8f0c3c1888b0c9b8b168c1f14dc3a2620e5488f4dbf80fa01ec0cb4dbb80ae0e1a6dcc185058936de1d68e129b6b008c08b4bad82462eb26d9c4b709fe359a6d8c4f5029e471a532c42714c91d0e0e287429b5b07149c24d9f8dee367a224c4490c6136ae0d584290a4d36a66b285089b4f150c2a485fa9a77048c69d4da5858a0b0c09692149b371b8c37482611b360b226d1c1231b05367e0d384b7021613f49be4d9da562148a6cdc1850601366612a82fc9b2b06ec0df82c2898f17d42634d9384ba0bf26c7c4ff020e14849588140996b048c0d382d11969363602281169b170d2c1a3849c9b1306fc1a5862f0aa9361612c82c49b0712dc0d3810725664a226c0d019072a403a6bfc1391e8935f68cc84a29af703240cb4d498946352424e4d79830a12923dfc1230f7d35d60858107152935c687490db0726435a392c725013535a6011801f0191359e95985209ac309548ec4d5fa1560eb484d4d5b82620b226acc1270921354e6ac8d531565356608281071725354e0858b049aa30b9433b4d4f8df6351a3c4c3230ca61e249c24d4d8dee13f42914d4b886e12426a4c12b08a5351e09193029a8b061416447438e864e1269dd2bf0e3534ce37d85268a3f1bec28f4cd5a4b2335268dc3ad07424012688ce43200e0eb48144d0d896231d2685d1bb0265332e37f8cca9a0f05740aa84529a0b04c41634cff88ca429267ec4bb270d33ee7709123072a44d267cc39f22591e5e3ed879699ef4ddc229464f820a04fa0b6c6e30db6193a0a4c123027d05160a4816d028933d65c68429134933ce02c81d499e30fdc1b04ced8a0a1af2674cce919da0ec41d18e3c99db401c1d58e4299d3391c81283a7201533960ae830099b7017490a4cd988463032662c0591989335e2148c0c979304940918bc899ab3b5c8c68e9e99a73acc77183931d4d334602d84990711333e7ca87f51f8d33363388572999712ec9814cc5857a075265bc0331c7932d60828cb3a566149a656c10b0285329e7a18ef305063c6a64cc3a1075a43fa04ec4a70a4d026604e80030131325611585fa8227044c007809a9927007c1364519886214623b2c61d0ec92c3e13d8b0e9907069c9964c81834e493a540c56323591efe25d8a808f6b1efc3da425189e2094229ac4630a6931ce14a8c9898df15646854c6d89764e42635c42926bd09362f1824c98cb068c9984c63885e4c1239ac2830e69247e217891e8f531efc3d4471183421c42262c1ab098919f6194867c86ab00f41aa4c5d8ac6470262dc55923dd316627c92bc98af0c949054c438ad6310a5cfc043173d312e0d09310902706dc4094c49817a48ba621c04306a123ce6218c4911e60c144514c49860e0c4c4434c4391ce244c186888a987b15748eb4c2f80ea30b62cb81f8977f134c1f24b8b87b2030420d4b038cca4d6a4f3c1fd1ac9104629287c50821274e4f389d2955f0a2c1478e4e950301bc16b937894eb168c1f349e7885e10b421189e893cb015c0cb49dd885e108c4ee4933885e10b44f0491f8866309a43ac875096a12ec4ad487592aa12dc4ea487390e630ec25b8a6c90e712d425d8a88905b20b47bf82791ead20b6148827b1fdd1fd623b847d1f811fbe3f787f50f7e0e843da47f58fde1ea474d83991d451fbe3fa87bf0fde1ed23fac7a91d311fbe3df83b321ed1f5e17181d08f9740a41cd90188f6b1ed488547bf874e0eb41ca912c8f6b0ecc1cd90fc8f531ea476283931d511ea61d2838f1d5d1e9600481dd1abd1dfe314826a8e3706940a1471383760d1c2c292168e2313d4291470f90e621d42aa463d833e06a40d289488b27164c31e8b67020a296231ec10d020e28b22c9ca03154e042c56b45919c8e09e473f457986060c1455745198bc202cc3ce879b0e621f1c40492ef01b1131e2f88554898b02c4219936b24850c7e37f831e891b02cc21585e10821103604484db07c90f26380867486db17846e0425189524a4499e852083231fc404ac79f23fd01fe227853b27e5004628d833f0a26145c03f80111b2206441288cd71bc201c401c8095079237bc0b2840d091a13146e490b507c2359c03981b701362bd4577836d0e4513162618af4881b01c46f781650dde1b7428b91eb15f637241f58dd70c26109c58243c98dde1b7428b8f751b320fd46e48df50c2610346eb4251832200446c8851b0dde1b7428b8251079233546f180711eea36641fa80951b8e37a43098dd5081b10243018c668793094428d839d03220044243840d020201c41e48cd9098e3dd46688cd31b06387a206c51b00fe0e7424383690a2a05e404a83c31869094628d82510819123628a8af284a3115c2438515160213d4128440d9b222c0a0c8c0110ae2) (ReplayFast.packedGroup 6 0x4ade05b92b6a847179c0e28826a3e71bf40d6842d23e5508632b86550aa94afe16f92be8ff7171c3fd541d86d24dca951c707254619543218676a83717842158608a71f06a49c754198cb20dcc907818d083d505e67391c3194950560d48069271f4e3c06c52bf80d24de495f91fea81f0dcc1e152c1a5824832a06d2bf2439502e34686890dc212f41e486491a920de490b54098e0a0b9c8d7414980d20522a02c6fb2809501e1b99372a80b06ac2198526a80700941f24df18c860f22698c0091a6207746f853ff8cb2128a225c44b09d94ff62cf83e6a7f31604379531f98624c7a9fbc56f234d4fd622f847722d94fce0dd822ca6274c4c16453ef88f23efa1c2c05707094c7e5fe830317c11f1e2f3931f0f8e086a977d2ef22494fb60248360a7d71b8c36b8612a7d3192c36247c78f8e1dd29f3c0110211381e37d8e06a7c706140c6808ca7c315bc1fa85dca7970d1c9e54bd195aa2f441868c0ea7b70c1c58653d58df61bdc60f50d589fe13c45844d719ae2435486c838f21bd31ce2b08c7299df00e46774c958b4a325298ec56b2639361632f8d849a0b19946824cdb8b0a336a955c43125554f4e9e981e703c23f529e9d03b03b2422a9e5c57d0aa90d3e8f1834e97cb301c5f2830515ed4f26216842318994ef660a84b714bd4ebe1b98b02a70f46945d3847308b23ee2270c08909c2057a9adcabd038a2a7a7b1cefd02c63d8a791c4691e454bbe8b684671f8d471e8e392ef1ebd471e232847d1ea93d8e7a68f6303ba3e5277ecf0f1dfa07747935075a0ea40340ee911e8e8708f43a14e61a50a39840b481e9272139869438f1702c63d6c686c1db1ed93366730938703d2076c84647438dc61b6c9ad86e923d6471c17182cb0dc61b6c3a1864b0d8213bc25385db047208c460c9273032648ca3a1c743275d30662bf81d08e871ba43a184a723d52ebe5d78a8709522a2a5d7c4b71a191d0e3a182cb238d2ca65d782d714bd1d0e37491eb238e0b8c25e82310dc61b6c32586c109de176c11c8de703264ef45948baf14be336460c8bc90e854ef637d8a5518062ea46008ad3024e360a3a9c5990ea6204a95dc6fb2576182240bc81724394ebe36d86e326b7192c35f50978afa0f0a64ac57f192939962ca8597212d077e0ef8ee103c239920efc1e503be3f6a849ced71cbe07747234db38342041c6d95043a6b6424c82181db1dc14d6e9ad8e4d03ba39929adc1e926b5359e0d38d66a4272994535520ba426309a40bc81724154eb603c93f4a757117423791689f6b11d4236845b1f694ea617687649da711dc22f8ed29cc3398472481dd1db93c5e78281db1e2d4e9e0d783389c17382c0ee8e16a7233c140f18ef6a70f40fc0f18fd6a70b40c47ac846920814df66298427188d4af683881db25794cd63d3856b00864cd29b2c56720894d7e80f81e31fa14d6e7ed81e320854bf63d392fd18854d5615491ef05454d0615482b7054d4cc635f93d90d854cb62af917a9fb33f649838e4b1c6a078471d5307a60e079c0ec8e62a60f4c1c7494fd9a65a07ac0ef81e51fb14cb68378fcd03c63ffa837c1e903b641ba98ec5630aba410a98dc55f0aca15ac89153118afe4852983c1dd1ca948ae01b922aa60b4c147128e2908ca38ca982d30508fa119c76953059d4e11a474e52ef88ce40da971d00f1f9e078c71e52e19cea077472852c58c2e18fa95ed07103c641149498f5aa57340247a6846920254ace08b82a6a0d73a3c7fd81db20d54ac652984b717ed4a9e76081e92049380637d8e00a0d34a9c87481e320d14aa616f8a629cb7396c72152a783be07947e9528da1d241a40f18e8aa4f717c49048dc8a4e7420c9a04e5b83b2396a86bd0d71d160eb487451eb8c960f2282acf95074e38ba7f3cfe703c607a47e44fe79fce076c82a5083a106078c0f48fd2a10740a40ed90829abf357c7358e75074a39c26afcd5f076647aa09bcf57026e3fea92cc04108fa48aa7a1c62f1e85493e01f8e24a47b119429452378dc61b6c3615233980e10b45f947c58f8a4c7a628c4f518a143566b883a507324352917cc5309fe2bda914caf1096e281a227d377089d37667da84651f25336652f8dd915b92fd666c8bf517f533662168cd8a43b1bf41985213884e3082905c6fd0c11147e28f92b90c0d47ce98d91fea3df03c408b51eb874e427a5fac42717e9475e37d9306a39b066c99f51c78db61ba48d7c64b0ced46b60be818d01c10ef61a38345077946a60538400a33b1a040a784fb0999463e89789ce9bfb1bc437785a5040e37f40418196a31b0c2c5e7518b88522fd289ac9cf062a265a898d1e5174944be895896d061a26d2896c30906162b7a895c307062625aa87fc2911f6143f62cd85dca16b13cc56d50a5835a149a802c5db24891fee2eb85548c8f1fec356416d8dc6191c2e9816d25153d0e07e84529e8327744e84db984aa36e417e4f1b8866301a77ccef906220c4c4b34ef992fa0c3c4d34ef38702017a772c6e30db61afa759c42313d5387e00c8025015538661bb805e9c27004c9f14e0586162b126eecec11bba4392532c42d14c9380e1848bcc9bff080c0464dfd810e37826fdc4f5180937de6fb8af91bf30c1c5634df786260c145f34beb860a2faa6fad0c904f240b26f9c307158937be2be838a9bdb18941344dc9817a))))) (q (q (q (ReplayFast.packedGroup 6 0x2364091886891d30d241a588f525ea0c3447448f5920a14040d0869d00560d1400d834706962434285933d12122e9432c88d91b1621a408b8123094e12f40838f9b1f2623d41c783951b1d4cf628081a10dee12a462c933d0a454e461a3834929dd23f611888fca67f16bc2e889110bc2109c95d5303897e32142524923824a12c498148eb86920d2c47592f512453c5e9c881e91e2d1d2e3a5933eaa0f05ec9085505a086540e3558cd891fb08bc47e4ceb86920d2c67548978bc2475a447c50109fa225a42dc89710b6223aa80c4bd29f719646c548fd846653f448089110bc2213c0598345068e23f448a86f52a024aac1df88f491fb213ca7d891129fa240421580b311f954060d1886891fb23f448681ab01b21cbc3f5924329ff13c448248fd86920d2c34684e50a0a23f2a7ec5f9068e0d240638420a9f7213c0348868a9f3459c2338fc0a9ef0d1ca7ac3450fdd53ce1a383490bda1082a78d163222e11948b74ecd868a0d2c8b1911708ce3eea42dc85b068a20f40358ecd29e23a842338e2ca9e3118c22f8e249d9b0d141a58e291d9a11e474e50fb874243eaa77c5ed083153b699b92f91c611b1e06386c6a9d70954a3e54e985263fbaa73c4b1257d5396315844ca88b12f4a2254e3824a1cfc3ea871b08c6123a9e1c3131549374e5528dd3278535861718d60a9c31a342294f83a9c20a4c7c154e1a9c23d7c13e8f48a9c309ec14a8ff4a9bf1bcc26f94a8a9bb1ae435986f2a9b70fbc8dc51558c9a19e26ffc1591bfd3ea6883915508fa3ea2a6ccfb108ce4532a6bc50507cd535638084bf0cf5534e26a869aa9a3166c2ce86f29af736fc6bd54cf8ada5336311865092f310cc4bc54cb8bb217242aa54c99aa628440868a36a98f2c1460a831318f944e68aa8fa92272409407190a6a9071c0433d53db8c9a15ca6ebc41d29052fc66eb93db159a0c4c5f853db860a4f6aa62c505023d530e805902f08ce3d5aa60c12b28c14c763118452a6371ba436d867a87bb03041ee5011a6364c748088559201d52fe32186490aa95246384949097b30c545ec4cc78e0a331aa5ecf9708da3e4aa5dc5810cb20e2aa5cc03d06a10d3e1a785baa96f196c16454b59f2a11d489254b39eb609ec7f954b18426336a52cca8514b12d1e1768b4703f50f761ee91b8a95f0fbc9e75375885229fa017c361005e0d7a406c42716c91ede2168d330fd21edc40652c18b1e1bec21684bb2581203621693748d5b1ab440686049ab719946ad54ad840a1a5c180444180a20d0c386870b08824edaa41d48324ed52ae2d384d907c952a63138452a94f15c432854a589a6114a7c1c29104f23e0aa51c4ff063d4b2e96580d4a26344c48ec4ac38a7215243284aa5954a374c8968ac2a6430fdc94c475180ee1d4228ac51526415286314826c86ab14ec2ee416f8446485206dc56b06a9035606a816f01b51d3619181230e992a465488a6ea93b061417e54998a46120c3e787e6a71b149499e84ce950b527411c895b0866282c0ce8a851e821beca4c4a858e12282c2808a8909de13d45428a710d1a4e326c9c6931b25527e3479244a93b08ec543549b8a6e150c3285499a61e08bc5104cf7818e189c67b5497838a02c42f1882725f20362a4ac2e72927192c33c549185ca523e32d867aa91b12ec2934dbd8bc61beca0284331b79522e26a844c9a47159469154899e862e92a43c8fd11f200b29a4c145034a4d22a42c59f07c9342e6858196a7fb06f410853a587fe4ff4202517b9e864e9415145678ac615742b3917aa6cb15749b25241807a49029ddc03b23aa4eec0494d238076348a9f9c1bd27e5520e8e49192a903167c108547f9606336c682547d8cb60b12a3dc2570581026e01c8163013551e61868bce9a6f2bc42808c5493af275c69b5351a64e4efa866d3511039275e4eb81089efb43347c184651ef9433623e8467219951962b793cea40b0fb402380aa8fb75014902921c8d931b2c3648437092213343e9c7db0fa517de19685f70de5056e0ad9464a8ef0ee4a3654758ada1772a31c37328c551c60ae92f508a251c2a39c15d28e31a6417e520f8cb212f4907546f81521002a36c57106bd51ae2b891a700321552a34c5f506fe107aa33c3ef280551960ab802ca8c7127c24e818d0dd2107aa01d4030aa9518632c84a0a8bf1b6c33a545d8832106c374818d09494d4e20c841b0dc64d4a691cd2325414bd60ae92f4a58b0b9c90846958d221a542aa46a98ad2118435482932589516e05e841ea8b301248d354578dd2104c2525455803200a408b4db5802a36d2a29c21d19b551461188cdaa89f16742cf84e4a89b0f0c1af544b8c1e1bcaa24c03b0fc5511e2f68446a88b1c1ca21c6590ce9510600f81169b7710546dd543f8ffe4702a1ec0451a3e045a1e9c59507a53d0637d85248b6f1a9c2b085b68f8f02dc3e34753836e1d4a610cf4108523082a1cc6430c92131aa1bc32b0cb61bca979c5c525e51f3604587cca13f0174a1c50998cb219da6c0d099213e0e847354d1ba86e346c6c0543b945e01a44cc54398b0a0e1aa1bce4b1c7a0e4c71f543580de01b44a654338cc2128aa18c62904cd50be0348a048c4f18ac31386f2a85b1974379862b094950ae2309008a8531194818542794c601a44e8461f8c42187c379542585fa03fc34c86930899) (ReplayFast.packedGroup 6 0x8f401381a500360ef41a283470a7a1e6439f88b1028e051409289211a360a5c669453d804e006c8ff449180de0d141a38d1b0526334a1c7c89d068a0d1c3f7886a83231bfc0c8436b868e0d2c5d2801b09220dac43b8941024a24f437f8d8311410dae248823d06d60ab494d94fd068e0d2c5d2889d071e14f4037854b80da20e229ec01b068a0d1c4568e84871f21ac4908125071d0dae1a3834b174a006c2a7853d0a961514090818d29e622741c7870f107221bc435806d06d50e3e0d2838f116301bc0348850871f006c1de8345068e0d247428e871d12051c3a0872f071e246c204920310a11e8600d834706921e84665436b86d63a1a456c38f1d0d12462488026871f0e3c745487d8ca633aa00dc34729ea006a3d0cdc91269075e42881a9077a075c37f852710fa1fac48d872f29fa1e8445b401b8036227443548a58e1206bc908489d868a0d1c1df4885a13212fc33c401b803608e444248998812407a00dc3bd0036014a440c701235d006e165801b1102221616f802691030cbc248c70911fa1242434c17d2421006e16f88fd003622c443484bd077a245416b88d511be212446e88ad110a049403480b1029a041c5c1487d816610a49308daa90d321a494d82cb05be009c384823b05ae484448a817d055a22b446d92c111c121a616f88fc90b74be4413483d8dc61b023e7c3ad2141006e16f801a8d0b466c3d04491a42205f494d82ac80370b2c47e80270e12006c908817d05ae4a6c46e82ad8cb60b1a0ebc42f126d066637b852280370b2c34280270e1223f41a5834925ea00ac01083450a8a006c08b82ad24221f3c285817d0332041c7c994f929d6075c0f08f6a83330ef4015801b022e1a141a5834925ea009c28588690e1248440d7819911fa229443e889d10b620f46a684bd0fd21f9444c87d5243210dc09284910da6194c4138885038610fa156c2cb0d0a0d2c1a492f5068e0ab45d282dd11a22204464933d118d0ab62a782cb0d0a14f4328802b0036045c47e8021068a15141a5826903ae41c445f82d1055a22047be81071ef122fe165868511ca221418a88be8d0b009c38488fd077a153c015868f242205ec0be82ff05fa082c029929b0d7e199c32586848f9f13c427f889c8edf1f3c3b7485b8056006c08b885a9b171b843604d59834a4872675c4371ab132ce7508ead07263b720c8c191214924fe0d38cb29277109c44b493790a210a4219891b2722249249ac423085a24d2458c321064a22c248ac19b034620f2488c1ab24c1243612a82a09213163c216920c920b08e4013415182a24a0a480c17b05fd23d617c82fb02f61b5c90846478c8e1f9a475c2cf1b5923a622e911091b3115c7c74871868e0d242138dc9123503ae30e80ea896707cc10844ab8dfa182a1dec8d9077a12cc43584ab10e112ce25684b312390ef625383bc91b3129ca7d8937094e153c29e854b0a8a1c3c25c83bd124122d6034949683f701dc2cc81fa8317062c3794869868a0d2c4348ecd08c611e48874869868a0d241a58f911f463ecc7dd84c308be21a2447c65b058503ae075825385da094c8cf9246911b10ac8f64869927633ac447893e909f443c2318f90906f4f0c6e9457b8dee36c22a9c433261d014e1a2834719aa014a21fc25505860b04370949c80a7014c2a98353a1260d4c84581db20750d4e0f481e31fa9014e1a980531dae079c723405380a60b8c747435380a60b8c1de8353068e0d2487090dd20d64a6ca7e91f712350d4e0f281eb2075047611e892480a70d140298e9f20160d140f4911880a70ef4462854f0056014c134811d1059014e1de8053118a0d4c1de82dd10d50d4e7fd834b205e0d2480e88c506a60c0c0c984c311d50d4e172802680a70ef4462805304f210fa029c3bd00a60d4c0f481e503b643c415b908a887f047421f43538a9e00ac00d826906a6046c21fc34b21963dfc233891c86a709e4462433b89e64dfa08ec02b00360472029c3bd118a153c015805304d21642029ce4710d23a3c2b5884f077a23142c883bd068e0d2c5d2892106923ae47658eab106e153c015833b056e09ac72f82eb00a623ac21f843706a61e8c386870b079615ea434c34b1d960ef4462854f00560d1c1398e7f04d209ac5d282eb124223ac21b891c909f00dc0218e468e97158c2dc91e310391c760d282df24391b267df846722c9035e37086be804f035c474891511fa22d4192802b0042009c1a2801b0692236448080b7290e362c427888d03424cfc36484011212023c47a89050e9621a2364c84f0e3a1f94364484f91d22454010801b0056009ca43891129fe2432364c86909620494010801b0056009ca438d8b11d22454488890d0a461b24482471d8042006c015802701ae2364a438d8b11fa22d448080b7064a213c38e4d8b91d22454488890d029e2232488c50519d523661a383491b91213e092886881af23f412088e9122a00ac0108027068a006c1a494870ba210044278f9b122222340ce84ef120a23f445a80b1011e4e4448080d70e561cbc90c87eb2846148446c865b1b153e6e47489150042006c0158027290e17447cd5387894e4e1aa85c0b12a1306ac06b4911886610a44889391120123a6474888c9b17129c2548d8b12114dae0d5936b0a4953be0d5843325753e6e1a2834907f923d61a3834b174a)) (q (ReplayFast.packedGroup 6 0x7ec8258d550f4d1ab6420889a8a8f06ec0de8fc9248e3f420cfc89b03761da4393819f03f6151c4208fd68a8f00ec3b98890833f1d8c3aa87690e4e06ec0cf87a71aee41da0cfc1bb037a3f240cf8fce83f700643fe419f807a4efa05ac14d0ebe06fc0de87d310a2071417d867f06020bac0dd8313062a242c27d80b5033e08440fd85470d5a3f247e88ef7248e23e43b483f50e4e3f3c01e87728d5b0c540df81bb037a1ab47858f091e221f742cc80790ec62c3c3aa8ee90f4e477478746ad86260c540a6803b11f217543b9890f0e4e178c37a875b1aee1f8c35647dd837606f478492471e211dce0a68213037606f42ea82410196500404b80772099151e00d85510a7e15342a3946683f706f41898301121613ec18a814d0fa621440e282eb0376414c7eb8f1500ea00ec41587550eb61d8c39381fb24b6481c2f287dd0ee6209c04b482b83763f5c78a8d772119067e107816b86020bac0df853f037606f47ed906520ae423c0b5907f0b3201e49238b0f0ec63dbc3aa93210f4e41e205ac3010ebe0c4c48584fb062a1f4c0de88510b5e1a9c1088747016a067c05388f88e8f0c041758551037e00a40dd81bd1f92412482990590aca4f6482580430eca114c82840b58ebe06f42d7821106020bac0dd80b51fae3f749ec8fcf0ac605ac7e8924711f220ac3b191a90ffe3f4c446884c82d7006c2a8853f0a9a151c0b540b58036165c0de85af0422023c18082eb0aa206fc29f854d0376151c2b280b520c6419c9ec905b0f4e1d543b1924720ba05ae1f89402816b0c043af890b037e06f417c814b05f619fc175814d0c3a13343f0874702d62c3c05a874d10cd187630e88110ec9214646b83131105210627b8894902b029c287475f84721d7a3e9c1bf037606f417d82f90dc235123afc14d037e06ec11d875f10ae251c0d584330df64c3ca02887900d212c4a4b89431ab6238a3afc23b0ebe1d3c4658315113d1d7e3af874f0fa51d7e0a686f7037606ac219930f2486312c277875f011e540c918475f829a02c42f181bd042216bc30488150e624cec42c41ef838a315c3af81ee8fa7211418a883a8e9f06fc17388408e1f0b8c0df81bb111d05363878233029a1d3c38787d3124e109c497474f837649ca0a6c70f045e053213acfed1ff209d47a9414d8e1e0534487889f10a20c14478414d90d60532244c4ff1205053638787d310a223cc2ed93fd011e21c44798433035621dc47f888b11ce02cc99b814d06421cac397874f0f861fac090848d248650141b4848909de129c4839329094521de21986fb10ee0c1444980b31072216243bc4330df623bc059883910c521c6426884b060a20ea437c5e1102d21ae118870e90bf217c44d84f11129217e27a84ff1271009e0d282df004d00860d486fd004121560d4921c90a306fc0de82f905f6061c37193f290933c5c7058e08908f0634116483f860a23b241cc2df28291f4e06385f927e51c6e3e992908e1f21ec41c870f115e1c6c18288b290731c6c45988bb062621ea3d0c2e5037e06ec16182c10db221a238dc85f10721c6c17288aa8e371c6c4578847114e08e441f8069037e06ec12287a11ca60774740484785ce20e60df8839114e2106a2a82a090731c6c457830910f504fe0d18069027d1e8641f81bf10be01a471c471b837e06f438d82f902f60bec36b92c48e3706fc0de887b114e49e418a88ba86030574180470f837e06f493c46c9834e12dc29346858dc21b64a8382fc8ca7041c0858aaa8bcf1a149c4454f892a35022a5c01b0e0e4a5a2a2c6670cda1bca29ec08125d91466219899e877b1ba4a2f43918cae161a1b5cba7234a4e1c364434b99aa0dac1a583a307223aa21cbc31115f10dae1a58e99072e3a6a1a5c39f07620eac87b434988e2116c8884345861a2dba180c1bf037a1a64180419f833e0674426423789da139c346851080a700ac188830f160d00ae5ca83131559009e37e8dae8043146490e401b913a014c00d823711fa009c94d802105ce4a32010c23711fa0d1444e802b00420ef4462884711520d1e2c78dbc868b241411bc89d046d093e25284be847f0694a06871a846f008400d83bd23e608dc29e405380a608dc0104053885a0082015d4f700560ef40298345068e093a11bc871126d086e0ea927280570ef4029802100360d1c1a4834b174a12f4a2e88db123a246c43581230df6109c01541d7886648c208ed2bd260900ae085893e804322740eb802b023a0dac01094f7068e236c4288c49046e246c45b80b70bce071410d92190f2a1f7a010c027004208fc4284021804e23f4010854503aa0d141a3823f109221040e28e591cc60e4c72b41d783ae2494015885506d6238408e88770246152c3d080268a9700ac11c885483af0dac470811d00360ef4a80894110ee194c09393790e7a1cfc3c18799056a071445c87df11f900ae44e836b005653dc46d402b804204741b5854503aa006ca7b8925005639540e28233116d00ae1de802100a615140ea854f005619c40eb88fd004e22dc17381c504d223147338e350502394a0ebc0cb03ad14f600d83bd0321047644e811c89234b24290411d892253dc08e44919162152c435438f8e0e19d21b5c36b05c60b941a3834b174a0ef444e80530ce20e3c29e88cd0922249229ec345068e14f43f788c48a7b) (q (ReplayFast.packedGroup 6 0x21e60ba814690ef188c683926890e3336c20e909e822310cc0d5926e801b1274581865d04d10006000800d022121ae11993fa90cf1a3435f4863a262427c68248618dd21b6c33b485f80924eca42cc57d27f11c6e38d887c8037006ca5f48578036532a3fdc01b0ff5214e00d946a8d2b006c34a415b8036056a428c01b2815213600d92a29097006ca10484580364bda420c01b287120fe00d92f282db006c0b6483b80364cca263c01b098d02e600d80b8906f006c9c145f3803617ca415c01b25e1205600d928a8ffb006c91a47e38036472a3f0c01b242d1f7600d91968fb7006c8cc402d803600b22aac01b0aa91f4e25b8cac8f971c0c9a347a18f96392a38fc5630e3d1e5e7f392e11c6d1df627493a48eef002469c81e11a2d062e32c84bd1a6906260c4818a8ee706fc0dd94b683b312dc0ec434988da0d22255c5e309551d9e19788368ecb02f4a6d475f834e52323a7c1a725811d1e0d687da8df3277461046ad897a50620b5c16b260d179617194ea8aa31bfc85245478c56522a295c56b26c913460409204898b04a4a3d448987d65192225c15708950f7632a8df086031bfc9ea42b18be20f720fdc01b0426053494e41d98336363a0ebd27b28b505ae0f2906e829711d49d540d3860644b205ac0c51c31025605e91b88053084c1204007805208e40df81bd000e49e404a80b50866052a04ac029012a06fc0de800724f223c444f830903b102d60148239037e06f40039279029a02d4108808f01a613140a5c84b10760c243a7884481a700a411c81bd0422387c00384ef0296401205ac6fb029a178c0fd8029065e001c2d785db25760c04448816903ad00a6014888b037e06f40039279012a243c0a680b50422023c47c80a710e2122426240b58bb623e2014c1bf037a001c93c80290422176c41f8890805306fc0de800724f202540a6808f00520c1418788f1118202d4438820f098a13bc9f440b5837e06f40039279014e23b2014c1bf037a001c93c8095005202d4443889f0a560bb40a681bf0376071482f4095805202d40df81bd000e49e40a6823b0ba608f41088871011e0254069888705da071416987df0f321e543c2921905621b4c41340d383520534058830501a61f7a04ac23d037a001c2e982111c3e08ec2fe8029016a06fc93c869d029a00940dd888b11ce0bb418481c520ca3f2c2dd87ff100e46ac3ae87a720b648141fb905d20c613d49ef4029837e06f4003927909a2025411d85d311ae222c47382110612230c17181bf00523634150409589a202540df81bd000e49e43d0816b11a514ae2198891014e21c2268c1bd000e06fc93c84d1110e220c181870f10fd13460de8007037e49e4182830f11a61c3c46044cf8d1a4012180c8f90472214a0fdc1ad035606844458239107507663a788ca82971a3442f40b5816a08ec05a81bf037a001c93c823903b223c44258433029507660a681bb037a07ec7288e37038a076473482e502d71d3c0b541fb829a06fc0dd81bd0e9e1e840b581c520920914422806910c105ae44183091179052e0dd81bd1fc6413c0ed8e70816b02d40a58095812a23e20a5c007029a06f4381823d0ba62134108808f29da489447f40b5816a06fc0de800724f20534182814b0e0608f42e988710422023ca7692251125052e05a83051122025604a8006816b02d40a68213048206fc0de800724f2053442587030ba6084404794ed244a23ba069c79d0e62034c0348862816b06fc0de800724f208f447680958bb60252003c0070ebe23ca04ac14d042606f46b58210800f1d7c0df81bd06020bec17c87d30cfe052c05a891311c6251445182d3000e025427a84ce812b02543f04007829a02d43e988e3038a1d7c48981bf037a228c180894505d614fc0dd83c7000e084418788cf09ea05ac0fd8fd70a8e1d8c3ff8c5d1f9e4c849ec82a683f705ac0df81bd06020bac2a8853f037607ec82987470c660a9c9909251209648f4828419f833e491a0fdd2470aca067e3b1943e800f02d43e988e3037a228c10783c7029a07143af891303760c3c0038fc91e1205a426890530e4e07ec3ad87a72095001e05a875f122606fc451830f119e0bac3e988e3041e0f1c0a681c505a606ec923859900f21da43938007033e13447858f0d1e322c3c14f8ee889a300ec3b98930833f06ec77b8fcd1fba058c14f8f44800f0bac92387630eaa1d9c3be87690e4e02d43af8913037e228c18787d311c6083c1e3814d038a0c040dd819f1f963bdc00381690ee6143c415419f837e06ec3f1800700763c2a05ac1bf037a0be40a587d30ebe053442881c5016a222c169819f09a2083c0df81bd05f61b8c17c875f11161be41e3831110fe0c040c386ad0a5605342f283310f2a486495b91b9112517960d48815107514ae0df81bb037a418c8298fd720da05ac2cb80790d4e2c3c848829f1ed5134618084d11135067e3af81bf037a0be43e98851016a222c169814d0602226c0e2814b05f619fc1758211033e0f1c268c4f30fbe1e5c96e419f91160c4443f81bf037606f40cf8ef71e163c2478887dd1e1a166403c87670ec62c3c3be87551dd20a7c78c80070fc5067e4458311029a226c0df81bb037a067c2a3803b0ffa413482e807524b614ac2f287652776134441387770fc11ff601d81bb037a491c03b86ad20a6) (ReplayFast.packedGroup 6 0xfcc0ea4cad857e0652006d1f9001932ae23c88bc994722f423e9280993f167434985548a2b145433085549937426425f417982f229642588c10993325d44e3831313e5325e1bc8586992310a45ff4179896e05e245dc8bb09e213cc4f94c8f80362182645c32d0efe488a224c6950891321e233847d1e6d31a6205926298c73bac77a84651ddd317e239847508de44821c3c77f070d317674590e90742436a628cf8721ea11a487746638cc6197c2aa4c498d2a31060ad84ea986b1c04109814d0cd230862fb801a8b4f169c0ca4bf98cd219bc0ca4be9804604ca5d3c66b0ce606525c6c0070fc227da5c1c08301912dce67d8c991d4a0e4c75847cf9b022dcc3e78e6c96e70e4c1ca8e74961f30dc5724ae98e0e2254544c84b0ced2a0679d8db71e4929f68dc909f0fdd29ee2c387e0949727dc3708880946b1a3c4fbc64b13df1c0435f49e5884627124ebc6e10dae19da4e0c1cb0059251e68889471c7a0ecc8074947874a0e9c72549458a2647ec28349438a322e4a4a0c28b1ea5098e1318554927b464c1df49399a6a19e42b6884a926f037c06e8182926b15c4a664931926224d44a6810d129124d6083810b12cd24c64ad899f020a25d2497c08d0059249e34a84e4851f059c3558ab4822700e439c872702250a2e145828f205924969c993fa9243110c1344905920a108c482842d17190f9e2d383e689c7138c0c445bb8d5616ea48ed02b0d56409a48dd18b1381245e2178eb2922b2a943b3850116dd0bde17b820692271a340af490f80ee013a1edc15b07b6023213fc27f051609cc7bd427f9f0a09fc85b490ba04e059477f49079df63ff40b28f4a920b2de42138b72920714042798ae882b3056447fc1550059022604483e48f8b1f1462548fd825203fa2a8c42d0aa123e625d88f3885e0642478cd651e8523be0d3806f0f6d23b60b881d88d0b095434248e7a4ea168420048e58772153a471c1fb0459016602c80550305235607e862f192122fe01b88be91a7088c0c148c98046046a45ec8bd11923ee423b8f8e9193117c2308f96917b37647e148598d1e1b02417c08703051ff632d8d5087c702cc2f092aa87c30f8c1f085a709d108ae1158de0826f196425e867a80b7016c09b813d02723d2a09bce3b0276386a02dc1371c8d0046008805a8eff004442c45cd802217322a2c0110a891bce00894308ddf00446bd46eb80225342372c01129bd1b7600894a88cfb0044a6e46298022342a313c011294117de00885f6889f0044227461f802250b230ac0110efd16260088dbe8aeb0044313451d8022187a28bc011286d144e008867c8917004448b4443802218a2205c01126ed0fce008927087a300443fe43cf802247f20cbc0112375065600886f2830700440cb41798952296a084c01100b60e1a06dc23d0df1013e950803b278d00460089381009d01c652c8a89060e292a027c6e513ae1bbc0ca86dd0306145c375804f01b6323c66480711a3a122c7ba81091a4234941e78d3f1a560384309882e80e3013c06d8cc9191e1bac46a81790ce204240388d43075a22f423e922a81b7234c02781790dca275c64380db19463dd465583cf197e348c65743cf8dca18544eb40db87a2013c643817907e60f3c06d43d19192013e1e8804f195d0fce23e84671986364465843d1809e0fcc084404f809e0f446558d250dca275c2ba8da1074e1b944eb857507a236842b5803702f234021e8c6e513ae144c28b8c68809f1b944eb857502120f44647804f1a390f462af85890a3a010c1a887a303d20f448d5840b08124eb41048c96879f1eb43ae87a6809f14741e78c3d009e1e8c38681e907a22fa4221401180220422470c21d04211bae36e86eb021219d4008c3d10021237e25484b714d123765fc84b114a5236e61a84b114cd235e1fb91be91ab346464f88d383d20422468c4a70cf5233e2548a34919b01a44cf46378c2e18da465c00f013523164e0912b13b505e60bc826f118a323c64d8291191603c48c188c980e2321a462c109118a23246a1829102f2361c68480f104de460c0388cde919305e41378293052a345467180f100e2460c66448c78d4e2a020bcc26f04f604640bc48c583c64f9a461c2dd05b2294a460c8ad14d91876176861c917f034486648bd8c2e186469790211a29229e4538aec915b12c425d8c4087a3070c1e881e3191d1b9645e84ef0dca1b7436188ad0bb622f645f88bd228922fe278851309fe13f458548bd8a2614046b648bb93de13f44fb48b99bf62b4a45bd22714e612dc62748b3824a24fa458c8af15f213cc57a48af89ea140462f48ad8a26146e28d84ff18a1146e57a84f115e1013e02780510a3522ae1b0835f002614dc1c347a58bf2145c1968cf68eef1e943bb48a98dee318a453cdf315a121a66ae8a01060e280a342c2e10d0a36e416286d710d1228e384886928f91736308944a8b87170c2e685549143176c9f4489f8962109c6ab489d85ce4e9a44dc4a71136109c54384a928c22a2a44dc4a714f612a4a308a7c912b193432285549127336c581489181e20a7408d463f8c32158435385970c7e20643b18779168d22366b2826c801b0034095849e91173eec8c08f928c171bec30548878162044202dc05b13c9220e37d92cc90ff057434c8d9890fb057434c939308a20bf243dc0c50059)))) (q (q (ReplayFast.packedGroup 6 0x22f665188bd08f632aa86dc65b0ce92e5e51b84b1172d432e0e483909a9f432c86d46dd8dba2a125dfcbbf0a92529236ecb4d1a9e2e4a271c4e30db9436e51882df16c535566f68625147703e407a8d5504cd1e2637a85e10f110f962d183e4859f0b7416c82cf14753ee63808676999f072442b47f5999e1fd47dc50d794ce2dd40828ae4a19b295c2138a5ea1970b7416c8a549bb31c146ec50b78ca2169e6d3851c8b47168c2d350b5960a10cc4ba50a5885a308a532d21314ca108c53f50a1898e516a626c19316cd278690d89e1085231325c2d3c924152df65be8427170933d667a8433084e26726cec27d05263fb20a2c145034e367277acc23180247cc62948c391863bd45b050939712109c5c95091958651d2847c517195d42361ee85f31c3d422e00383d0a0ff19241e8507992c2109c4ac5073883610649b9817f031a37f2838c73f027d41be2d485a517f141ae16c82dd14b1278e21989e2a0cf10cc2138ef9138941964ab843314ed418e195865b0dd52f765c284331335187e29b8bdc8c1b183430f505f8bae2a223facccf0fea11e48bb505d8e022a2282cc7010d8133561958cd49e5f3cbc0b18faaa0af0f743fd50538bae387a828c7011a01413e3a1867ca09b196c41b48e78a8214e42a488e69d9b12ec766504ba6e616fa824d1191f7a11f48b9503b89fe13f457650218e86161c1e846d78dc21b5c33a5017a02e4fea80fc7cd28e64fea089c1630225405ea399086a01f06445684bcd86262f32802c42717a13fee4ef843318a53fc697e847720793f6e25b8d189c3f1c0470f4fd7837a03f49e8820300592b265648b07060e2b5a7eacb010962282a7e9c04d0866064c4e34d7b8cde35ea7e8d11725fa40e257ecafd085225ea7e7d10725fa40927e6c4c7083d3f2637086e30b0d3f0e26f84d507fd3efe57b842715dd3ee6892847b223d3e6e33188449f2f47247a1889298c32bdc6308313180d0d562a483549f270a4413c8f809e230adc2218f109f1f2e040928a309f17204c8d193de9f0f0a4c97e48bf874e22fa459c4b1116518fe13e863e8fa7069c3e94f7d8d125382477c4bb11dd3dd62b2873a84bb1a4c12e4cf1808e33c27b7c1a123e10f3631283cc90b31c1442c48a385ca228a2e1c0070b8536461f8853c8d2310ac963462d8c5a3642225c6910895134e26983e90a720f94011853b08a50fce0e183f29ed7160c0ca4f3b806e4332299c4ad29c5110629984409e4b0554a12475386821d4a41dc1bf107520de6ca88369e33107466d4f159922270a788c5cf000e20fc40a858697532c940e28ba89e1f09641504f0d85220a4c7c5426382aa098a785cc470852277a62fcf0b18be52f2785d117223a11ec7c84ed9a13a440483990f900f2441a2cccfe50b3240922f3c42f0bcd0a2e1459398905320a476c4f09852609f47f84ef7896a237a77ac2df145d34465e6830d17f90b0668881bb058132ae2318cab22293bae60b831515ad21166ca88448edf1dbc2414263800e098c17f4ee981f2060a73fc2df10d239fa12ec25d05f53b6652a82d3147d3b3625a8a709d331c1c33b4df79bee3a6273fc2df1cfe294275cc25b05f13ace62482fa96a71b14433850884c7081413182fc868b0d145a94bd981a62f62758c7db09413ab61828be09d5712ec25a8a589d43021c1034e99979e2b4c1868c0899474a04651929511793a3e5548b6106262dea36ec40b0db939b67368d369cff0c1468c4e6d89fa13fc57c4e598dee191c2924c259d8644241d6915694e7309425784bb14e530966128a629cab1964a4145158a2a0652729cfed2046406c0758fe29ca317bc60c4e1f9096340435781949c33016490a4e0b8c460a9a6fdc6a71d9137ce66d83be9be3336c7ec4dd98d1a06526e9c2df032136fe8d682ac9b7b3fec87881e91d1d36e62f485eb112a21826dbc1c303a20fce00483f29b5f343c324854a9127224c6ad4c4984ba0984174437b8742390a1bcc37906f631226d0c15b09cd36660c2808d0fb935ee3348d7a9b230bd407c826c92430bfc0aa892105f52fa65f481829b1f14045724d879d2243cc0f48ffc9b0313d41898c7a8677304452c8c170676304a6bdc6eb112935d660088b7032535b60cb81169ad7071495b4d5d803a0e2a5d9cbb31659187e30f94330aa919863308586992f198464b4d578a164e926aac32903050426003801b0d7d00460088cc3021130de38186130dc64cc2481c903186e2bb2585c4f11615354e86b8d519aa20ecc1d390d89a071b646814d519d0a0e947494d45832e36326a1d35f1c8134fe1d98e3e8e430e641cd8e4a8b333f5480b901d00f3166403c840927621c825d9c1c5176530962588c249a6b001c0164d2f8c3240b2695c2f3174d349628488670a21348681d81eb1c8d0d8e0e881cf0a6e0d8a68ecfd90eee0fcc0e84d1990d2284a68ac51d08860a9a4a0c31f18010a2e4a0828b051a3ec2688c6630589342e02493f69a13198c1644b099aea27ec0868a14822b045428084f316113406425867499f7140485a4ce58d3233925f4c01d17d133de1ec91b899d7354ca648a868ffb1c243fe4ce380b2073a66fd41104d13356331819499a70b8c44a86769987330c1df4ccb877a4c6c44a82e899933b6488d83ad22e1330e1e284bd1bdd32fe32d82e3110132c63808516995f) (ReplayFast.packedGroup 6 0x4647c18f9f208a1b7466c504583a2338c31683f29f3f35949b046dd917601a49428d7289c30b94253832705963e7c36e88cd203a0464270502f9f5250ac7ee44e187fe22f48178ce301f61382817d27319b233d41ea8b0aa03b0bec17c81190d26341c45e48cd91e2046445e46dd8dba23345424f9f82323e7a7eece4f208a078c7ee4fef84f20a4c8698fe583d23a0a7d4c47708be40da7d2ce4f04fa38e27cfcf83207e23c445e8a85216a4a14034831513e53dde5c38aab061a2d5a7b8cf5b052a4112075d02f1fca40740758fee9ec30a4c1488f771f3e3e9403c8f709e131e3418e478f82c61e3a6facf93052209e40ee8f609b3b36746fa46ed9e12410413c90d08b3f167c13e94e88b3f433c13c903c8a2b1b8437486ed0a2902262cf8088947728ec1344b89a6e6464c76b43e3871a274c1f184b51f510f8e5b38b93133e2e240d486fd07c54a6e76b91930d8d4a4e81f8f8323f20dac61c843313a923c647893d0a1ff1dfc2aa4e0b9e86382c2294b5d95662e6c1868b5ca15f15b433490910dd643da84dc433095212dc4ae50679b52099281fd0ff205a0a547a94f8193d633d4833831515f93c1604582f3040d382670481eb1e090d461a885b8922707441f9868f038600240e881cf19c60fcc00e801f12253ca60f281eb207d344e13882851a253c9e97792931f6e11947ca4f239ec207847c04c878d2a13b2631cc63190e3c8c79447c596de2a9c5b287c516213be63f086be99ff426c67f90ae9c1f10bc77c4d5d89fe064a417c083105d2a065408d5d1c2e0ea47074d5d87560ed479342b18562357294bcad7182613ec60b4d6f885e265a68bcd1704f235ba647c0070bd217ac64752958e0e001c3218649102a184a948cdb90c254a2e1ba837f097d20fe41f8676a4c301ac0d592610ebd4a0e619842913b5191e37b864703313bce0978ef2a50312541c1527b83560662125c597049544d6715847d1db53bce0628ef29df33be489a896c9d1f471c7474cc18b2e33021a8d1e306a105b6003870302d936660c68d98810b02140c152758dc2161a938c037008638ea937c5c51271237646e84bb095e296a86cc18700bd3fde86c8e8503d23fda92dc23319b5491e68f91828b131624055428d95e230041828be28497159412591d484ef3a5c14b8e2284e709cc14682771c7109ce74182731c9d48f61028554a46b017442248df80260e2246dc8df11b529462859473159121a64348d1914c20c145285223803e488a918ce8b02723e12915c3f31c31489e0ea822c9e434c6c2234efb9c1a3c840f48efa9c83390403c8e36a427130c7c551198cc60b1a76bc5f9244d377e6ef91191dae0e9474f511987660e9c88c4d219b7a34840f39212a44f031c116408181020f9a911c01d02be016290fc01328810b0e33182c28b431684384921120c624064808626a437106420e8c18a42f375c1e150e9830e08b2320ccab04d918ee77081e71c990de61bc9250814b0d64052804a8a5b1904296863a9e333c6493b4ff9a1d23a2c0f48ff8a427079476b4a298ae20f02167c2cf242628b41698a28a4270b7c16b8b48a417131c04a4a41884e290224fc42d1c0d12768e49193093a127c2c18cf2a40f51fc0e78cdb03a204bca1952058bc6475a8feccab04d547de13491f9298147c626384188f1f044c3c78316961713fc27e8b0aa31b46346044be786060c445f34eeb80a63bac5b351c7a38e2ff418a8ad0a30312dc68c886929462982474c65b23e1236632586d713ed222e8c0888b08de2362445d18111d2222a87cc66f0a3a43e27c8cf911f66117c7dd446d88d611b483d484f9fa2530c97e884ea21f118c88751f18be6432a8e5cc2917e60c4c5704bef97ce30241828af896bf064c5f94ac997de2b245af8c16a38f0c441878aeca377064c5fb51afa53e1b028d2cd650a154516618931f16f540164468f429fb72fdc61d831315c920365eb819310192fae5f89145084e2fbc5f58fda9f1f40145f84f119e223e0c5c0cf8f170143fe14990fe81a7034c3b38bd297df2fbc5644dc58c2648946e251a3a38e4ae222dc45b08ea3d528cfd19f22da11747e3519f88b611d47db4f6788b611d47b34ed9800e0e3c687883f8caa195c41f416d8ba605b430945999db24bf42cc510997e210cc8974ee9a2124bf481349eb9dd2278e213843313d501364f1804ca33712a425b8a8ca103455c84081dd204d466632c87430e0221440ca519788de11b47d8518b897a2c0a8b8cdff0059451689d8427277944ee60584b714ad227e8178f5708d240f244dcbaf113e226a896c4bd27fd34be6978feca2574bf48118465205940160c99004a2373d947d681dd1ea52fae1898bea953b178c2f08a9ca1534524854913b01d6430a865d0cb07a1445625b8144a223300462a831116fd441e086810b140d43d687a910196c62aac1898b86a1f31a6c5fc49e3884e278a87bd0570afa387a829c5c720a541ee83d912503ba404a87ac39718120c545694397861e0e5a5c0c99b16c628c4a738b80a1e742f4887910101d6427263bd21f18ed43c62fc8dee81c7409c7d5913b2152038c8ad50ef86ea0f5c2aa486b90d60842870c41d24ed17c620d945b0be2103286ec15b09d941e683c843326e91b764a186dc9baf375c66d4ee993f210a46384cab81ea3ba2651c5eb0b0d)) (q (ReplayFast.packedGroup 6 0x1f4440486310bbe1ca421a86050f5a30f423f4d759d6e076c83e4d67800e175c2e3884b1ace47aa31cc5690c7247526b3c02b000e175c2e3884b0f020b8c105820f097a359c1df8d3704823b5c1c5921f1a29359e38086b30bee34dc1204d3b897a212c38086b3243e0efc69b8241065a17dc878908a9a6f06048274d19a5ae00b21b5c2a711e20daa3c0c1c30012413c33e82250481074e8c981d319a90c6e3c0831a99ff33fc8958e53217644145cf8b992751345615388f102391b0600385d70fc21b0253dc0070bae29ea679c18305ea47f262fc7dd059129ee36086e314f5315634694e497fb2c142188974973314ac2b4855f22492e466bc84e6946710ac40b46e78dce3ea4519433b83d20cea567ccd9067624fc0f4902e94cf398466c49c19bfe270249fd3f5127d28cea159012927f444c2309124922b229c28188c59d5a2ff2270cedf0dce07a427046e7a08250a480644e1a2ee447c2329166869321a4037806911890cee7698e9d08c23a9a069d29b048100ae105834900560cec27087df0dce034a3facb9509e62e423efcaad0a022dfc2ed8b9488db13c427e8b98805700ac19d834909c20ba43ef82b708d91f7e08c8f830dc90d2619d84e104160d243ef8d808ddb3154600830717c51286533806913a90d2619d802b06920a6462f847708d64fba1a4c26f054e1b9c27082cb041600ac19d8101161613fc27e83011aca346456f8acf096e4d240378ff1213a0bb485e433b869200ac270820b05960cec174865b0fea1bb442c82b9056e128448a893f02f20c4463b493f9daa40e40ed9088922b082c42c84a11063176c6ba47f596ce3134519831f096212ec8498b8f275e2dd2306c5d70b8e414219dc02b06921384105820f05960cec14c860d1592093c41889150fea05e248ac49d19b120c679c81931f76058c56b433b84160b2c153860d02022b246b2824f05f60be4370818509420cec0c987f598ee0c4c7ea460d8dae416228fc1c32326002425186d90c190d26105802b0692093c270820f0b5e1b9c5f88869096e3b5479c90b3222e40e403a856b03d222fc28f424f9aca3d0c1274349a9e20d24890845922d11b9e2e385d70056001c82846e589fe13f455585db1569093e17d82f90c56341a015c24f0bb61b9412785db0bae00ac25384e104160b2c0c987f505d2434413786730cd641641538cd90dce1a343898db5243e073c1f2823125363c543f78ee88feb129c16581930056138410782e319b204642c982b70dda24fc7e047df8bb61b9628d868d20b1050e29187e90e7e05140a18069024626aa127c20b09c200ac127861f0dca083c17187f510611b9617490d1054e040490f81d50fbd093e01584e10416083c3728231122a070c0048cdb0ce619ac3fa82e324a2073c60c817d003e093a3fac4a705960ba408c82b70fea3e0c49f819313c713fc27e8ab4927f164c55384ff250a07a47ac49159062245415381010fbf129c16582e319b213fc27e8a1315822b7c69d87de922b0b8c86848bd87b600b2418c119117a336442c84ff09fa3e0c55a46e58056138412086e505c61384120820f041600ac2ec86e51062088c112832d03620b2c86891930ce619ac1538101032e24545f884a7127e064c3a384ff09fa25f249fc3bf094e093c20f87ef02422fd481d8d6714a5245619682f9030a093a418c2e31dae129c16590d119b21f6c5f884ff09fa278c0c88ade8fb7001c12e82f90be643a2372c32d000e082c17481190cb619cc45e88591f061b940e482250aea215a372c2c919b2061441889148c5b507c82243ff846237ca015c02b09c20b2c17183ff20b22284253868d0c4e464c1df8ef48c4f146c66c43ff80560b8c25384e104160b2c1ff861f0c4e24fc69b8cd88c4f0b8c1539297283e1f5c6798231044a088c0d88ba70c5a060a1ffc5d900560b8c25384e10416083c1658627053224fc3ed424f87fe0efc372824e927f0404a63893f04622eb690f81ce927f1bec64c87470866296449f819117591f6e0038db51592359417d8c9f0dc60e4494593a48c4f19cc01582e304de1384003820b041e012c15392972326507c95c8231044a088c0d88ba71a2a32ac316888d0c4e060c02c81330fb612f46ff83d913a61fbc4818ee8a573507c1719193208a1f5c0e78c1902fe150c1f9801d003e107c1ff888d07cd4a5e66c8d819592359494b8d811ae54ace34786f2805719cc270802b22221b043478b7f18020c0c5f152ab98a630043a389dea5470adc90a91df1f0500ae270820b0bb64a8c0158b66a5470ba408c8f83056e3364069c0d300a6359494b44e185ce1382928c1cf208a004c00f92b2a1a30a6447888bc9eef336c0e88ce31832160c0c2818709c61292466cfc324a121668688f4289c3138411783350472001c2d782e510b209344668f77219f175c80ec5c71a013dde30f81d108d92336105833305ca16bc11c822f10b2093446684e1066a001c80e8f770bae1b0437187e112260e449458cf524e509365a68b1512862e4c4cf81c50df6093242cc2e504162164466929c90b30b94117833504720ccc105820f219e1b0442c868904ce4a7608c8f8288db0d4c2368cd889c317242ec833509c24a7294fd30f28094a760038d0089c3176c11782390666082c10784e0a3cb004c98850d19aca4792867c327150a) (q (ReplayFast.packedGroup 6 0x44222cfc58507e63f0c6a445819fa2245456445478cd219bca3a939f0dd513560148671078a19bc003820f0596176c2e386af003630d41f9854709aa08e44e8891f24e5151e2ed80290c9619c4337800701ea42bc1a544d58bb616bc5f98c27165a06b42f18817170a247c42089d10302414a075c0eb25fa43ca1a4c42712e5074e2c0877f0bee4cba033c327045e169a015c37f0cc100a601481d300ce00ac22484d881eb358c69883ab075232e2015c0670692074c014802b0416135411c8335045e151c2de929301ea167ca2188da8a8f0cd400390ce8a572c4c5178b7913322d2c225c1a3116906d67f78fdc81eb46949ae406789aa08e419983270052074c22480f50ce60d2410784bf1eee019c24a81b5023219920dac349097e00a40e9844901ea13541998673064e3ddc03384950232151a033c02b069208e401481d30892082c10787ef24e621244e9844b07de517442c85bd1fde06d40338d430a5601dc45f45bd96ea2de4589899926e22dea225c50716e230a46b2830b17b50e06219899881eb074c01493a100561ae42e385db0052074c3358349000e082c10784d5047203d42de86b90d661dfc66884bf092a0e0422540f5897e1fbc08c860d1f06216483380f5094918365bc8b1313322dd49b78aa889ab00a40e982e88897176c08c85090eca012c0ad434983a600a41a48449845e0ba21a4c349078906d683d827d0369105e25b88ce87c73fcc7e581e31c710d26339866b03a600a417483270dd608e401580070416083c2d7811900960efc66d83e30a22142c2ec83ef1aca0d245d3877f279617ec2258377082e22f21f1c6eb000e082c10785d70bb619f42de8509082e104c26383770896056c49743498dc613543798f83023a09320e9c831089208c4117834903a600a401580070c1a0f8a038c4bb096a01c21f1c1190a22142c96a83e313a640fa418c449045e0d240e98029000e1834747444985ca11241a484d99bbe1fbc66d927307470ec41d183af1d451126014834903a6196c1e48e8e86931364118822f03a612fc339906310621fbc24a802b0fde00a410581190892142c7758d6506924c12224c0070bae176c35984489063129c0e9802b09b208bc16580291d1e08bc27785db16bd13660e984d9097d19964249273023a2ff45428f6302c601bc1d28e2e8a8f04745ba8c3b062a2b9226cc2e50cca04c40e984a7065600a401580070416083c1208d2d0ce6418c26c84950a8e02f4a3487650a22142c2ec83ef190d1d962ed86b30cfa1424a2b84ec8a8f082c015802903a6129c339906309b2336c2a345bd8d6619f43bf85fa8a8f129c27782cb24e6064c5fa44d989de0b2c3f78ba5049e21640fa8d5b07e64a8c0c98b6083a70f142de8231045e0cac014802b09de082c16584a70ce619ac25e83bf03a6136476b87650232047442c85470592145c0968dee8ecb3f4c93944d9844a088c93b8ba7237213641f7850683a700ac2de8231077e19cc83184bd094e08bc01484ef000e082c16585d70bb61acc6588c8b03a617e46f78013003e04b408d931310b204747e989408b7b0f14014802b0416083c172866b097a16f416584ef10623baa2dec241077e46b466d82c910b2046408e447f802a23221b5c3f30bf507d6359862b29a500a61738028836b39e482d81db1fd5051672b81dd1d45019e71f8e411cce395c7c38e34805300ac105820f0b5e019c014814507de06d41b5826f05960904109841d03ea2fdc61c8c2b13aa06a42f08a3283eb2a044a38d5f173e2e6429491d500ea1d543ad87590ec61c9c3fc881303f207d49df91030a6216f21b5c20f028a34b42ed802900ce082c36b82ff159105160148144836b00a41e24143960a2b5c0d488168053019c015820b041e050c0da85db07de09bc7ed87ef128e357c5cf8b9923aa14a456487550eb60bac3b1872706d621c477e802924b90dae065823119b6500477e41b580ce00ac105836b036a143a1b5c2cb0056019c0a184a709de001c2eb85c70d661ae41b591bb0fde112649981d324e50dae015820f0cd634da0a1c02b0286176c033820b06d5050e0a184a700ce0b2c955414380ce00ac10581430bb60dae28581b59aca2b220a1c231071a09bc003820f05c619ac28885d70b8e413c69d80091ac606d49ad933502c63382033c20b05c6050c1b5829900ce09bc01582cb243e11fc2ed83ef0892090420e86d705f6274c3b284b51bbd1d968c08fce889300ac2ed820b041e0b2c1188d2d039e0be427783bd08921d94466cbeb24e5183619685d70b8e423223fc143028b00ac003860d0a21050e0a1806705c600ac105820f028a176423f8d11048219cc25382e309de0b2c14c921f119a1f6c22448cd87de1074196826f03aa08941118a7d195e150c46689d319fd11fe17182311a5a11fc688c2a711e21e068d1930503d23c9a23fc4a705c613bc1658299243e0be40e78449a4e62fc40c9842d1a222b420a2c02b0a22050e335806705c600ac10581430f0234520a1c6b30bb6175c3358673000e083c14c8d37048217dc3fd84bf08921422033c3c505c6082c1df91931a2a0b8c1df866b094e359c015820b041e0b2c08082990a2217648c984ef000e16bc2858de71aca49cc5f888691f1e0c040c98433028a148c1ba81431e2e019c7f387e90fd6215c34a87652802) (ReplayFast.packedGroup 6 0x369239bcb8716c60c1c5ab46a38322266458842898d460a1414482871ebd1a8e7869003052a3d2a28ac6d90a291a860d589968b4f37cc7ec45999be20f0222dcf292509086e64f82fe83f709a4131826682873cf478181e91c29046e8c7912f137e0c144be40e3a5d200a2069c6fd066220e43cc817520e1030e22d903708ba3d7a010c0290186082c107856f0b5e0d7c8d383eb07ea176c2e4804900420904109841d13a62c4a010c00705960a9c42582e30482034c478821313a6050c07184a7097e2a14010927310e22e445e9900f0d4622ec5078d7308c631b2061c21b023600a425381fb0186122410582cb0b32090420e85a71f0240fa2d3c6e5138231322ccc3f50a21086e0fd8118823707ec01480c30912082c10785af0596086c1fa811b0482084c20e8f810285046e014856f000e086c2e4835903f6030c244885f05d2485c08d421b83f600a406184890416001c2b785dd06aa4a643d780170436166442c826b04d2513c98b867d030e322c4f04599841646f41a2421b818614420fdc0290416030c24482e301a609041968213041e001c2b782cb04360a9c2cc84a70ce619ac25e86eb0bba4f841ac85a713d6442412e825b0aaa17cc0fd45a781c62a14939819103862b7c35087888b330b8c105821b054e23c401480c30912034c1208213041e001c2b785af0596169c1fa83590286166439b825d04b617cc67b4737a42e23322ccc9eb0e6e44246b285991175050e89c80e3150a465c64c8b0515f617840a145a78052082c2b7835513c21ebc00b8511111a19f210dc20b0052030c24482e3000e15bc16591dd00924a6414c85c9109633cc25383b90435089e0f491568437090419681b1243e045c5ce80ef032e0be42738223044e161c2d3821a99e700a4024820b018612246794cf7a42e238a679c29904820cb417180d30362045c077819705f2088c5f5c8cd06a527063728cf5068a093c5ad48d386ea17d420c41fb91c607ec4e0473797c23f4a360c0d11175169e2d38bf1086622ea0afc15f04cd19f6229851b1f56456c8a791491d861cdc81341d38b3a0ca48de892102bf0cac15d86ea8187030c12041339e36270a061c5c70bb6082c00380290ade0cb4380884b0cfa074c82c86c10d1a1a3c42880c3211a1ebc1dc8015002e29ec86581b102be04cc469467d8bb600a42b785c7000e212c196867d0bf22784112927296272c4c0714b75a3a600a21c0cb7507022de23c4cadd15aa2b643c48ab895cf2fac23d84611f4d16f62de8ae709622812670d19324e5322e46491b91b36131a61ed193243530d67078e8e9193107466d88c89867131c8dc4c2b92de2bac2158ae2804300845764c29a31200b25fbcf53204611a48164b5b97d645242348faa8af32d6c2bc8b6897d73ec48a6846322b52f867dd916f08d2458a5edc229039d2f668168ec903d2457a5e9cebf204607a48a54bcd89fa526208dc66302352e667e4855496f7030420f4b75885a10bc4d24b55805a030467b46618cc227325a5c1691dfd2c4e81f86e4958b171c2eb800721ed2a9648f8344902f488c90a4393872639ea010c02112f910e621c8817074a0e9c7714a9d9f1a3eb41d68e2681934fec839405780ae0322542c16702d23bb2540c29104f23dea368c6d125751f7e4b3843315651b9637287de94fb0a64a394a51a69e30f2519d0e1077d26de01b80411c3526669028b6c9267187c6bd492f856e504a48fc04523061f0407782f8922b2d545b083051551233e5b38bd306122b5a464c41b0832031498848c5892a114223fc47f1ef60a54864447f84f609f47d8411b88fe046c3ee80f1059122fe66d82c88747377c1d188bf07520ed474d48bf8746442c1d58ec490f70ae415d8cf30312060a010cb0d15be008457f483d907a21ea45ed39b117a381457648bd862a0c245f048a7914e23145e682eb061a229a43dc293109f3b8c0ed9094907b0a4c418c1e903ba399a0dac1b51fde09f47d28fcb03c63fca40bcea7076644923fbc2fb06891d960ee8e1c8d3709ec7a940b5816a34621a2c345154a1d9c5ec46659bc62db2330c42708662712306cc45084e30ca2dec4bb095e28321a2c767068a2a922d3cbf10866064c8c7459f8bc61fda2ccc4330229160654e91d686d70dac0ca40c1818221ea2a3cb6315a60c245e744d986062b1226ac933230e309a21cd15f221a0eb476441f5a07e10e46ce41d38db620f207acbf3061e2b82075c6db0b0d01c636c8d8a8053082c0148671078a13540388239045e0b9c172949b0492074492984d90b7a0d4c9398873061626dc2198bde80e3083c01484d50a8e1724338856d041603ac6ef80f50492494c03840f58ce20d2c07a866f000e0a6c14f8645112a1dfc0e9834b05c6464c6ef81f50fb613620fac1f5096a29420fac88b1591074e1278fc30d3503ae01484d50ce2082c075824924a60f148a240eb8b02083c01484d50a8e172433886690cde15b4003829b053e191444a804b04de52bc1e280070416083c0e980eb11b651849f18eb083a709bca5780070416083c12781f507e6074c2cc91f111991606107802909aa151c2e48671078a082c2c0824924a645122c0c671078a19a4337856d000e09bc14f8645112a16042cf884f1fb5167e4458fda8b030f14003824f0b0221cc46d859f119a49cc263837f28b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20da0e9c2f916ee23fa0dac1d1183249247b5415f840e3a840418be881ff2dfc27e8b86816b08a45c1407990d201a408d406780f202d403385d500520fac2ed85c90bb2082c003867101fe0b9c14d88950482234c1e185850fb62faa07fc20f016a019c2ea802907ea082c2ed85d907d601e407f8007126a0924a4d9253124e057c193822f0666205c66c8a85141e13fc36e415f8416322a07fc29f023101e603380b50baa172401083350bb2001c68080b500ce1754014802105ce0fd41078333064e046417285db066a08bc1f5820b071a0ee427180ff1f063e7c3168f610d820a547a88f4f1e8a01e47a340ff8dca33d461e8cd8816b019c05a80ff0476057c19382e721222b141e1415f80ce03fc11d80290ade0cd405a8007203a03fc11d8067066a02d433a835504160b9c014856f21fa17740e9815f0dae4f3c8e987af1f06004c00b83c3297614445ee93590cf903fe07f80b500ce06d411985d30b8a0f0c66d860f000e093444a8c97116e0d4a126c66f05d209243108516836b19a433780070482308419691eb126503fe03380210b9e02d42e280070c22340205ac0670ce2019c05a823b005215bc3d7801700260ee419a822f064e082c173866b05ca1bac0e785dd24e629ec5ee9067036902d60338671016a019c01085d30466173c17180ff0f5e004c0e781978a2239b466c40ff816a019c171866b0042174c253820b01fe065c1278df6832f019c0108233077e336c2e9820b032e35943134197959e1bb207fc067004208cc2e985cf0596141c27783bf000e065c34a837501fe04f20cbc5cd0012064c5d440b580ce008430785c50ba608cc2e78611094e082c174832b0cb612f405a91d307723c4205ac0070c1e1844174865b06560b2c1df8cdb016a2164221855506ea2e040cb8acf2221065e277894503ea03fe0c98f14816b06d45c0406781fe09341ac83eb07ea17242ea85db016a15b4033820f0416001c32288951096234c0cb822f0e1204dc908817b058e0a8422884e70b420e4402689eb0a06116a163c007053a487c270867e832f1754107820b000e09040cb82a1058e06c47ec832d0446072c655917104d9065e120832d0362045c0cb82231fb10936126822f0b4d19fe0e78fd8849b3f641058067016a03fc2ea85c9000e2254120824d05420b1c49e424d853a0934323c93d1fb10e4654280be849b072444740ff816a15b43198067041e16bc003864b01fe184411985c50476183c9378ae9094e169c1dc91d307220fcc33f85111bce39b4323845b15f103fe05a856d00ce03fc126864b279e10744f085a19ff2167476281e71c8516760f581e520510936150864b28ea16742b690fd04820c9c2d087f5002e1ebc2cc40ff80ce02d432592b501fe0c9c11787f50b3103fe03380b50c964ad4120832d0fea0f1205ac06701fe270405a40bf9b0e3ca476e81e71c9102d6003820b00ce0a8c07f85d5055203c405a8241058e19e425e845110c2275c107824d127a3b5c1168187017e1df2163c5d90b920b1c12c8cce849b175412085db041e082c1f7841d146608b40c380bf09da355a07fc00719c203fc308883e81ff082c03382a3055203c405a824110c2275c8e9861f0a2203fc12a9369030e487c91340ff85460aa407880b50cf212f4228833b159102d643089d727ae1c243fe89012421019e5ed80070eee17242ec8709023248440be817b109608bc19385d50bb6083c105838d15120924a67949b0c4a019c28e8da501fe3064688824d06b202d2126c1190b5e344c932824d230a42d483589069a2737d497e86e520e934461f78cd3990e142a5edc20b17b61ddc2ed8c8b8492494c1a24bdb8cf212f43bb85d5041e2f6c08c82890dca089c22d87de97b71ddc2ea824107de0fd45198fd88eef1ddc669856d000e49bc84885c71096520a3bbc77719a6082c003866d0cce2f6c193921104761fd4375817d0d5e006c321854507e6210415689e1011246125edcc210ba6183c124862517b614723bbccd3000e19b43bb8bdd2122322c2e386af00360fcc37290808eef174c30782490eee147267fc2330b4d308600390910482171c3578c2099ef0dd47e64cd399a6171400385cf0c222a22679c5c720bd334e0038cd319c3171c2eb905c99a7144408c828917ba1b941134bd580d2050256ccad906122f5264fc869096e2b22614c25f18511fd6a3a866d0cce1baa236c46d0fe932660249354844f3b0c113902699171aec28846b98b8e1ae482f4acd8e1e2b325edcd131a2d2e4607781169117129c4454b5585c64132484c6fb121103160629344962701545ed402b8bea00aa585c5ab1e091bc61938dd880231bc400845538df6154a57ec6931d652b3632d8cd28c3b09e430e41098e020422271c5af207e49cc372824d1b6e073c60c8ce316b61b8402a84e2950b2c2c6b9489786ee2d52423cc0b112e3052331c7c121710b1e12c8663058e17cc423437786ee2dea4e0c35926a926fe4b5843315990d2657e843306922bf24bcd0d509fe13c44bc44699de23cfc2348f328d83393c82086c11e0d2666708893f83d23cc222dc45b1b0d23365428f2e8dcf02a402544e19b320b1219dc6e709c20cec49f413d99c20efa09dc13b027a389a3c4cf43089a114c6ad822308150226134826701f2497a042c089010a521232fc5430cbe) (ReplayFast.packedGroup 6 0x118423d8f549233109c5d5460d8c1a019c11c820b041e34b492f81528f27353c65f88288c1b1e4c48c85d70b8e4174306864b01e9183611d823913a216bc61384d50c1a2b8427f8c228c1b1bec0d58f410fd620249ce822f165917ee2cd85fa8847108c3064d5b85be2fd2211c423085a31c26abc5b5005134ee03394468e670364399860a9a6338bc1d28e24994b00d401f8e2691af0b9c12045f592aa10cc53543b183c63d121d7c5f508320ebc1bf88d30b0a236c1a943af8bea10641bf88d3074634c469d83b1075e392c71788d70b6a385c53983f51dba05942de48d7807e17d420c83b1075e3aec1bf88d3074614dc2038ee10aca0ebc1d88ca51c2e235c76e81670b7932962ca8ca5282e46ac21891da9a7717d420c858524e534de73883b5215534c62fa84190b0a0d4a68cc1ab25f65422679c7090481338667090290aba401a670c55f0ad6442a65ec11b085e229a602c14b17c1300e26083d295574eb48e18aaa97df38cc65e8fc697cb01449f893b6874338441d08f30891717b424543fb86fe32821c2c3fb28790e0e6a08ed7070a0e0a5f1c2ed03ed2f3e994923707a12e66a398344899300f42644b57801a1142126c24d2985105620a83ba96a747b403b93c095eb3a5c1408e7690f7001c655826b088605649864443888621ea563c27925f92aae01d940090ab4c6c70f47fba55a3ffa370c48508a11b668758f1f21da3e1467790e2857f08f48664259a06211747ac424784b2197a0c0c6e10db20fcc15f415382a6091c1828180848f091c524460780ce292a123caab0596054c30382470246060418286ff1b062f8a3c9c5d301c5181e55582e304a112ae03392e8851b05f40c6809f01c105b6325870119e6292a0a9c28d1a322fbc38082510c96054c4b88a07047a2b4c25b871b0bae1fec16582e300524a643d78193002e13bc5cc415384a234645f7816d15a6054c16f8a0682a72b4c5f28ac704a234645f780cb02a6163c57080670e35054e21988551b9a2bbc380864b0f3620243ce87930956181c54d85af083a4fa443383c709de054c57a4aab9a322fbc1288a4b0ff734645f782510c96001c670471b8c96151e3808b5284a3151c1288ac706062aaa128c305061e2d5a0c0cad3179e0c245b18d1917de001c325825113ee49fc82c85d70b8e212c3258fb9004200a4827934d0301094668c8bef0d1a301445c871b0ff6300c56981a11a322fbc3808bcf06122d8c325828d16a609442e992328ff734645f7868d11721c6c5f98ad303421a243808bcf06122d8c3258007051a2d4c25a85d325d21fec5f2923300524a946998d050fd22954123873f0f7d1c6e68c8bef0d1a30143708ad3179e0c245b1800710a20a348f58cbf1806129c38d82469a574d5c6824d199a3237e45694d19862651e268bceaf03ca437a68ac5711259344e7f090a303d239ba688d0d31fca3fd2680c65b1f7133ee171947c99bf175401443a78ac60e9c1a84cd799ae3b8c75383a91db5335e66b83ab075a45ca66bd125076a44721a7c563074a180c1a74ccfa5962152656c0d71f710cb62e385d7000e1c0482e86af065a090264bce271c223b246778ec681af1b6406b4c8b885e277a51ec7030c25237e1af83610a6e237a51dca3d030521ee43d8a3a8dbf14ec29b86de849b322c239824c9917402422e8f4c98db180c1d2835098d347e49c993608c6f0d0c31b455189761542454c14f251d05de0e18009037641fa09ac6f7115231b40ba817102ee04d2610c2df0661307625e8bea8b8719dc30986550cae170a5f5c2e528fd2fa60c98bfa97cf3b346114bdb847a2a4416f8dd0887f20a421f8d4e912b001c44a4bb785ba4de2042c419083e06340424ba98ba600a25ccd1af054d2e0e695826c857f0afc0e84b818c3218e25adc1e31afd0e7e1cf83b522512c3e93494730a1902ee05d883a95ff1c0477292b313dd2be62168af687f30fe41fb86c495d314dc29d8cde95cf2df4113489991324062480c9011e612b3e2b78028958b392c09c8f5a920340a4480915c95132b9c5ad43a187423caa540c1a7035a28b2534c2b7147528f624b8c68824f2edc53481271479171677285c494f719e4a418650922b3a3c93484d88d8322c466c44d9922a1b0418784d89467001c2b98ef8938313f42138afe928b146c1134933a186439c13890a88feb096c79247e38cda199c37587e30fea17d435785448d73079c0f28ea285ef1aec35c41898d1e27ba043c087031216a417b40f581ea2dc2483c07707a52406487913c91ff20ac07044679eda42142339076911f52248ec48599d8e40ac0f4915c907f15c4a2c421b800e086a41bcc0b084e305240bc2eb19751df658791ba8eef089465646dd8a2a12922b3c5670dba44942b091228dbb15642ad91268d83380c568425da37a097235fcfa504f20a4c741427f9d92390c1408e7c84eb09fc13a469b9f2652ca1c1cd41045a3b5c1c1461d8b2e187212ec25d0aa919fe00382fd295a2e6233eca810d363fb2335c4ed21b24372330cbe7231917de37b85268b9b33ec60e45c58d7e49d477c400d96060032271c6610866335a270c1a50352256a1f0c3e109cd116e37590fe8723064c4cb43778322271a1aac013003e0dda196c01b109617da193c3b908350b1e0118263040d093622c8f5481d71b640754229839a)) (q (ReplayFast.packedGroup 6 0x12bc54142f7847a2ca411e82df05a6290a038c2f70c9601c4440407f80fe1132159c6e3295646e2122c0670bb6038a0a4c96d191a265a09aca21026a052409a8a21048a41ac16b8b15197e2c6a122c1351686288454f906b05ae2c5458d8685061a2c820a4c2df164d04d6237898d026a10bc597806717c104d6237898d14420524597806b09763b040a4846f165e2634510806b026a2d0c3cd8b270976133ca028b410ebe1b2c0d18c8509ea2c6c0918c650e7a1d043c1872f0566480c59c85ed0a262c84a048245162913d61728e8a899f01ac0d187e90fd61cfc397814702ea37320a4c79b164e11bc4c68a210346052425384bd167a133c29087e90e7e01a497344cf953e13bc28084f5099e2cca0a4ca9f166617443cd8b2708de263451081a3167e14943f4873f1ab20b9c1728b15163604140a44d5994421e6c593870921ca12c409b8b3c967f2a7c599879b164e13bc28084f5099f2d0c2678b3e8ba3053437d86f716822d0c2e88d589abf17b43564be188de263421984291682511c59c479b8f362f8458a479b9abe2d0437e91ff0f3620243ce87ed08de263451081a3086623e49218b2f09de019c9f48b43060e4e2c3558b21167e2ccca0d92d31671357e510846f131a1bfc47c8b2f00ce511c59c80b3085220e26acc3dd1b5d15466ef83c088df08c42a88b1508de2f861878a9e8aa308c4237855116860c4c54f4551846211bc11e8a2105be2d046ac879d0fda1544597814d0c9637bc59e84b1032613bc30686c492430c145f6446f847208c459344578e263f6212cc25908ae11bc7aa4587a652161c490414b97c2052c7da8bee994b492c5f78d5f1c592f860a58be117de11847d9400980123292490c009124124e6004893890f7002443d464180121902245c009091535b60048d6c90ab002442a4bcf80122f3a417c009105d0216004808495ff002457f44438012110a5c1c009170535160048d448fc700243f1477780121dda22dc00908b537fe0048e18836b00240da415f8012057a2c4c0090b110dae004836a9bf300248294df7801248aa6fac00921f137c600491fc87cb00241f24cab801232aa6f7c00923313796004906e9bc7002481045a38012168a6bdc009211533e6004908e99c700246bd438780120e1a657c009195d2fe60048bf8974f00245d34c5d8012338a02cc00900b124de00489368eff00243bf454580121512379c0090de51bbe00486ee8dd700243754629801218a2227c009089d185600486148a3b002428e440b8012102a1e8c00907a106560048194830700240c14a3b876a33e21ccc39918b927960048a3a9237378c4f2891a9bc710bc48d4ddf878624b263dc3b907f92a1654284f509fe140463d4da7a4c615d60048da70ae9376690886710d8937360d193088113022493c4dcb99b64c44a2d413b82763772114c5830451369613d827d17dd34c666d92728b9f08f403385cf0baa0d7a5c2c06914a9036e06d8b848bbb019c9dc802885171cdc2ee427585164f1413a4c33986629c48838a30986704140838b7e9763002485b4b5187aa108258cd0ef186511c6238847317dd1e2e148803f0f15070613c81c0858f001c2aa82070d260b1a3b3cd3100cd18161428271050e3d220b3cb4905be2d240b3832f096e3baa0b3cb49034a08f46e5921d0f3620243ca92190f321cfc1188b190bc61bf45a8823f028e059c0f98605042d059e5a4823d1b962d4411f87671aca064c0b38de48c0b078c302828f03252d463b3823d1b962d240d28231163248743ca92190bc605d410c81f31aca11b40c94b4994720c4c4fe4ac195822ec45a4831316a12ec618a830f17612b0655c8aa306222b0269cc571234e3e74201459f864a167a65cc007041202a40e944d387d2134a646c30913690026646800903b6078c69c4c8d801232e40ee8c8c9b37039c0874d998c4649aa6c5c6b10d6e0fca32fc1bb102a17bc32f8e50927315b449c88150a89361e25e83c29b031c1c9754b5f9846298c25b8b5e8183030420d4d7f8c4a529a6bcc9fd00d2259a6b9d42700da01bc4ab4c058ac6067a474cee5147900ce23a8139006623a204dc59500ee48ec993809a8ef71dec296414b980a052c23d846322c913260b184c89acf50bc4b74d31847a00a25a3c21303a12a7654e9055153a0ecc698473b8d4e15842cb873b0ffe1de63b18779168d358e176819e968f18645a34d3f87d2407a652c2bd19c505c60b887e70e8a4732639cca51ea600cc7214bbf97721a145ef4acf85c60ab2490c5550fc21bac36143cd856e0f32269c4d30f5e005400b8bbe8c3b159430e4005800a4752474c0e70c323d72129c29501ce186412948a981d20a548ca8c728c5f03f415b862f20090f6e01283da8f43069461044f989f222a20ccc4fd033118362ed860c82df01540b7478982aa3ae205ac05501691cde2e78ace802315f400845538356154a195c32b11d11c8619587888a3f06ec28f41f584de07d21a8c56306a10ca6194892087b700741ed46f9865e39fa2f8c88b1f2113ce0c385f089971a0427984ca8cc3198439b4199834e12dc0cc439b8bda08f403386f886f71e841bd87211a7d0dee1bd901487330e6486f839b1d250e661cc83b31d0d11a62348d6317de118c79b4d6388c211ec7774d5f88c238a25d5d38517563d7c23190369757) (q (ReplayFast.packedGroup 6 0x45b423d8fb681f7046411b8cdd01fe01fc02393cd0a7600bc07d8253175632941598bab006a337436293cd0a7248242ab88b123aa1d543ab870d23c20b1420691412266063c8ba440d8d4e2e1a162d1792286316c8bb425381f61b1412982891f063bac1048333066a0b1411e81d726f90b1670980ab00f621ea129caad172a0c4c5b382390476250a07dd03f15122dfa03fd3cd0a7601fc22984971a3e03ec49b423781fe14220fac26f108a0a220adc2a9054e32ac15c826c82af431c8568faf22c2094c89f40ff81fe473c29f91d1269a011c8d081571c2602ac268815b00f607d44f2823683eb144477280d70de206c20abc04701fe03bc8e7853f0a7214dc8e8934d234200bc11e80dd01be055c0c284f3081a135c26e815d046208e433581d11b9e4d046f88ba7058a035c1a2415781fe011c8d091cf0a6e03bc0ab80df0a7e07d402c882a83eb03fc8e88937008e03bc10491cf0a7e468406f80dd013e08e46b287dd0c8207d20abc0df01ba007c2058157195623f411c81d503eb0a9c1748fd881ff011c07f80ef822e03b407789371a3d03fe10782091aca03fc06e80df0472011c9e691a10a761b143af834481ff08246b28007041e011c01784d126a6384c055815b1b42310403d92c30c564fac8d089e50362278419981f526aa03fc113438999b2331405f435fa292409c8ad861710650c7666d8cd885670a441498bee805f0ee4974831d056600bc8b58ed103d240d2017c3b9005d0c761dc849511bd0ace1dc835f0a6e0d840098389092a00bc4e89477229a0ee44e8802f27da0d7c29b836100260e2424a8fa728ee0ee44e892ff005e4fb41af853706c2004c1c48495204645fc8f487590f1a1a9c1498cd1002e005429d8557115616bc796809b02c644dc3c5831d1b76104c175832f0dda45241598ba70db20aa44b846ed8b5e13bc23d86c50dd920ce41988210eba48fc41a8e2c940f00fc1488c8893a30ee4a3b92ff06be0d8401793ed22fe14dc0098389092a281c54d8f011c8a40cc0688603184e08f44e84a0787720d84009835f0a6e0e2424a93ed25fe45fc0179477140e2a6e54d81e90c06077471482911cba514c1258e7295373cd47db8ecf22da034414b81db009e421403a94532161281e72283b3206525c613585d089374bd424d91fa927341b47fe81db1d2121365ce8451054d03269b980c88e6706ac399420184020902413d35123cd1f267118f8903d23d2a3d0c6b5032918d631a8bee8e8709bc94e46d3885a34ca15ac1c5104e1b4c15a42838c320a0c92c42778e860a1413b47439c762abc70d46958d2a1f2450246b79a020b3a2e0c0071f72170406b4653824a352a2f3c6b10d6e06522e5c4fd14e114ce95b8a6e847f48a450385330b96179c16587a115a606447df8af723e62b840c9865312e208fc57993af0d5a0ba43a18e6c847f172c2f382cb0f422b4c0c88fbf0ca625c457b823f15e114ce32989710bce0b2c2e58af70f422b4c8f98ae1032214cc7df47a1967a194e2f382cb0b962bdc37d84330e8e2aec56945e78bce172c57b865308662cf2329ca07034e48a42f385cb15ee1bec6998239045e25c49878a9a8bcf48a45038ad30bce374c5698a070b962bdc7df843315f22b844b88533897a2bc4579823f824a1bec3d082df0f32064c11f85331cda194c1b4874328b5179e9148d208b9708ec2e58ae116862b4c11e897104662a6c03685e68b972d0459f8aee8b8321342e085cb0a8624e482e4b4396822bbc11e8b431a762b825a1c4bb140d2d0611e8971016610a456986ff1072281a59fc23d1a752cf611c897095770b2c1728a07157601a46a34b3980ce0d7a517c70919351f26083810d145d116622c926d1d3a11cc7654695820e042c55444599c4a38ac22c8e2889d3019c10844c39b16526a08fc4e9023e526c34a444580922242002c2930ad2185c35484c3103220843e4875d000a1112599c01d24691dee1e085710aa116de353877b0b6d2cbe0e38b54965319dc4eb865b1b6d20ee2cb8be28e2f0a9c62f82e88c4f133c29043b5876a0eac1d48ee0876b448c1da8ea48be73d5c23e903c88b71d642988716870f00d492742bb88c2118c5f741bf808a47ba07cc6490c8617cc658400d84720032025d1e31ee90036006823d053600a417482b9009606fc07c8937042106fe14d804b001a08f40148701208e1a3c3618211014e36a2025c29b0c4a192417482b704620464380800d037e3794104855500960424823868f10761dfc6ed41098046097c103400d85361c0433882e902120adc15c82bb053615c431281bf234e004c00b90470d1e06542638387001a2d5c1a9823d113649ca084c2b7053615c4312810902f6061c6f8844305e2359422d9237239e084222dc6bb0bb6189a084c2b705720aec14d85710c4a06fc49b8b29032a04242ed845b28990426108909702112ca62b88625037e1b8c358868d0d1e1abc3f0858704d60dd400b802307ce100c8d043f387e64852593c00710292c868d0801719390536109814d0be504266f281089637322c6114b1593ae33e254fd03b1b1e30ea541c20f252924e6357893894433a7c76a84791c55263615b8db6908b110c7c1479b852235da3afc2a705520b8c32046cb9a5a02322e8d47d059d062e0c588b68a27196c42244f580ea01dc689444d8976) (ReplayFast.packedGroup 6 0x153627c86cf0ca50f86358850a86b7498c2288f2485630ee41ab8ca30aa9006605391ad078a0d5c00c82e30cb60b2415890db001a3af2158c0a7235a1dcc1e283590e02006432d82e3059208e4696835707860d14624934b07c20df42aa428d9f360a3488c4019878a0f0ca2882b11b7e006404f851280330064023835b235a4462158c23128fe0f0c1e285410a7215242a682b10d7a004c023838b241616aca4042b18a820ac235ec3c328a2144a34bc9250f991a5603d83be8aaf21842ab426d84da0a9a2adc33f0ab6200a335c27d0e75198e0038707041e4a42069c2df01a5006e0de801a846f0fdc11b4653895a194a2e5c4332a1500260c280088b8b195c33d43b38a6e0eca1edc01507b5162634b85888b47004c599438780860e1a2aec837108d14ce00385c48a330cfc5f244e58aba31b221fc1e916b50f860038c2881a7069406943a7806e0e9a12ec00704b9074e00381d28767150c67b43ab87aa23221d2c4e515090d5645d890308620452183c7fb200107be0f7823d047e48bc27f90a483df2c6c27f823e83171c0c2e986bc82e313fc6d981710a4104aea1a943a823f1bdc67e407180e2047c1aa8a5481f702f4967812b025e03ea08fc23900e229e408f895714ee08bc50e937114e101c60f780711a9e062c1838396831707bc0388d4f03160e5e11f81190d29062e038811f14ee062c531858f072e19c4a36823f023230cc7ca8fbd075638ba1cbc1ef00e228c452a89ef0d1e0c0c524407180e227dc34781ef02a501c64368071060f12ac5d441ef823e29dc0f7858f0316298a0f7c3070596047c53b818b05ca08e46b98a3f12ae08bc50e80b103dd0c1e11f811f14ee29c49d3839712ad062e11f83a5060e192c518823903150e96183823f12ae047c53b864b146229c41878a55072f08bc9b78a1c860f10342a3418b861e295208fc23b072e0b2c08f823d12ae29540d48a7103160e9453c8d4d0fca0c1c90c8a49046610fc50e8b3f038614ca1d2c793072f047c52a86ff047a255c8ff879d0fda0e946d58a6f0bda0e5c0338a3c872f29541d2839703250e962538a5523fe1e743f688b7023e295437f823d12ae06a443683a5072e14942148d5f14dd0e9632c94450e0e21441ee8649102a06521cbc5cb14f1047e08f823d12ae298c52a80e105963b344794355847e0c4c53c411f8466298c11e87ef074635cc66d8fd90e0e19c421c811f0c26489494089dd1d7e3a6c2328a70823f49cc531823d023e35cc2558a1d0fde336c7318fd9038a28fc17282e314aa28c42e98396823f298c1d283b30956298c3f78cdb1cae077471e40ff809235b2070c5a106c2047c25580e10cf24c6c8aa9493289a4684223801906aa08e4a2885111cda03fc414893886ab4c6c4f08d210d5a22da070c361097a00bc03d85a1023e12ac7ec800701c215c48d086450cda2c8400980150a960d548d68d2d214214642a282310c96073c90a85e5249214441f04519829a4c421aac9e1098e4dcc20f824102df05fc90840e186c200bc0038fd90b4212ac43089d7088e03844f0835526e633cc67c40e190c200bc7ec807b0b42516c2d1853702de03840d7823f17b614622d1c4ab10c2111c2d08361023e00bca2d937d13ae3f6425e87af2532004c1528cf908a21c043848bdb0a2239b462843e58a82168c643411f86c21684335807b005e12f43318d2d02321b64a2d8dc90dd21b6c430857123422c8400a801907ca2104288811e8db308f45be8a9126fa042c365c2dd0f91198e2d086d917ba1b2c02492b50cc51b2e2d086d91ff641945ee810b0d961f2236cc3610cd612f42558d030e0e111c9f58e99191e46845908511002a371427288b1017d1b2e2d0906505ba2f72335c6790cd634847ec849d116d1a5661987c88cd724d472a8b208c8307a47d64361a8da4fb41b080130c821c04384828905524402315c62b01b519064308b151fb118aea2d84d4895718ac11e84aa8c5715bc59c820f041608e4974856f071a1834696861f0436054a012c0250046005405c86ca8c2f059c5b64413a3ba104a2fdc42d1361170e1ab83ba8b13081417d40c1800e03022bac0071f99155e38385c28a7f15c43128b268a63010c1254519847a129c9be82391aba3742284c57508a5102e6b4840a8037379400d44f38a8614ec90a8d0885171bac14544d799b6306420f44c585120aa41c043d78692041c83c424587ae47c209dcddd027648c20ddcfd9047208bc0dd87050bae171c12281d10bf61f8466a42458afe160c25782451f7112be35787a0892f4a1411f4495972614644cf844b1699104e033841319be001c11e848908260d641188119243e2e746d08a8505c6073c66c4413847a2dd2206c38d0c190b1615682ce857704643e4869521ad094e08c85930f91075e08c87c882b7154ca02412d8a6218e207fcacf025a131407dc82b2359037e57a8e3a8157010c4db4041808200fc65b407f895e2a3203ec0f105321a1a03dc07b008e468407d407b80fe011c10484d10156083c03d92ff279a4684193853b01fe08dc362807d1162089c4f0823b036101f668f84530d8a02ac03d807d0b1235b40ad82ff27d6278445880dda2b22a241af407f846e03fc4a280ff005e075c06f80dd047a011c11b8fbf1522468403f851b1a8a4df45d58ca5020e07a47e0418f8576)))) (q (q (ReplayFast.packedGroup 6 0x93c63c86ff068e2c1438887f10f3e30821a3cc15068e31f412780a7094e2ebc8d694611a5a3d0c582926912410d1e34e94c6849f531c1278b930a0a2282127cb05061e30520d9ca8713e201a416f81a9065e06cc8ff879d0e6206e412792bf05be27c40d981a900d247fc3ce873103720cbc0928c75280e0902127c241280e2eba0dcc9f118ce013490141b391f230e203fc8c1115a01fa071caad09e22ac2042c1b303723fb2014c2b70c5900862068425049e021407182cb1aae00a410584d70482008410993b9107e2334639834725d216bc1f5887111920e7c5758ad115c6379c437439f87420e7c9ee87230ec6204c69b439f873e3ad21a3c085068e0e6a26bc34701c6109412780291aae021419a8333045e002466d81810946135c9dc883f119a16f47608de91acd135e0c08674868f038c12780291aae1cdc04284a728b217744668671004240fc11782e715522a54559834712cd1096042927287eb406c0f4913c87374a9c8a84355866606c2127c5d50ba60214288820b0baa174c1278d651162089a127c23b02a502162068084822b12fc1a94085810a038c66f85db0baa16d41f583f513a610744648115063a21240b48a9f17fa13f4217897c822b274c464935306aa3362042c0e309aa174c1cd823b0466082c06d81b1022a015492d82b7010a339465e411582a6359426b40e38b5e08f410580250472038c6ab80290e6e0fac1fa85db1a5a08c4127883f084a001c6968239047a0454273862324160232212c8cd24e6232427582f90536365a127c0e3004a08f401483f51aae176c2e483eb0e6e082c2d78425049e5164466424f847208c4696927319b623248d6823d09d60bfc12786d689d7379c4538bf110d212ec2c04425804a038c11e802907ea355c2ed83eb041608e41188d2d047a045427586e3012a023208ac23d01961a545078903022a163c03784251d76385c7258aab1ce91a5611e831d1b920232071c025047a038a2ebd2430fd61cbc0d586c103d60db22e3ca3705ae2d3a196c8a500ce32b20ddc007065a176c2e385d720ba21543f181ba8cab046449887c888631a541e140fb81f610c4600807105be2f9c0c881ef032510c611c89df045e04d405880fb184608ec62984310b1e01b42f1873281f701c407d906b034e195435a89df00d208ec1178c531ff604d437d949712462eec60e8c4e8d6b08e432ac0fb18020c3c11f40fb80e22dfc07d8239047608bc4ef8c530d6a04d405880691cda044207dcb7f01f619542778e6d081a4fa232ac0711802069416f91ff0f3a1cc44ef80690caa1fb437f8525167e3fea07dc07118020b7c2068b7f0e36300407d8e6d128103ee11e892b26fa39b40c984a701f622da360c42b24051ad635a889d13bd1ad606584f50e3519564ef8c471e16480a250c4a100de01b44ad40838106022c21044d78a1a1b0202ac1cf00aa135a323c40d0142100a284c7090a11187e282823e8727187c1c98e808c3f0e541d690be8abb0ccc221451387da106227ac2e70c96019c5179494896b195431844238bc21bec63544138a920984103440d804a019a1ffc42f085a25821f9c70921310a2e2b2932c82770094974820f051608c411c813b07d63724107828b07ea46b42ed85c90ade009410585af046208e4a2c88cd049f129c003823d1bce12fc36e824f0b022fc209dc3f51bce0fac6e4856f004a16bc11e9459027623345088a05141612d42c0428b804a4ba411c80250bb60fac6e48143847a023669e8bf50626108a012c0251fb2050c0538d2d046208e42ed8025041651441df83f507d602340e7921f05160be41508344851734b447884e7150a02fa046c14328a20efc1ac83eb014e34b48d680070bb21724012820b058247bc1458f0f04ae215c05c808d04510a2e0a1945105160e2e2ed823906890a2e0a183bf06b200942ec80a7235a172416091ef1a5a176c105890d04c20bfc12489d6828712ac0128143047a103430f83bf05160fcc1c592770026007428943f3877e5144682428b804a191a0a5d1931fb1050e20680251fb208f4464848907fd00963b384ab047a1d9c01283c3094e0fcc2448dc908260a2c165820b019616bc053823907ea45fc6f3814b1aca093c542814309ea025c393875b0d6a064c2ae46b5994a2eac0f4944922ed052e11e8767004a0f0c14583f3082608e439b8489014e0fd40a584bd0ce608c469683590d660ba40da884d09cd1ace1718344829734b46e4820b047a052c17f8fc90435052e5648bf124e6299c4e08cd8804b1d9c11e83f308261224003828b0e6e082c1dc86b30b92029c11c83f506b234b401294510032212c36b871705fe23c40a58ac88d6712ac3b343f38ece001c14587370b8e0fcc1dc905087e708f43b3820b05163374696925f0462171c11c85db000e1cdc8e987af00261c0442586b507e6073c6e586b30d1a32fc15b851b1f062b9a35ac0071bc60942145c28b06fb19c41e1428b85161d9c00386af0d6a0ee43bf905685171bb411e87670536001c10586690ce2338c33782e705160f0c1be858506b2074c381cc9f06a51bb611e80290ce224d424482390cd219bc145921700320ba20f2ce0903ce079470b468781e21a1a36ccb191f991b3e4278fdc8a13212c33d440b8816142235ecb090269194e21981d902ea04422d5c17503b1) (ReplayFast.packedGroup 6 0x1d544cc8763102645f41fa4187a5b645720acc8350eae47842cb923a82ab0aac15b87351fd9037685581e91ce102d632780dd24e60d942d0945306fa16840c0945306ca008481f815506660cd41478009054e20bc10483c30476061c02c8dff030637dc11c93110a8202d48c8868f0d32056420c4187854e40fc0c38d2d010e08ac64a8ee528e60c9c0acc7cd07d223345428d791d8505562d0945306ca001c1e18155056e1eec0e88c19003e150c5c14155a8a60f0c2538209207e008416582a7097a055400e808b0406485429b85430a962a0412086a3019615e45eb890103221804516859311650556a2983c3030200840ac824127d605543398db682b30a9c1e18209207e34b433981591bc24c640ca4159a8e649a4236850b044d0556a2983c3054e12f40c0802127d623a40ac815506b243d20acc0211bc2111a0aac2a70b1251cc17e817b030e05640aa81cd074215542278630874314ec1ab84550a1e2a2477543658b420084003927328a60d9429b85390a7615c490a81d1041240fc9a08013003a007c15b82e5040e0e8412093eb05fa00840958d070af50e860658d2d10b2245417e926906f60e843718167121e2dec3e243658b4249cca29802106ca08248d38013242a4c443dd81cf0a8219f41038413054e0b9422382410196516c6969017122a49a4480858f0c2d104e00981cf0f76008426182e50825130e00981cf242a0084a36840305c6130a209c0132622405c6e58447048109ae209923d04d5037606e85a086c741a472d928c86bf3d4c2b08c7320462fdc454853519de0d7c81282371dfd037606e864e82af165c32a40339ea600cc7f640dd804249cc66d8157056e1eec0e8801f0a6e150c1e6888d04220c8c1fb83f911e22a1406e4323886246fa147c2b706660cd43164157a4e600841918363042208dc03d80a707da0904199833505ce0b9433e8c730042244c338822702ae0a3c3558f5327ca3e821b1c32300424fac17d823d004208ec108823700f630dc1f680791d6a3b1c7138e43140e3b0a191d27319b60f0c19180210422011c9858d0e864749cc66d83c3073619f40108323048208440538363272e4d0436b89ef0fed0c8e66d83c3030208e4199800909460b9c1728b9702560c8c2954695888e14fc68746558c3220443bc93148c9f3a6c88581e9200d18d62388f4d08ea404a313c56f081a51620f2c1e51df5187608586348c0f07f467245dd9b4a344414a8f788b5f0e1c8ea45818b022fbc1498e1a8b030a4414a8e4e8af7325c75f44f5845e0ccc37742d185a22a9c4fe82d515450b461688a03059a27fa168c2db05a22ae2275d04b0d2d139e0ff88e287a321041e84495a4ce38b2248c8e702a504a60be818d025223fa225d0c1214e451c8a9861d204910fe67a8349062a27aa020c0411e990cb605984291a3106e640b8e7682db08247344105a3ea475204ec09d05ce06e41978a590e12053c082816d0659093ea0e88ee82db19640d388d1016210cca0287eb0e5e04dc2484105813a06e41978a59034e001c0a7822f026a041421986fb1faa4a7a082c2e708661bec9878c4b280a05b463b409d83720cbc52c814f013a04145568b011faa0494a0287e90e7e06ce0348bb6820b0cbc52c81a7037202740a78119036604145c784b1280a10cc37d930f065906ce0a784330df60cbc52c81b305960b944598bc308960cb20d9c32f14b21f240d984b120d62e3a0d9c433065e2964a0287e90fd61cfc397933b02ea2f5204ec1b9065e29640d3814f013a0cb4219870903661d3c09b8ae483670b9445a8abc813b04640dc832f14b2069c0a781b3045e04d407d85db013a093c1728309016210cc034949702222e84277949e813b08bc09a81b9029e10cc37d832f14b2069c24a930f013a2faa127c32f14b2041483587c8836706e41978a59034e053c19684330df606cc9878c4a836704641978a59049e2e54034906b292e06cc3e441b9887e27cc0dc843f13e625d41978a59045e04d427389ed09623dbc3f48785061a26ec34289af05ae36b2273c14f065e296411781350e9e275438482e7026d10fe273868f087e13d44fb443f89ce1a3c1978a59034e1c240a781191262267c117813520d6178c32a802105ca27bc90089af1b6e19c40448123038a3db40f98f69042e10fc9b3877089cf0cb41978a59029e139c17386070e9e2752273c9bb12ea0c244cf449189420362191c58f1d89093e5838105172906e64ba8315133d06ce1728abd178e0c545a6414f89ce1c240a781b31726093c4f88b05033a001c543906b068e01a401082e509222f1463e886702461a345fc864f10821d0439781b8829f2c1463c814f09ce06cc5c9824f13e206745438ceb20d60d1c03482e5178a048c191874901620cb2248c1b317260c54582432d845e04d20d9c24f13e22c140ce81b3182a0b9c2488c7d0c960cb45438cbf09ea30e45e286c5085e12ec16b84ef0c4d1246543824f13e213ac2178c39009a1bdc0d98c1505ce1c24582822f242204d40be83250162483c63a8baf024a0c342488db117da51c463c44eb8366305412789f1160a067462587eb045e1cbc09a84d7150d139e0d98c1489af02c499c44918af603ec1ea8c788367093c0d94425892238c21cfd36311d5093e12780fa868f046467587c8849f08e45438c15034a)) (q (ReplayFast.packedGroup 6 0x326415443af8a8608c41d783d31a5a364c1188239004208449fd840302a50f4e2a182310a9234b46c983d30042084410393fb0a76001c5c686451b6a0a9c6c48cd287a7150c11883af848e07447ec43ad801610c406d42bf80160afc17b82d712310e86005823d084e307a1cec0510e450e6e3f781298cb6168c6ca945102520ab21c5c96f08662baa02ec62300b90cfe1a1833e8097012c4114379859e495428b428186863c8213fc3431a0507361a19224830f0d0c22341619dee113446d40dd81b600c2019c16129b100c61a18031006640a410880dd04de0a4413c8fad218a01143e040dd80660d0c018915d215640a42fe8531000100ce01890290412061a018c233006209fc0e6837900620a042fe800101ba49cc0198043071509fe000834d006209fc939437984120de21b2c3651bd10de60188187830e0002018c001073a0de47218031050217f41d6839a873b0e74000834d128d0e76721839d18e60a041048fe30b2e17f41a88000873b00cc14082091fc6165c2fe874b0c9d0a061a1902b06864b6a0c3c233069a061c93981cd04ff336c3f7829125f9061e2d0827f069a0de40c383a30ce210e20c3c56b06862f649398187141249043d6875d038243140f48e7c84ff08cc69886330686111c2f485eb069a15cc3f7839d1b124bf4140827f03d243121cec34d0c660d0c6818e990ae6111c593870727d608cc25a898d24e50e6e1a8852f1bd50e2e2cb8cdb0fde0d421bec3431b010dee1a1821086f3384449f8efe80130024043818286870de42ea834309560efa1bcc3430baa12ac3f785d30476472a1b7ccb31b860eb487d436594763aa41ce8ec486bf1ea40004343a4b60d060108fd8867f103404a85db09a90a961ff85f4849310bc2fd4095881a1224003856f00424ba4685809513a61724262862510a647c494583ae80cf019c26a40958b9e0254206802104920a9419f834d05550256206848900420924152833f0416002c482809504721b8c3fb4249881a092217cc9172505092617c80210542183c308851d0ba6092217cc02105424ba42ed89350ade0fac9dc82f9000e526c49385b5067e082c1c088cd156a2ab455884f712650be62da802104164ba469682a105f20e2a19fc0210c4e0c9e30287c9052209ec7f44323854620fc150431b8cde008400383dd029a1dec2c3821d09d10bb6334866f0ae2179c28e8ac329361552145c56905150aae1c08000841f4dcc02a41b780460054273416795a225bc5758c2b199d030e061889e82c311f42328fa682af0acc8d14099804e02640f48156813302647538e2508ea3a7a0abd04908e252d207ac43908fa2a7204cc4712269009e31a85f32015002e03a864f02c203d41d6816519c2009c06581e90b3a078c8418eff2056514492080991e7640543d1800b00ee15dc386871f06de4ed43e381251b6611ba07ac07519c2193c0b0802704723cc481490830b4251443f7881d25fa1eb4137875d05d207041554027846234c40ab80a70472083c013837b02a603d451a91ca804f029c0b08157000207a41a682310472420ca2887b5004d05860b0800082cb00842d041619c860d3411c85a124e651443f78ac725fa39f41378d9682b3193c815902d236e231a0abc075046237cc9394155885a2ef20a8c6d11cb104e67ec82e90cd20b22074c23d1b8e059a072c2b91aa9033e25b8a60816b12dc5f4409994a20262049c6db0b3630642bf8acc810b466c63b407d896e03ea013c23d00e22cb45f98c270bc6009a03ac34d0001018e9aa811880bb03cc1bc926280a316542bb833f0ab21fcc028833f23561c2c220815107a500d602e83c28003000432780338b4201f42d09273004200cc41f829f256a19c442f83c3242e514c1f6821080672f646ce8021006a390c7628ec71cfa157c01981571ce100ce5ec8e7d0c3200840198e431b3a0824708803b0c7100d65ec8d9d0042018c814915d218a00d43538b8080c72f646ce927303d234bc010902b0d4e3fb4042866b1fc60874a29837b202a01442bb855b0b2a082480d93fb1a7e405c1759027080e2d2c18d836e806737ec76340018b4202d432781591c8631cc1099273043a3f8c00080630066408c137867d24421b7c19183f707da409c909901a80c73f8c0db802120563d4c77f8c2f00ea1da4393803320460d0c074871900c2058c049403384de235433e4001a4e608747f181b72052390c010902b1ea631cc10980331dfe30bc03a87690e72033c000902301ca018c073862f1fd9018e393873900c61c62072d2731c860cfc1a090152036239491084d307363fb448581391b35018e77f806300c2043c673890b09a6406a000c7391c860d0c074871900c60144000901508ba00bc1cd40cf9dfe30bc3b187ff0ed21c9c03a81b70ab2349c8f38097277e162c0678061019a05840b2890b07d2406c1a08f8b0ea61c6434180e501d2471426640339fc6008481590290ab200cc1fb83ed2036204c3b187ff123a4702019c047205249cc03d839b2342390c7a98139004240ac2ac8c73205a0d7c0aa86a711e200ca0accc73016a193c0ac81cc85570adc8624159a4e608741098158839b1904713415981ba00840c385970aca49cc0ac81cd1d920a448ea87550ec607dc17682eb1cfa0adc65441cd8042061c0f4915f052215c42b291d52472) (q (ReplayFast.packedGroup 6 0x1a2c084821082ab009411c801d05d2196c0948231235a0084164945102761b1477289ef28b613bc36b84a702323e0c01282cb001608f4406413b804a19c444983c3010a05846f441299a5a0094010813a822b1fbc1df808481d308f40748664810b021469681150251050e1e384ca8253009411c80211d1e245409484d8827749a4094c00d0311045600e8085804a08e4165800b014e0602031c04500c5009601294511fb10096042823907320092042c0850276029c11891ad047200941c68143055a04a408a886123ca4c2a08ac00b047a0454a2d8a64810b08e401280850736050e005842d05ed021611c8085004904ee11c8025071a08f4005923300e20d841cd813b05aa055209dc239004a0e341b080859aa2002a012c025014e07ba012c02504b604ea012c2310286021409d8025047a06f40f981ef04d60afc05e8de724ae0464129834706b20d5c3e4921d0db21af43ca85490bc6486410b81c3038a0a3456042bf857e514c7ec42bf827602140a181ef04d608c48d68025225a0afc1629017080613bc005823d0232094c1938193082e424a162d1ad001608f422882531136064c2778c6915090afe8d682bf28f909ae8d682cf0ba20b1413582bf8252462c1188d2d004a114415f91a9080635fc28589d709d90afe8c593fb210e21f41f483be84d704a40de8231004a02f41d98dcb1716007c135826d86ae495a0f7c231027603842d34143828609b40f7813b057e03841e242bf894e002c11e8fbf1ba2357407d426d814e007212dc0250421050e0f780850276050c05e802504620154136825a8577001c36c425b9cda144449c41ef810a04ec0f782bb02871c3c0a1812904b50aee0f780bd004a20a4136c0a724ae0d5c00386d90c8a19e443083b928b5096e850945b0c9a21820f7c00b17b6029c8d681ef057e179412d41ef83de179437c41ef85be0b4c0f7800a84b72f44005823d084e37541d041ef94820bda0a1c231048d021609d80250286292c012823d03de12f46a780a7235a34b416781290ba20b1432d8d9508a2531435b86430c9242841088c95210e02120f7c701291e0b3a0a1cde7027608f40f7814304a60d1c90e87952432009405381190f9208f41a382310d7a178c7ec81c3045712cc10b41ef872e050e09d8025149504ee005813b014e050c0c0c1ef16bd050e005823d255248ca09dc13b003a0aea09dc01d11850456005823d28b6356a064c961020e25ea05cc67101c102d602186a508ee012a04bc04309c9024e19e876b2481023601080090421021e10e818104820ccc38482e518ba30640434009843a060412082e106660cd45898c190011022e64981ce81030d0c9f5407f868623a201ac343150623a2016c3fd01021012014c02d0052053c53584b71b7a32141a380351102311201ac029005a29ac01a834715d6053c37b8d83061a048c5df4035805a053c53584b717f63574575402d94d600b453580290e1200d462282dd16f2192c442403594d62bac1868bdf006a2de434282d7177100d616e8a6a805b0b7c5fd4029806a3114535802900420b2c0a782e70c9600b201aca6b00520b2c0a784b709fa0b9c5f4402d8d8a13bc05a402995d62de41878bfb06122f7c0108315188a331c3388b79061e2fec199822f166208e44ec8315188a1c140a7810d005a00a49bd8a6b00d238740e282e5177100b65bc830f17f60c54622802106122f7c663926910ee061408c882d14d6053c2569461187d007611883af003a00b403f803528a2008400390a1077e084411e8c9528a208e4005862b0802239c202808d0116535a03fc01d046200b4a28802104220ebc03f82e3039e3064009801f243e469c1e1867117060a9a042c5e7080501fe016801d046200d629b87d6805b00740108211075e08c411c8d2d006a0b8c03f80850c9a00b40a98189032d00b63268539001608f4003835d06ae024c1018189011a025c779802d04b651cc052ca850a16336204bc1610229024e10380231b6a09b2042c021000e15545c6934b0b5216945d3870280ff0844696800727b615549a5849080bf20bc98c8dfd174d00d600e83af004208e48d68d2d001608f401a904310920d4c02f8153047e01c40b4816311b233646308b0f0c060a645628d0d250d017e1a98021001608f402f88d9011a02f4a3485bd11ba0c4c03f405f86a614dc01083c524fa0d6446c8085193e54141b394710a1500d62a08537004208441188239235a34b400580cb04de410c424803500be4fec1038401002a01cc6da91a7009e45fc1dc8d43012e1654a0b87291132201c637405f8a6e0084005823d000e080c33886730312024c04684bd00be0a6453e867f202e142c63d405f800e0a9c05287f505e602e4016877f00bd024e29b80bd098e4a2c20f4035804208fc0b48cd90ce219cc692401d9fb246b411880350a82024c108857f28a2516c11c800b047a03241e1813b039e004c00e921f26aa081c15082f30a8904ee25385410a6e0b0412a93fb040e00546f987af26aa191c2778d8b17e2109c5e886f90325032611c800b047a292c0464093806a08e40128fd928a215fc09d87ef0c1a516c0a1800a806b3f641d78231047246b4005823d000e51440e892150bca007404982110456032498c89f70026023401a854526a9024e005823d004a215c049862a87a7) (ReplayFast.packedGroup 6 0x51d416183ef11910b0e2b680211d7a046419386e5017d029e21b80a682cb05941a1840d080d0b060e9834484370d0c1204185870603ae01080eb0ada019c2e4850881d703ac2ed844a81d70d0c120834304160084075840d0a2903ae22580eb004247642b6840d0b920b0c1608d41030a063429d840d0686008410d931b083e101c1b291448a7715b407580210b921434161421b8a76150c10d45878bb6019a075c0eb0b0e37b41c1421b8416086a2c3c40d0682007c07581cf04ca0d0c01081fd0a2b133c2d040eb881a03aa286c343039211f2075c0eb0707008433c40eb80ce0d0c01086250416495498d8517292211f40e48d0501d60e0c12041c983920902267cb89080d119e21989112809019e1a1802100ce1682225c343081a1354010931b0a1a1444736902721ce079c8ab420fa326083a1bbcde7085a47cc3698377099e2962209c14d04810f361ac86e684cf364c9a5835a84cb09943d98266870f17a4262431b94da01a41464177844a090207cc03504820084994923708260f34325859b0ce205dc2c2831b01f109a6170822f039d032691b858681571ddc657404181560e1c02040078c96001c06484130c4a09a41048d65263a19c48e440c98d1e082417d4007806a0324003824081f313541d1867d16e1001e38280c90826411c2cd8455006a008410483330cb219c44498913013a10f407c800709a2330c1d1867d0a29112622c824d03d2076c23340f98c9200846bd8bf90bce00ac7be84d11116112a064c449082604c433894611efa03e200ccd29125d003601f800c800f001c00c400b80160322046c00b0119021e00580868013002c004438b80160e2a02ec00700b914f6005853c867f002c19f41678016059a18dc00b0635019e0058066854b002c15242ab80160aaa17cc00b05f10256005809487af002c1eb42ed800e0bb227ac00b09e90f4600383d08b3b002c4bc443f801610fa02bc00b00ad04ae005812a8a13001c284409d801602721aac00b06a90dde00583768377002c0dd440b8016102a158c00705610f9600383e48493002c1244245800e0912279c00709e5080600582008b37002c92340f9800e03e2274c00b09d1052600581488b0f001c2c345898016277a250c00b094115ee005891a8aef002c6bc45738016359a1c2c00b070915be00588d68ad7001c5e74569800e317a270c00b09c10e46005839080f3002c03c455f801626fa271c00b09c5156e00586a08aab001c44b42c3800e0b0a2a5c0071b4104ce00581328a83002c3ef438180160e0226ac00b09a914de0058c348a6b002c5ee4531801641e2295c00b21351456005852a8a1f001c28a450d800e37e227bc00b1add13b60058d728237002c08d432b800e0caa273c00b13d5134600589e0899b002c67a434980160d22026c00b0099132e0038eb0898f001c6dc44c5800e332a261c007124d12ce00589308957002c6c8449180164bb2244c0070a9511f6003885688e3002c268446f800e2142236c007109511a6003884088cb001c9e544558016384a227c0071af9113600384c68883002c31e4419801621d2209c00b1a3d101e00589d287ff001c3f04241801609021fec00b108506c600581b087eb002c4ad43eb801625821f3c00b13050f76005899e8767002c4ca43af8016269a1d6c00b132d0e8600589a08737002c4a64399801626f21cbc00b13510d8600589b486bb002c4a8435b800e15521a3c00b12c90cf60058980863b002c4bf42fd8016264a17bc00b13110bce005898485ab002c4dc42d38016262a167c00b13d10b260058958858b002c4e242bf8016258a146c00b13b509b6005895484d7002c4d6425f8016261a12dc00b12e9094600589c6847b002c4fa42398016273211ac00b133908c600589a483df002c4c741bd8016252a0d7c00b1335063e00589668313002c4ae41818016253a0aac00b136504ee00589aa8273002c4b64129801625ea08ec00b12d5045600589488213002c4b44105801625ba074c00b1361032e00589f8817b002c4c840bb8016254a053c00b1391028e0058976813f002c4b940858016270a039c00b139d013e00589a2804b002c4af401d8016272a006c1051ee9002e012800d0016029c010871b001600741048231014e08e40a9823f1aca22bc286831c801b002c0538239004a0084128800d031243d2006c02504720ba4005809f0146001c3ee8231003a336c053800d032d007600580a7075a0454218945b00f64e5c1de401990823b92005c025009e0064084801d0ce215c48d68073001602141e194511d7a04e2039c01d004a15c411e81af046a0cd49168bb0809f006403986710049006600e81091a5a009400c80bb0016021417482b7235a0d14a28947305fa462c371869302320d6c7c1945b0a16013a05dc025035e08d41728c5c803302f408482390016021401282e9235a196c1648231004208f41a2825f21ea006408c8eeb0ce612f46d3811d07720d6405d8210817b08e401282e9235a196c1648007017a042411c800b010a0ecc696802500420d149a58c490aaa09b487a400b801610b40744073878a0e8c042400d8cb6009400688bf0275013e0128021001608f40658b7d2126100c5d58ca508d20f9c0f48073031e013c8ba41098e0204a411c8231004a008400e82e902aa003477289ef0c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x18cc04480a302720d2416d831e8147069c085830f0472138c0a482f3058a1bec2908cb5016e1fa43f2813b08221f443e183690902103c21a83c725ea2e9404fc0a7003902260ad8121000e190c3248195164e053422685df0352028c16782d3013e1bec184928905aa1f94044921903e60b7410c81751b05028e0ad81a7024206a408580070c9604643218649032a2c9c0a6844d0bbe13bc0cd811d06420c241a48129068e06bc29080b70df60bbc3f8841119021d341b480a302120b94898411d823a0e6437d8427196a0e5c17286ca8337056c0d381210352042c003864b0232190c3248195164e053422684ef011207cc0d7819d03361344101850505ba29d43e486711f4506be0d38349084a0d1a0cec649032a190c2d28465164e056c0d381210352042c003864b02320534277819b08120b747cc86710f91066e0f9819b084a02f20cdc5df05ba1bec7038c830412066a044c6430c96022492f82e502f60ce20adc121000e190c3248195164e053422685df09de06a432586330d3a056c2598115037a0b241f58309016e14c40d085210df6475c3f2949924321f0c7188c05081d056e00386430c920654593814d089a13bc298815b142227ec0d585210df64c3a0adc0070c8619240ca8b27029a11340ce8a1f02b629fa0cec19d02420c240d4810d0c8619240ca8b27089a14c4003864b023205342ef86bb09de18cc34e80b3035e289429087e90fca1fac3e892190f861cbc2418e31256e103c06c8c0503c63f120d7c0b3033a04840d4810d061e190c3248195164e113429880070c9604640a685df09de09c437d892926d63704047819b83c607ac3e4867105ca306478941218c8619240ca8b27029a06a432582870c8619240ca8b27029a192c0908ab3152a192c0c784ef06050486003864b0c8619240ca8b27029a11342ef86e909de06a4319810703360b441188235063a0c9405b84cd0a421bec3f487e508221f543e887d906d2120421a81af0a0a013c6d8854d024212941d042d18336001c3218649032a2c9c0a6844d09de192c26682d1162e148405887eb0e5e4ce2168c1a909de0b360348652800f06a425b80070c92190c0ca864b164e05340d4828793fa0e6c51b936f142909c605d8a1902bf1bec9914007800e190c3248195164e104a003c6430c9206545938007089a129c0a6864b0dd229ec380833302be187c205415f8c8619240ca814d0c96129c59394911832001c0d4825323ee11341a48119223609ec085845d161227fc0e29060803716940af4007894e192c08c82710c96190c0d4810d032a19240a686e914f62c9c226870106660a1c00d82cd000e02a405085050816132a166c6bb04210a1e32194910c9205343748c19164e11342be8d490a0a13440008d870f522ecc7b24271835204340ca84a72922190c324814d0c96306408c8b27175e14ac88d41fb895212dc52641958d6206a43258701032a2fe42a28659023207ec6de87c9082e0434129c4a9096e28320fdc64b04a6046438086b1032a196432b85450a2e190c32482cd050e09c40fd822f03a23c8a166c64b023208ec27781a9045e074420b82cd09662c24a6482d1060715dc44342d189662c249b794c8859b3ef40f08f6884a7192435887010c96081412986b10e02065432c854517f206a4325857909520de46de425b8c960462129c6490d621c040ca86590a8a2fe428b81a90c96094c181830f040a2b2c55b82cd1b7a12b423e42538d621c040ca86590cae15145fc85170352190c324864b040a07ec56c811904a6164c13882d11efe0c242568a468353192432587010932128c18281a904b60814467425b840a12220d4c6490c8611340b284a30e0213cc3218649164e053c0a68135089a1264194825b15ae2bec0d486fd08564c8a194c4990c8619240a68b27029e04d42268305061e0944605842b0a110c1625184990c8619243258701155a2d9c1828b59040a11340b286c309de1432102c517032a0ca4102846c8a1b0f74226814d164e133409a814f0a13154c44144f389de1b0a25ac6430c922c9c3e544a38932192c347876d0d1e1264325848a893308ec04e448b919e1226181881a88fb0c0c1878a0088c327f41828a2a82e312dc0b843d18c920f4222dc3430911112e0108ccc888f00c4120421b8a72086a21cc40d088d0fbe033924487cb0d0c309438380ce495a1b2c6af264905c60d08170868b1c046ec427584de09d2163c023058d09ce2a484f281bf09cc06f400588c200121a0cb8501090b0e59f848a848b14e41f2421b8a9209120c2c5652542116c96c412f99e23454362409588720a5454e4067881a161c1a18067069a025400040678b0e04bc54f834100ce0d0c01080bf0b420fbc4648406825f06141a0812f0436019c01087ef093216148c98d8508f904be206821b068a04c4097818d068600841a081d50b0a15fc20f82c2868b103410d8067068a50cc251865d08f90d160108679043619640c280210c8a19ec384834100ce427c286820e8587101c2d0418580ce176c0c2421b8042103425f820b82c234820c2c40d058600844eb806702ca17242ec846d0cee1c24105821b26e6161423e81850a9e12d410782610689086e161802100ce17242ec846d0cee1c2410d420b868609041058ed6858700847ec818502ca0d0c33686670dd6) (ReplayFast.packedGroup 6 0xd34041834d007902161a6803d1c763a143e480831d2211e4148852881073a1404280831d15021674284ab0f9238ec1488d5325f9020e7498e3b0412399404b403d9fb200f474986031d1500f67068e851c76020c734803d0ac6514c04285b90a5e3a4c6b88dea810b3a1440287ab1ae2310a041c03d0ac6209c660824b04de04340eb407f9cda144405f407d83d241da035c72d0e561e1490c82b4806701ac1a08071010a06ac019807f17fe480c39787eb00fa021401981ab1a6617dc2908c07181213bc25a818b0d1a22e203fc08500e22cfc6038033068206ac03f8d3308ce1fa43f58175015e02b439f872f0282035401c8085006623dc47d80fb02060764392407f80fa01c2035c34100e202140d58bf3085e12ec00a8c090dee047c49487eb17fe1cbc06c80b1164a00c45f9824f180d00ce6488b3f026500b65b38a2d075a00b45b68033085602cc37d86c90fd61cbc99d4033805a2db41d6843316ca111c2ad8033005a2db42fc8a2d16c61ab496a937316d22dac1b48125096234cc3f487d5091e10dc5b3403396c200b45b6858f075a2d84516802d16da00545b786f500661ee4404939516220eb4035937306d22d9c25c83b680670eb45b0802d16da00545b786f50fd633f2016c02d16c200c41d6842908662d9459f8b6c805b13dc0184023827210bc214843315a22b5459f8adc802f001c3808cec802b001c00a80170b8206ec5254017802a001c01080d7004647ac2538701002e28cc36284ef1dca0b8c17382cb0f960efc1ba813d0057064c27140238042001c4f786d7000e008477287cb002a001c0108023097e1c0400b8a3306aa27bc3448a350ade00b4015840724e500b64708223015235b43af40238042005451a82e702a5005e00a800707a60054003802113de1b1451a86890d161b5c010823706aa08448c880ff0ebd005600a8007081a035c1e480230d8a08dc1dc89ef13ae005c3fe83330e02151c1ab853311c2244a011c007002a10344f7846f18aa005c11d809d004604649824023802e08ec00a809d000e10344f7846f18aa046479381e92345005e00a8007081a27bc0408241000e005420689ef13ae035c1e482e90d12151c00b83b906ae0caa00bc007002a10344f789d706aa0904344868f1dca1c0400b8443041a031c0534017802a103400380d70a8e27bc4eb811904820ba47728017036e0f342b44017802a001c20689ef13ae035c1e483bf0a8e04642378c550596129c36284ef0d1e0e3434e94531e320fc400b8c4d07224c1403484611459005e2b3847f0bba008c01e94b90f5a1ca400b93050915008e2ee8c63194e36941a78f1c802f0344259940117de09f47b94015800e161c4f786d7002a001c2c380170ffa2bfc011834d0e860aaa011c0070b0e005c3fe8aff002a046404e8743070204ac3278e7d1c4e3b2407a8282802f00541208701000e161c43389ef0d121b144eb835505d21c841658119094e13bc345868f1dca005c1a6812f055608448c881f4802f136400b80950701005e327801700661df200bc7ef012a2f5c18f836911de28b200ac07f000f001c00a8023005a005c00a80070c96008c075949f29224f1412d84b50352192438086c3011211bc041882d04a60c240fd4083882e0d4c38980871bbe13a200bc015000e005c34683ee802f00540118007002e00b692a83ee802f190c016930b002e114c324892d000e008c12d81a90c96020c0958495250a038a041c0150cd2001c325802301d6527ca4893c504b612d405183d1105a0fec0b0402d802a001c325802301d6527ca4893c504b612d432186490e0200b433486c30ad6020c41681611a920dfc051c4070cf9020e345801500465244003825b096a06a4324864b070204ac510845902c23df407b851f24e500b60118e550415008e00a80070c86192433380a3095e35ec1a2817f00464a2c2ba40238046028c2a2868b002a199c37884af000e02dc1ef8083005902de12d864b035212d433880a30cce001c25780c90a8a008c25e8c550d3a02da064c4cd0a620f5c36540b798e6089c5e984630f923ebc7a98fa1050a4f92041d08708e213a2011c0a30a8a1a2c3388015000e199c257949f0de2096c25a86490c96101ca6a886304ea008c016892d1a71008ea36851b184a2dc200ac023002a019c25a80070c92192c38086c30d1a495404180a711c21c4c6ef802d01f1029e0539272810712d412040238ce2019c00386490e021b0c22b800700ce1c04361868d0d1e19242b592370c9612d400a867104b606a432180c903921bcc19384cd044e13fc071401580ce001c32186490e0211a400a86670a8a0f44347802325160324041821d2631008e00a84690a8a12d432186490482031c76b87130ae9005603380070e021b0c2348067000e190c32487010d1e1a3405b8015004624b41b28649125a0d3403384b5000e06a447080010b3a3362011c3ff0d1e0dd4064877b11c20d9200ac015004646842aa930a816f495432483ff0d1a096c25a81a90c961c040d8824105d21e940e48448814f0d24266830f09c5028e00386490c8611340b292368113001c0d4838d08de3154445824d0be220b47e892fd221d001e090815b000e192c08c80890352042c16e80690f9219c4715408982b6048400386430c920654593814d089a177c27781a90c96)) (q (ReplayFast.packedGroup 6 0x84c04e4241863629b4014828d086606ac4398d3308ce1fa40ba873f028230ec0838aec847710bc11d41a5834a0cc43cc873f10f24e3a11ec19d0a0606da11dc42d019508e696a809c82ef392c3018e4c8007000c0bb402b800600aa11bc003099d08d6001838a811b000c046400980060022014c0030051002e001800a82cf000c0b3423380060a92118c00307ad08b6001859c844f000c21f420d8006171a0a7c003029d082e00182488403000c100420380062ec20fdc0030add07d6001855e83bb000c2714133800604ca0ecc0030a81075e0018380839b000c26a41c9800614d20e0c0030a6106ee001836a8373000c5ae41b78006139a0d7c00309a106a600184cc833f000c6e3419d80060d22026c0030099066e0018300832f000c5d7419580062fc20c5c0031791061e0018406830b000c1f5416d80062aca0b2c003169d056e0018398829b000c527414980062c5a09ec003144904a60018c0c8243000c5e0411f800629fa08ec003059d043e001823c821b000c1184109800604a2081c00315b903fe0018a3681f7000c54540f98006290a07bc003142103d60018c1a81d3000c07440cb8006032a05ec003017903ce0018bbc81d7000c5d140e380062c8a070c0031735037e0018aa081bb000c55f40db80062a3a06bc003163903560018a5e81a3000c58640c980062cd2063c0031525030e0018c1e816f000c63f40af800631c2055c0031795029e0018b44813b000c12040978182086c9b988d3058d017e17593d0802302240088352806b0adc132403187fe16b41ad401b80062fc4219811a800700540014011813a3d9a001c23b00060d0c01a8031003610142008b3f0872142c0d884db00220efa00dc0310006025c28583e904fe06c40538557288a0e3c018843906fa00d4274947100be006c15c82e31731029e00180310872025c1ab845b0a16191429f8b98812f000c0188b3f006a0d0c20180a7087214fc04b40a7800600d4018834308060d5c2ab845b014e312443540a7800600c401a834308062cfc04b409d894e030c0ee919e812b02548214097806a0d0c1199017042100c611d803081031afc33885908063061c04084c70bd617a400a86e30bde027444a80970686410c01882f9012b1a9c044cfdd10621b3a040c0150129000e38381cd01ba022400182e305ce1c1c05384a701020f0c1f2877f070d022611d837d015e02ac0018707014e129c1748089016e2c0c7cb849b0bda037205bc0c7015f02bc00182e90cb61c1c05583cf014e129c86d8007011224d497a80070a0e526c4588389016d031e53980a6816f15c41ad86250f5e004c13940af814e129c1e240ab80061c1c05384a705d2436c0038660814f08ec01980030596005473681928007000c0708cfe8007000c0184089812e0222051c06f0175000e11d84ed006601c416f8002811300d42df837a810f02bc06c4057815608b201ac08900ae0f1476c81870bd617a444a823b006a025202bc057010e10c404080310586036a043d25b00ae00d40cb405780ae021c0408089006a08ec119925b077e025404ec70705c636da04ac5370061015e0438089006a025459f823b0412015c13786710872112c6618b2723be2bf403c858080af025404483bf0f2e08cc043834320862cfc1c680890bfa02841aa8057013a3514020409d8b2e0d4412592e2812b025c018803505f2021c1a19505047615ec25382cb09de064a044c23b012a021c01a86b3012a022411d8209010209fc0188087006a0d0c57e82fb056e09543838695079e0ac429b40978bda061a04ac04701120fdc2388087006a08ec17481870bd608ec2f484c5112a020411987071b6e073401880950686541417c4095897a21341d28cd8811301ec21e8ed8810f0a04383837d0102198c10480871fb2169c66d8db7097e44c46b2888e810f1c1c1f288610a7e15c432f8fd8810b28e403483ae81070a7467d404b82c61ce439388cb021d00f6287844e800b1a9414b80048073000c745400588f60612001c0831d2e00f4742833f1d2a012c744859500723a443558e3b140e0a4c91d87c9000a4f943ff8e8d000646ac42f8c0322f5020e01e8e85067e3a540258e8900723a4404187c9140e38ea041c03d1d0a0cfc01c804b01063a5474985591d123a4435582091cd2358c0dc819e8107100c95a8496809700e4748803d1d0a0cfc74a804b0f92012404183ed1c1a3a4c2ac86030b76201c3ae80851d2e224473b81c11c75021601e8e85067e3a5401c8e910c0616ec403875d289238ea041c03d01c23a12025ce9300723a4401e8e85067e3a5430180e107da38342dd88070eba1e6c71d4039807a3a1419f8e9500964f647068e930ab2180c04287c90072058c5a98082810b00f4742804b0ae201241b38e89088a39dc9ec8e0d067e3a5471d82791a45012e01e8e8500960fdc070404b809600f47428049010a09bc3e080de810b38ec706803d1d0a0cfc74a8d2301073a241f480e080971f2474b803d1d0a0cfc74a804b1c1a020c74484d319de3a32041ce0d007a3a1419f809b1d29012e3e4803d1d0a0cfc74a8e970ac208247348e3b04ee1a9c006403d807a019c74a403d869a00f40418e911c7649c43558085009605b2042c0851c7601140418e91069a11dc235845f1d2e36f47468d9901e635c48da92fc8107) (q (ReplayFast.packedGroup 6 0xcc00e801500c2008c21981ab00e6305c9c587e50fb21f0c253919d086a027c6088ca101220da41b9848d2275027e019801d002a01840118433035601cc60b938b0fca1f6496f83c7233a1f0c243848d01fe302a039c033003a0054030802309e2490c3f287d90f8612dc21984a702f229840488a03025e467489d8435091a0da46504061803a008c00a801d00e600cc04f87eb0e5e00740308090813f10cc9218c4b09fa2b5a048ceab2561018600e8179006610cc097913b0166178499d8a5909fa53bc01981ab086600540cd85250fca1f0c030801d02f212141c6812f22761a4499b836d091a241c2c591b306e101ce0678c168067007412884b70049008e0a784b701a9007600a801d0046066c6f380330b9a148c3f5872f01222b7c60b807314c10246019819b1bce173429187eb0e5e008c00e809115b6304c0398a5c81230074011819b1bce00cc2e685230fd6202439787e50fb21f0c04881031112028c1e3809f15aa4cdc494941b06da12341e580650199028e340938d02e64cec501409f9bce148c081930f083a2a62048c19b1bce00cc2e68523003a008c3f5872f0fd21cfc048814f14b201a499d86d502ea058c0a040918336379c01985cd0a461f943ec92df078e467400e80230fd61cbc3e18c59087601cc06a8865261e024452d8a5714321b1c1b4837314a6028c3db4091a66e24a41b6848d0796024428c407380d216ac99c401d8336379c01985cd0a461f943ec8073003a04e48ce8251062a027c00b8025023635840a482d70275008e0cd8de70066173429187e50fb2077401180c3086601cc060801c81870774011819b1bce00cc2e685230fca1f6406180c101e903fe20e8446819b0e749ee403381fe04e404e803300d203340cd832d02c903fe01980ff00e601a453040ff813a0334099936d01fe057a066c09d01fe379c01984c10336077429387e50f8604a403480cd1406298406a8a5725ca140449d848d078e241c1b6830d0f7a291c3d8860725ea1b849db4129825204e20b2c0ff14ad00ce0198165013a066c49480ff15a9059609c8033806604ce04e812980e60c344f38360806700cc0ee8239026500ce0cd89290342149c3f580330e5e03640588129181e4b545954129888e066c094803282bf279c5e8412992524b5409485011816194c52b40a380da028a060d2df078e0302097c373025d052612881391b4604ea08ac8e10139043619a855c81ff4b5401940e1876a3322062c2a32172005a05dc33f00e9024e14d8a68810b0a84193801680a7464c1df8236809f163c725402d85120aa400b402580a6013c01283f5002a0afc08a933d062a062400b822f030a06f42f1802d022a1c240fd813704da163c24f402d809e009408a84fb0059013e08a8015057e013c18a8016809f019c0278015057e04540e0823300e20f5406288d3061a0d740ae8d6510fe51cc97a82671fae0d5ca374053802a021415f404f830a005415f86f500a606f42f1811518961f943f5921910120214186835d02ba1a6417f81f30126483410b818103c607840274093830a06f42f181c5042d0216042811480a7014c0164085862602ea029c115062608bc05d402d802a0afa00bc02d013a005c24c404f85ca00e2016c22f005a00540298017802e03840278085005a06b47a087f10f3e005438e8b48810b024c042822f1529005e27884fd010a019c55a8ab1047e1a3400b4093810a024c27784f1049203fc1f7868d156103fe4f18093810a063c07086fb009e06ac9914085802a13fc04280e10bc606840278f410fd620243f387450fd21f443f686fb01fe0ff41d7839b0966182c30484b70e9e16342c585b10d3e1a9c2cf84812932186c0498171239a07ac47640ff89fe021407081a1009e057a043c1a102c648ec5e64085810e0054117802d01c213fc07f83131692021432940ff805a0c4c1d74087863a021c0348a14810f038427f831d0ca62852030c061010d03860a481d702da00b40dc80ff021a01a400a80e1035605940b78123029e07260cc84b7260106e600a88a305ca1ff40dc8261045e06a6a5385a682db0054070831302d905260d4802d021a0724058822f0291072600a80e10dee03fc08681ab26721cbc3f586c9029d01ae091806a835303fc0d2c14f096e374a0a1c4ff029d02b637e806901a6069441c8ccf08e602b4264404f88660f740278015075d013e0a1804f03ae07240d483d503b20636907818d25a107660e48143009e06a41ea820d061a0762106d4710765050e0d4868103ae092c0cc87e50fb2050c1d084f903b1050e25e920f28c60dcc0c684350286106a095c12b062a15ca072c18d01c905be16e820c825f4dcc223407b869a01ec00040c1883a027203dc0c100f60fb41fb8cdd030e04bc4648cd92a0a08ec54f412f99ba04ba060c07b02de030412d819d04c609c40db4263845e0c540fd81a884b7337403d83f707da0ee42899353119248dc5428cd881833374023807b07ee0fb41ab816f0772098c28988d301821b8c91b825a84c701ec0ee826304e319c41fc4263833a0c4c0db416f80f60ee40b7801504c609960ce81b706260772131c35707da011c28988d301821b8c12dc263003505be03d83b907da0fdc00a82530a26106c36d816e84a702fc11ec23d0099093e118804c84970e6c21980fe8493) (ReplayFast.packedGroup 6 0x43c00a8051024a032c6de82e7014e005a035c09d007a00dc0768069002a014401c82e705ca005c0c5806b032e06cc39e873f24321e0c3f482b5015603cc03b927a80a31c2416585c5292207440cb93d2807b021c01e8051034a008a028c051007a021c01b80ed002a2fac03780af05ce005c05e806b89ae1cbc3f5806b0156312c06e406f8e121964165867a80a300f4043803701da129c25e814f005201bc6e98023002a014406182d701d202ac05886f724c1030e00a803700720b9c33880170232187406580ab00d6135a028c0ed010e00f425e802900a201bc00a82e50196341401c8cdb05ba0424186888f002e21fc0ad4051894e00dc26b80b11ba6498439580230d9a48641728d2a807b021c01e84bd029e07340c38029085e027400a80cb03321fa439f87bf01d204c417282ad19b6014201ec087006e00f40c3802900de12ec04e8beb0416083c0e28e5e807b00f4a0781ae807b00f405782cb010e02740fd801517d6005c05ec0cb017a03a2057c659018619ea01ec03d010e01a421480af007251fc16b8120815f10a4043803d059602740fd801517d6005c0578121017b048c053cd9f029d021e0438233038200f40384087888e029c0148087023e12f401b801517d6031c07c8d6b0eea1fb462580f6814f00dc01280b101da01b406c872f0fd602741978015018e3aac2fb40878cb212f4907837328c605f404e80150e12484433a82e7126a0f0203bc4ef00ee050c0ce80dd05c2005c00a92d301a20c2c0fa4077845a053a032c4b70931018e117803680ab041c3e482d701ea0c342818397059a03aa028c3ab111d00de04e801500a202f405384330df6289c07f805500720b9458f80371a8d015600a8051144e0b2c16b82dd163e018c00b4051813a033409e80c9002a1c2405e832f026a13f492187e50f86037c0368a1b00a2129c25480d71446287c32c8137091a19d417383691452080a028c0cd01be01b405e8065027a04d427e92430fd61cbc3f287d90f8601542d985b10dea21740718a1f266e108c1b6848d00ee014439187a30ffe4f7440e808681c7033406f806d143604f405e809d026a13f492187e90faa10cc064803d0002288c1a683bf06d2336c249836305ca285a06fc0cd027a02f404e813509fa490c3f5872f01da1bd402a80c9002a0cbc36a86c1011e287c06b89fb0d4e058c5e6834d0705035e09a84a91d56288c01e8a1a819b02f404e8069019a00e41738017026a042c37b84fd2229033605e806905960b5c16e801700c6035c0668a9680c70274384921102fe05f406487fd2922091c45182ad0c9a129c12b8cdb01c64c0c229809f089a2d4202ac09d00ce02f402a806900c60b9431d803880c702f402a80690dee018c06b80df05ae4cac09a4063817a01540d18069013a019c384832f0866018c2808c4b061a194c0a886d502221fa431981750e7e0c543c78017027e07ec59481de80c72a5c09182d700c501564fd80bd027a027421980ed0a02054495d86330bc21ff450f8315002e01540fd8362817b005417e80bd0a020d1a05ec02501da040c06480bd0df604ec216813304be00dc29187e90e7e00f40f7814925cd00f625e818d07b200f209dc02501da040c05e813b1c02163c12f8037017a027437d814103de248c0a4c2cb01c5050605e86fb0e1212f409b94910596351c19e413b820604ec05e85ff1d8904ee0338ec682730b9c00b410380da097c0128135096e040a099c42708660b4a01ec3730776086c2e183590079040e04e810305ce038e6908103013a019c0648fd901c600b4062801d037e084420193fb0d0a2eb2071cfd9013a040c0648709002a12f433386450c9a48440bd817f057604bc277801d0a160214228824503761a64099813901c610cc2d04139868e0c341f3413381fe2cec05382fd0bae00e2097c2530b41022e0e7808b243e0212081c103025e046400b83270c4a00540d4412f823200b2081c09d020604641478017105a04a63388f828207019c82186bd0232040c08ecf5b1eda076c7174103823a040c3b28e1a823b180c88d4103817a01a409e40ff85fa01a451340ed8356069c01240c981920bdc0388069047e005459b80cd8a02194c09a4063839204d201bc4b7026900ae11b809c803b033403d801d09560e141048045071a13bc08c826f1b1a2e4490f80ed00c60a7c01b82cb094e03fc27a802a81ff10740fd4063819a3634076807b003a0efc08c80630106052a07ac0ab178e05549b78b1e819b0334274801c819b033400a850a819b0334059809d1fb2046407a868502ba1a646db833718b903d60668fd9016636d490f8801040d038e06f830d01c5035610a8e31042e02c42f1811c819b0464173921f06aa0464010801d013a084410f8221002a12f41718ba70a16137431440378c9e4bf4721803702b1007606a809d003a005406685110a164b540c3835f213e0d8a06ac119002a033406a84be803b033408c801d097e005406ac3f3053a144428591d9019f027c7ec83d51879007604e80cd00ce13bc25384bf003a34148ec821d037e084200ec01d1016064a066c4ef0232129c16582e703260072061c7090139030692481d4816708747ec40a385663dc204fc1870b4101b6036806f0049024635c8ff680e707f40ca4061804a12c4087403380ce1012011c07315ae)))) (q (q (ReplayFast.packedGroup 6 0xae037802b078a0092015c017004a00141ab8211002a003433786510c421474110809d114604646db807c804b00140128209014202a40158085018a20fc032826f01223f6497e8015007e027447a88a30e12033c0da403f84de1e9c3aa8763000a084c597919307262dcc41d87ce805700940548209007e09bc00a82e303f60b9c015806925fa090401182cb011e01dc18980030446464c2b9841f02cd01a617182e7005601b41d1826f000a19c4153801d173a0cec2948e791d4a39ac31f8ea680570d340158000807f00941048017007e005403588bd123e0062012c005004a01d413780c504220c8c5cf901123aa1d643c680b301223f6404e8cdb25fa0d2c32288a300d101d6012806480a7079c0f48038804b08440128053002a07ec17381fd114d00960298015048201d41088025045e07f46184019800a3e4c0f48018807f00fc00281e91f2620fc0064075802e00fc0028075107e07a47c94075801a005a029c21100a60024025407380e6046c0698868809709bc424904300764a843ad875723c201c414f867100ea0d4c08984b9009501c68218089012a04b491d405380a60e8c037c017000a19c494e406b800a01b413c80811d020ea473c4053802e01b401fc0050d7e20fc00c4031808a03ba00cc005052209e4710400d800a3fba003c28f0446024a002c00d0c4a0014003400d800a006434380050566005a003c019000e529a002c019000a01ec018800d053615c41178fd919b6377a006c019006200fc14c800519ba0a2c1378209045e0a3c03a9043012a00343cb403f80a60012018c03105360a640028209013a084c011801900f63374137803f056e4884104807b069a00041e1802a807f022403a904306a61e5c23a803f106a165c3aa875b0ec61ce461681f7001e1c52018c019000a014c2b88625013a3f64112820900f63374238806b006216146ef406b800a00640298571053a3f6403d802300a224348c98dde80a7006402391ef0059014603c806e800b09bc002832f00ce014414c829b011a45fc14591d500ea0254424875902c63c22028c00500ce08441178051003215c431286331fb2336c0f98037002a1c2403f8499242205fc030805324aa52446db4061a7f62c2c3428db680a7014c226842080a7129c7ec81c3069a035420187710b4213bc3e8823109050146002822f1fb200463848b28800b014414c917f04de0a6c010828b23aa1d643fc809d042207fc0fe8221022a022403a9043012a212467780050136336400c829b01120a6413782e30a5a4f440088d75174e0fa4a554051813a00647ec80bb11c10066028806b003208bc00b802100320ba415b8291107a01d4078807080a3021c028806b05320a6c04c8019045e008c010901104de16bc3ac87f90596090c045814f09c248743cc878500a64cd403b81c3244212741e08127055e2ed2029ccd700c214b2028c06b0532021c2538019045e008c14d805101161e04029408b81fa382c4f393d080a709bc165933500ee0644004805280a30a6414d82cb00da129c04580510fdd022e1bb814e810f0b8c035c06b00cb04640324071997607f48c1821080d709bc038809102d6464c3d4806a80e30064048826f25fa0954117802300da0054037c6f90071018666b86a701c10066037811900c201bc0388019002e01f6148807480ef05140ed807c80eb04740f4876480e3126404e4019802e235415b8ae900e2055c07887c100260062038c0151d7901be0fd806080d74bf4048405980b234d2030c061023201ac030816b039e004c8f7406b80c20a743fe809c80c301840324069813a0cbc137809102d6464c60c81d10116160c1758319062e19b424c854525fa47ec28183e106dd019600b828505221f22030c16b19b602441378067202216bc3ad87ab0fde310a028c8c5260900ce0038934804b002c033806100d2070c01286032085009604e80ed006e002c01984ef00a201a417380250e9e01840e2806b00ce1004032833300de00741e2406fa7f6005c34d80a301ca0bc40038183044e19c420a406b85ca09aa034c065006613bc07680370016178c37d81f3042e1dd43f68523094e03b401b800b006613bc02883c508310196033821080c303b401b800b006613bc012809d0bc6019c7a08e010fd21f9439f921904560b2c01b806703c608440f9821902ea01940a340518df610cc991403d90b6135a012c00b004a10cc01b803d0eea1cc42e58071011e01d40058025086600dc07686fb261e490c2778032807b002c01280370162315c04e800b004a10cc01b80ed0df64c3c00a82e5148a312c4ff400b813a014401e803700160b2c00a82e70ce20b9400b811900d6062c0a7861d0fa602dc1cf80aa801700f400a870900de00e40a7921102fa0184034810f01960424005850326fd01be028803d097e1c24908817f02fa05ec0288015094e00f401b80ed029e018416e801700fe3f640e18b290c8a193433382bb025e13bc00e850b079a0214228824506b606ec34c808b045202841ed81f301aa1dd43f68199036e1482030c709002a00f407d80c701ee0c54186933d002e053406d85e50d323472028c03d013a014404e803d00c2005c17381971b7901860308015018e0c5407b406b802a031c07d82e501f223ac3c387ed032e03b46a6814e80c3027401e806b00c2) (ReplayFast.packedGroup 6 0xefc0078003000215c40428625000d003e001802c8003000c7ec800500c652c41df80190c66001403194b1038610341a68571001e5244253807b000202e41ac8709002a228c24c821103e6005c04b80d5049e08f43b7400f803215c41a6800500c6000c0198025168e004c00f85830f5e1554007807b0002013412781c1033a1c2400a85450052009c3e4804302d247ec1f08f2880330014001801100c5003ea5883c2800710340014005881a0054004802304923f6401b803f000a0114028803b007a045a002c40d0012092401b8023000a129c015800f00320642015c40d001200141248fd9007e01ec016802b0a8a00dc0118015010a3f64028807f036200f417a86e701420162002c40d0012008c00a8005006a0c441878a12806b1034004802d04923f6401f8023002a00bc2a89193006a0142003c26f000d005e1098061002d00461098010806f02cc01b404384260152020c083002d00fe4708036807b1e2400b403b84de2a92002c00500b500d648680168067084c60c40318c8a005a017c64d002d00ae1128036805300147734027800a386a012c213039d00760028e4a803700147214019800a00e42748fdf20020c1c03d8597074e3fda007c2d9004500260028009001e0b2c036800b0b1e07c43b0880f045e242401b400b845e002a004c015000a000c1208029001209bc09581771c85003e00a8009001e0014011806d009e067a007c0150006471c004400d834600f2003c0150ca1000e004826f000e046400186710019001e00393a30011001e001800904de0054003800d1afe0f12006c0050146160404481e3052a3d12003c0050d360f8c13d800c800700241378007001e046400d835504de000c04e82e90446087415e81c703060054339850b09ba015a007c0092746003c003800904de000c6cb8f8305da0f12003c00904de001c08c8019003704a41478223044a043200cc00904de001c08c82e9056e04a2003c007001f0b949a14007800e0824004826f013a005417482b7038e0f1402382c0800f0024137811502320b948c983c1066a0ccc137800f0066006431280068033001441682590931003e1378f830dae0ef436f82050069002600b82e7001100361d88e1a8013001400482cb0046003c0068671002a0254120806d1c96163c06388f901950036007809d0012005c470807b000a070c01182cb08820b8c00a91931a3600a490e87990ec20032007c00f013a002401184a70596005405289e7032a1d1c08d400f8012027400b88e100f60b8c49e400d800a0b2c0f6806d0ae60c6c18980228013005c004800d05ce040404e81fd002a00140118079032a05dc039400d800a005c004829f05320034821879707c619ac044400d8012005c006921f04d1003600480170422023c14f82990596027400a86d7104a001400e80228013005c1738005001e005c006820900122124821809d040207f4110801919d24b8c92087a3235600546fa8bf90982241c6a184df049a2b2200cc09d03fa0d3400a8005032a01e40bb8000801f003400b800905ce02740fe8089054e08244249043002a0b8c9e88079000a386c6778e44801b005c1738005002e003414d800f0422023c1658023013a006400a93db0036007603c811b032a05dc667401b997209740e587da803300140118017001a0a6c007901119d2010416580191c9a392c7238e391c3638dc71e80e70b2e11cc92684e5029e02b42c44019813a4f6c171829b0c9601e43ed92af09d9003e00b82e7001a0274108800f07da107400a834d04ca0002007c571279a0842006c00f000a003401383c50941003600b8211069a003400081fb07da0fe4117841d04c9003e0028017054e39347258e471c36393c71b84750d4e165c2db852d0b16206440f88210ec618dc39c87911c8a003c109809d065e0b8402f8318801f165c01b81f903ee46c4117800f0e2a008a006c00d042607ea006c037069a0b8c0008b89035d00160338019000a09bc0324005803600ac00c800d256a3f64012802f003a00c400c80bf00a63f6466d8d170036003495a80910f4e1d6c3938043000a07941088751203e4bf41ca8eba804b003400288e1043a08bc0228024805f34847ec8599240e0582015c019000a021200dc019000a031200cc0050032005c00d8671054e0074017808920863364015820900f61e5c05a80768057005c025802a805f001433882a7003a005417182e7001a045400180450a7a12445d38455173a152c5bb80c0805708440069043109200ac01d92a10eb21fe405c800d005e410c00b8005054e0254044801d00922e7466c84eb27ca1aa46ba401b8032005c006801b007e0e8c015403f85ce00541719193255e0d2c8e5402ba5fa01da00dc019002e003400282e700360824023802588aa074c0a9401b803200fc00b401984de046400c400d800a00941c6802b0152003404280c51fb2019413792fd012201ec1fb83ed06ae377c02e8dd6801b00ac1048025071a003400d826f25fa0b8c49e8076803700940158209001a01bc1e2400d802a00141a6807b07ee0fb41ab8ddf0002003417181fb05ce464c3ed801a801b005c00680332936130c6eb80a480570014015808504223f64059809d11462eb2015c02b007f07ec10888e103fa0b9c00a826f2086212401d92a10eae478403886710e05)) (q (ReplayFast.packedGroup 2 0x5fc0178031089a2d445428004800f000400a80090482008c001800700720c4c2b940078002005400382408013008c001806d00720b7c00082330035001e01182df06262812002c50b017d000e0108008800300049d180050e12000409c80632422487c0be8fd900220104012400180063f6400280632962) (q (ReplayFast.packedGroup 1 0xc003801500c63f640e1800b0bc600241208315046a04140068a04801301b42c7801c800b00040018015000e018c3848fd9013e4844a58801100fe) (ReplayFast.packedGroup 0 0x50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33664 : (runProg 6 (evenMask 217) (s33664,get4 s33664 0) p33664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h38 h48 h68 h76 h78 h82 h84 h86 h88 h94 h104 h106 h112 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3813,(R Z7236 u82 82),(R u1 Z3 1)⟩,⟨(R u86 Z1053 86),(R (R Z4909 u76 76) u78 78),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z1973 u104 104),(R (R Z5718 u38 38) u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2870,(R Z6706 u116 116),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z227 65),(R Z4136 u78 78),(R Z7379 u104 104),(R u65 Z227 65)⟩,⟨Z1297,(R Z5035 u76 76),Z1297,Z1297⟩,⟨Z2159,Z5867,Z2159,Z2159⟩,⟨(R u63 Z3127 63),(R (R Z6815 u68 68) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z459,Z4524,Z7743,Z459⟩,⟨Z1499,(R (R Z5172 u78 78) u106 106),Z1499,Z1499⟩,⟨(R u48 Z2364 48),(R Z6160 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z6911 u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4800,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1809,(R Z5553 u38 38),Z1809,Z1809⟩,⟨(R u113 Z2634 113),(R Z6438 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3561,(R Z7104 u116 116),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3849,(R Z7271 u82 82),(R u65 Z27 65)⟩,⟨(R u88 Z1159 88),(R (R Z4959 u76 76) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2029,(R Z5753 u38 38),Z2029,Z2029⟩,⟨(R u113 Z2943 113),(R Z6735 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4180 u78 78),(R Z7458 u116 116),(R u86 Z283 86)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5099 u78 78),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2238,(R Z5990 u68 68),Z2238,Z2238⟩,⟨(R u30 Z3187 30),(R Z6844 u68 68),(R u30 Z3187 30),(R u30 Z3187 30)⟩⟩,⟨⟨Z512,Z4568,Z7765,Z512⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5447 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u48 (R Z2476 u47 47) 48),(R Z6200 u82 82),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3357,(R Z6979 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4820,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1828,(R Z5591 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2733 113),Z6540,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3620,(R Z7145 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3992,(R Z7289 u82 82),(R u1 Z44 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4983 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2099,Z5778,Z2099,Z2099⟩,⟨(R Z2991 u60 60),(R (R Z6756 u68 68) u82 82),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u79 Z341 79),Z4374,(R Z7613 u104 104),(R u79 Z341 79)⟩,⟨Z1388,(R Z5126 u78 78),Z1388,Z1388⟩,⟨Z2295,(R Z6026 u68 68),Z2295,Z2295⟩,⟨(R Z3226 u94 94),(R (R Z6864 u68 68) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z587,Z4684,Z7813,Z587⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5491 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),(R Z6230 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3436,(R Z7034 u116 116),Z3436,Z3436⟩⟩,⟨⟨(R Z889 u22 22),Z4849,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5629,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨Z2781,Z6594,Z2781,Z2781⟩,⟨Z3668,(R Z7167 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4066 u76 76),Z7326,(R u20 Z147 20)⟩,⟨Z1274,(R Z5011 u76 76),Z1274,Z1274⟩,⟨Z2142,(R Z5815 u38 38),Z2142,Z2142⟩,⟨(R u127 Z3061 127),(R Z6775 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4460,Z7662,(R (R Z401 u68 68) u104 104)⟩,⟨Z1421,(R (R Z5148 u38 38) u78 78),Z1421,Z1421⟩,⟨Z2339,(R Z6102 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3253 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z676,(R Z4748 u76 76),(R Z7832 u104 104),Z676⟩,⟨(R Z1760 u106 106),Z5532,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2546 49),Z6312,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3510,Z7055,Z3510,Z3510⟩⟩,⟨⟨(R u20 Z979 20),(R Z4873 u38 38),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1919,Z5671,Z1919,Z1919⟩,⟨(R u63 Z2814 63),Z6656,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3741,(R Z7194 u82 82),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R Z7251 u82 82),(R u1 Z7 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4913 u76 76) u78 78),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1978,(R Z5724 u38 38),Z1978,Z1978⟩,⟨(R Z2883 u24 24),(R (R Z6714 u68 68) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4145 u78 78),Z7388,(R u65 Z238 65)⟩,⟨(R u30 Z1301 30),(R (R Z5041 u76 76) u106 106),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2198,(R Z5958 u68 68),Z2198,Z2198⟩,⟨(R u127 Z3151 127),(R Z6821 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z474,Z4532,(R Z7750 u104 104),Z474⟩,⟨(R u30 Z1506 30),(R Z5184 u78 78),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z6168,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z6917,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4804 u38 38),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1815,(R Z5559 u106 106),Z1815,Z1815⟩,⟨Z2653,Z6454,Z2653,Z2653⟩,⟨Z3579,(R Z7115 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R (R (R Z7275 u82 82) u104 104) u116 116),(R u65 Z31 65)⟩,⟨Z1167,(R Z4966 u76 76),Z1167,Z1167⟩,⟨(R u48 Z2039 48),(R Z5760 u38 38),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2953 113),(R Z6742 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z292 86),Z4316,(R Z7470 u104 104),(R u86 Z292 86)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5105 u78 78),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u48 Z2243 48),(R Z5998 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u30 Z3196 30),(R (R Z6849 u68 68) u104 104),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4593 u38 38) u106 106),(R Z7773 u116 116),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5461,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2509 49),(R (R Z6206 u82 82) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3380,Z7000,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z766 15),Z4826,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1832,(R Z5599 u38 38),Z1832,Z1832⟩,⟨(R u113 Z2744 113),Z6556,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3637,(R Z7153 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4000,Z7294,(R u65 Z70 65)⟩,⟨Z1242,(R (R Z4993 u38 38) u76 76),Z1242,Z1242⟩,⟨Z2121,(R Z5790 u38 38),Z2121,Z2121⟩,⟨(R u124 Z3002 124),(R (R Z6760 u68 68) u82 82),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z349,Z4404,(R Z7617 u104 104),Z349⟩,⟨Z1393,(R (R Z5131 u78 78) u106 106),Z1393,Z1393⟩,⟨Z2312,(R Z6036 u82 82),Z2312,Z2312⟩,⟨(R u63 Z3232 63),(R (R Z6868 u68 68) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z591,(R (R Z4733 u76 76) u78 78),(R Z7819 u104 104),Z591⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5510,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),Z6256,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3460,(R Z7040 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z961,Z4853,Z961,Z961⟩,⟨Z1885,Z5640,Z1885,Z1885⟩,⟨(R u86 Z2789 86),Z6612,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3697,(R Z7173 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4080 u76 76),(R Z7336 u104 104),(R u20 Z158 20)⟩,⟨Z1285,(R Z5015 u76 76),Z1285,Z1285⟩,⟨Z2146,(R Z5822 u106 106),Z2146,Z2146⟩,⟨(R u124 Z3101 124),(R Z6781 u68 68),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4472,(R (R Z7670 u104 104) u116 116),(R u1 Z415 1)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5152 u78 78),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2344,Z6112,Z2344,Z2344⟩,⟨(R u127 Z3257 127),Z6885,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u30 Z691 30),(R Z4755 u78 78),Z7839,(R u30 Z691 30)⟩,⟨Z1765,Z5536,Z1765,Z1765⟩,⟨(R u49 Z2550 49),Z6336,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3524,Z7063,Z3524,Z3524⟩⟩,⟨⟨(R u20 Z986 20),Z4880,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1955,Z5684,Z1955,Z1955⟩,⟨(R u127 Z2834 127),Z6668,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3760,(R Z7215 u82 82),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R Z7255 u82 82),(R u1 Z18 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z4918 u76 76) u78 78),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z2002 u47 47),(R Z5732 u106 106),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u88 Z2900 88),(R (R Z6724 u68 68) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z258,(R (R Z4154 u38 38) u78 78),Z7394,Z258⟩,⟨(R u30 Z1305 30),(R Z5050 u76 76),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2212 u47 47),(R Z5966 u68 68),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3162 127),(R Z6825 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z483,Z4544,Z7755,Z483⟩,⟨(R u30 Z1513 30),Z5420,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z6176 u82 82),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨Z3320,Z6924,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z753 79),Z4810,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1820,(R Z5567 u106 106),Z1820,Z1820⟩,⟨(R Z2668 u60 60),Z6470,(R Z2668 u60 60),(R Z2668 u60 60)⟩,⟨Z3604,Z7132,Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R Z7279 u82 82),(R u1 Z36 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z4970 u38 38) u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2049,Z5765,Z2049,Z2049⟩,⟨Z2961,(R Z6746 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z308 15),Z4324,(R Z7476 u116 116),(R u15 Z308 15)⟩,⟨Z1363,(R Z5110 u78 78),Z1363,Z1363⟩,⟨(R u48 Z2249 48),(R Z6008 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3209,(R Z6854 u68 68),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z557 79),(R Z4618 u38 38),(R Z7791 u116 116),(R u79 Z557 79)⟩,⟨(R Z1631 u24 24),Z5470,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2518 49),(R Z6214 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3397,(R (R Z7019 u104 104) u116 116),Z3397,Z3397⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),Z4835,(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨Z1836,Z5607,Z1836,Z1836⟩,⟨Z2755,Z6568,Z2755,Z2755⟩,⟨Z3644,(R Z7157 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4012,Z7301,(R u1 Z92 1)⟩,⟨Z1259,(R Z5001 u76 76),Z1259,Z1259⟩,⟨(R Z2133 u106 106),(R (R Z5797 u38 38) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3016 u106 106),(R Z6764 u68 68),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z366,Z4420,Z7629,Z366⟩,⟨Z1397,(R Z5138 u78 78),Z1397,Z1397⟩,⟨(R Z2321 u47 47),Z6072,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u63 Z3238 63),(R Z6872 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4739 u76 76),(R (R Z7824 u104 104) u116 116),(R u15 Z631 15)⟩,⟨(R Z1735 u38 38),Z5520,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2538 113),Z6276,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3465,(R Z7045 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R Z965 u84 84),(R Z4859 u38 38),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1894 u38 38),Z5655,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2793,Z6624,Z2793,Z2793⟩,⟨Z3710,(R Z7180 u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4096 u76 76) u106 106),Z7356,Z163⟩,⟨(R u30 Z1289 30),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2150,Z5836,Z2150,Z2150⟩,⟨(R u124 Z3113 124),(R (R Z6786 u68 68) u104 104),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4502,(R Z7679 u116 116),(R u65 Z440 65)⟩,⟨Z1490,(R (R (R Z5158 u38 38) u78 78) u106 106),Z1490,Z1490⟩,⟨(R u48 Z2349 48),Z6132,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3261 127),Z6897,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4759 u38 38) u78 78),(R Z7846 u116 116),(R u15 Z731 15)⟩,⟨Z1789,(R Z5542 u38 38),Z1789,Z1789⟩,⟨(R u113 Z2575 113),Z6404,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3539,Z7067,Z3539,Z3539⟩⟩,⟨⟨(R (R u20 Z996 20) u24 24),(R Z4886 u106 106),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1959,Z5706,Z1959,Z1959⟩,⟨(R u127 Z2846 127),(R Z6678 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3764,(R Z7223 u82 82),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3842,(R (R Z7262 u82 82) u116 116),(R u65 Z22 65)⟩,⟨(R Z1153 u24 24),(R Z4955 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2024 u104 104),Z5740,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6730 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4168 u78 78),Z7444,(R (R Z271 u22 22) u38 38)⟩,⟨Z1317,(R Z5091 u78 78),Z1317,Z1317⟩,⟨Z2224,(R Z5978 u68 68),Z2224,Z2224⟩,⟨(R u127 Z3166 127),(R Z6839 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4554 u38 38),(R Z7760 u116 116),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u30 (R Z1522 u22 22) 30),Z5430,(R u30 (R Z1522 u22 22) 30),(R u30 (R Z1522 u22 22) 30)⟩,⟨(R u48 Z2465 48),(R Z6188 u82 82),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3325,Z6931,Z3325,Z3325⟩⟩,⟨⟨Z758,Z4816,Z758,Z758⟩,⟨Z1824,Z5580,Z1824,Z1824⟩,⟨(R u49 Z2719 49),(R Z6484 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3616,Z7140,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3976 u76 76),(R Z7283 u82 82),(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4978 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2086,(R Z5771 u106 106),Z2086,Z2086⟩,⟨(R Z2987 u60 60),(R (R Z6751 u68 68) u82 82),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u79 Z328 79),Z4360,Z7577,(R u79 Z328 79)⟩,⟨Z1370,(R Z5116 u78 78),Z1370,Z1370⟩,⟨Z2257,(R (R Z6018 u68 68) u116 116),Z2257,Z2257⟩,⟨Z3217,(R Z6858 u68 68),Z3217,Z3217⟩⟩,⟨⟨Z580,(R Z4654 u106 106),(R Z7798 u104 104),Z580⟩,⟨(R Z1655 u94 94),(R Z5481 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2526 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,Z7027,Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4841,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1846,Z5614,Z1846,Z1846⟩,⟨(R (R Z2776 u22 22) u38 38),Z6584,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3656,Z7162,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4050 u76 76) u78 78),Z7306,(R u65 Z128 65)⟩,⟨Z1265,(R (R Z5005 u76 76) u106 106),Z1265,Z1265⟩,⟨Z2138,(R Z5804 u38 38),Z2138,Z2138⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6770 u68 68),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4428,(R Z7649 u116 116),(R Z378 u24 24)⟩,⟨(R u20 Z1405 20),(R Z5142 u78 78),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2329,Z6088,Z2329,Z2329⟩,⟨(R u127 Z3249 127),(R Z6876 u68 68),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4743 u76 76),(R Z7828 u104 104),(R u79 Z658 79)⟩,⟨Z1751,(R Z5525 u106 106),Z1751,Z1751⟩,⟨(R u49 Z2542 49),Z6288,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3493,(R Z7049 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u20 Z972 20),Z4865,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1901,Z5662,Z1901,Z1901⟩,⟨(R u86 Z2798 86),(R Z6640 u104 104),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3733,(R (R Z7185 u82 82) u116 116),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4118 u76 76),Z7360,(R u1 Z213 1)⟩,⟨(R u30 Z1293 30),(R (R Z5028 u38 38) u76 76),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2154,(R Z5844 u106 106),Z2154,Z2154⟩,⟨(R u124 (R Z3121 u116 116) 124),(R Z6808 u68 68),(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4518 u38 38),Z7736,(R u65 Z449 65)⟩,⟨(R Z1494 u94 94),(R (R Z5164 u38 38) u78 78),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2355,Z6148,Z2355,Z2355⟩,⟨(R u63 Z3268 63),(R Z6904 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4763 u78 78),Z7851,(R (R u15 Z741 15) u47 47)⟩,⟨Z1799,Z5548,Z1799,Z1799⟩,⟨(R u49 Z2598 49),Z6428,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3553,Z7097,Z3553,Z3553⟩⟩,⟨⟨(R Z1046 u22 22),Z4902,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1969,Z5711,Z1969,Z1969⟩,⟨(R u127 Z2852 127),Z6696,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3773,(R (R Z7231 u82 82) u104 104),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3814,(R Z7237 u82 82),(R u1 Z4 1)⟩,⟨(R u86 Z1057 86),(R (R Z4910 u76 76) u78 78),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z1974 u104 104),(R Z5719 u38 38),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2871,(R Z6708 u116 116),Z2871,Z2871⟩⟩,⟨⟨(R u65 Z232 65),(R Z4138 u78 78),(R (R Z7380 u104 104) u116 116),(R u65 Z232 65)⟩,⟨Z1298,(R (R Z5036 u76 76) u106 106),Z1298,Z1298⟩,⟨Z2162,Z5922,Z2162,Z2162⟩,⟨(R u63 Z3136 63),(R Z6817 u68 68),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z463,(R Z4526 u106 106),Z7747,Z463⟩,⟨(R u30 Z1501 30),(R (R Z5173 u78 78) u106 106),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2367,Z6162,Z2367,Z2367⟩,⟨(R u127 Z3292 127),(R Z6913 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4801,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1812,(R Z5554 u38 38),Z1812,Z1812⟩,⟨(R u113 Z2635 113),(R Z6440 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3572,Z7106,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R (R Z7272 u82 82) u104 104),(R u65 Z28 65)⟩,⟨(R u88 Z1161 88),(R Z4960 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u48 Z2035 48),(R (R Z5754 u38 38) u106 106),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2946 113),(R Z6736 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4186 u78 78),(R Z7465 u116 116),(R u86 Z285 86)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5102 u78 78),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2240,(R Z5992 u68 68),Z2240,Z2240⟩,⟨(R u30 Z3193 30),(R (R Z6845 u68 68) u116 116),(R u30 Z3193 30),(R u30 Z3193 30)⟩⟩,⟨⟨(R u15 Z518 15),Z4572,(R Z7766 u116 116),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5451,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z6202 u82 82),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3372,Z6995,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z763 15),Z4821,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1829,Z5595,Z1829,Z1829⟩,⟨(R u113 Z2738 113),(R Z6544 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3632,Z7147,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3993,(R (R Z7290 u82 82) u116 116),(R u1 Z45 1)⟩,⟨Z1235,(R Z4988 u76 76),Z1235,Z1235⟩,⟨Z2107,Z5780,Z2107,Z2107⟩,⟨(R u124 Z2992 124),(R (R (R Z6757 u68 68) u82 82) u104 104),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4378,(R Z7614 u104 104),(R u79 Z343 79)⟩,⟨Z1389,(R Z5127 u78 78),Z1389,Z1389⟩,⟨Z2300,(R Z6028 u68 68),Z2300,Z2300⟩,⟨(R Z3227 u94 94),(R (R Z6865 u68 68) u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z588,Z4690,Z7814,Z588⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5493 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6232 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3437,(R Z7035 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z917,(R Z4850 u38 38),Z917,Z917⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5632 u106 106),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨Z2782,Z6600,Z2782,Z2782⟩,⟨Z3680,Z7169,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z4074 u76 76),Z7328,(R u20 Z149 20)⟩,⟨Z1280,(R (R Z5012 u38 38) u76 76),Z1280,Z1280⟩,⟨Z2143,(R Z5817 u106 106),Z2143,Z2143⟩,⟨(R u127 Z3062 127),(R (R Z6776 u68 68) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,Z4466,(R Z7667 u104 104),Z406⟩,⟨(R u124 Z1424 124),(R Z5149 u78 78),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2340,(R Z6104 u82 82),Z2340,Z2340⟩,⟨(R u127 Z3254 127),(R (R Z6882 u68 68) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4750 u76 76),Z7833,(R u30 Z688 30)⟩,⟨Z1761,(R Z5533 u38 38),Z1761,Z1761⟩,⟨(R u49 Z2547 49),Z6314,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3517,Z7058,Z3517,Z3517⟩⟩,⟨⟨(R u20 Z980 20),(R Z4876 u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1920,(R (R Z5673 u38 38) u106 106),Z1920,Z1920⟩,⟨(R u63 Z2815 63),Z6660,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3756,(R (R Z7195 u82 82) u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3826,(R Z7252 u82 82),(R u1 Z8 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R Z4914 u76 76) u78 78) u106 106),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1983,(R Z5725 u106 106),Z1983,Z1983⟩,⟨(R Z2884 u24 24),(R Z6715 u68 68),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4146 u78 78),(R Z7389 u116 116),(R u65 Z239 65)⟩,⟨Z1302,(R Z5044 u76 76),Z1302,Z1302⟩,⟨Z2203,(R Z5960 u68 68),Z2203,Z2203⟩,⟨(R u127 Z3152 127),(R (R Z6822 u68 68) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z475,Z4534,(R (R Z7751 u104 104) u116 116),Z475⟩,⟨(R u30 Z1507 30),(R Z5186 u78 78),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z6170 u82 82),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3317,Z6919,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z750 79),Z4805,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,Z5561,Z1817,Z1817⟩,⟨(R u20 Z2654 20),Z6460,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3601,Z7117,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3874,(R (R Z7276 u82 82) u104 104),(R u65 Z32 65)⟩,⟨Z1168,(R Z4967 u76 76),Z1168,Z1168⟩,⟨Z2040,(R Z5761 u106 106),Z2040,Z2040⟩,⟨(R u113 Z2955 113),(R Z6743 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4318,(R (R Z7471 u104 104) u116 116),(R Z295 u78 78)⟩,⟨Z1341,(R (R Z5106 u38 38) u78 78),Z1341,Z1341⟩,⟨Z2244,(R Z6000 u68 68),Z2244,Z2244⟩,⟨(R u30 Z3197 30),(R Z6851 u68 68),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4594 u38 38) u106 106),(R Z7777 u104 104),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5463,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2510 49),(R (R Z6208 u82 82) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3392,(R Z7002 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4827,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1833,Z5600,Z1833,Z1833⟩,⟨(R u113 Z2745 113),(R Z6558 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3639,(R Z7154 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4002,Z7297,(R (R Z87 u68 68) u82 82)⟩,⟨Z1251,(R (R Z4995 u76 76) u106 106),Z1251,Z1251⟩,⟨Z2128,(R Z5791 u38 38),Z2128,Z2128⟩,⟨(R u124 Z3004 124),(R (R (R Z6761 u68 68) u82 82) u116 116),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨Z353,Z4410,Z7618,Z353⟩,⟨Z1394,(R Z5132 u78 78),Z1394,Z1394⟩,⟨(R Z2316 u47 47),Z6040,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 Z3233 63),(R Z6869 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z618,(R Z4736 u76 76),(R (R Z7820 u104 104) u116 116),Z618⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5511,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2535 113),Z6264,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3462,(R Z7041 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z962,Z4854,Z962,Z962⟩,⟨Z1886,Z5651,Z1886,Z1886⟩,⟨Z2790,Z6616,Z2790,Z2790⟩,⟨Z3703,(R Z7175 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z159,(R Z4084 u76 76),Z7338,Z159⟩,⟨Z1286,(R Z5018 u76 76),Z1286,Z1286⟩,⟨Z2147,Z5825,Z2147,Z2147⟩,⟨(R u124 Z3107 124),(R Z6783 u68 68),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u1 Z426 1),Z4476,(R Z7671 u104 104),(R u1 Z426 1)⟩,⟨Z1447,(R Z5154 u78 78),Z1447,Z1447⟩,⟨Z2345,Z6118,Z2345,Z2345⟩,⟨(R u127 Z3258 127),Z6891,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z693,(R Z4756 u78 78),(R Z7840 u116 116),Z693⟩,⟨Z1770,Z5537,Z1770,Z1770⟩,⟨(R u49 Z2551 49),(R Z6338 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3525,Z7064,Z3525,Z3525⟩⟩,⟨⟨(R u20 Z990 20),Z4882,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1956,Z5686,Z1956,Z1956⟩,⟨(R u127 Z2837 127),Z6670,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3761,(R Z7217 u82 82),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R Z7256 u82 82),(R u65 Z19 65)⟩,⟨Z1129,(R (R Z4920 u76 76) u78 78),Z1129,Z1129⟩,⟨Z2015,(R Z5733 u106 106),Z2015,Z2015⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6726 u68 68),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4158 u78 78),(R Z7395 u116 116),(R Z268 u22 22)⟩,⟨(R u30 Z1306 30),(R Z5055 u76 76),(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R Z2214 u47 47),(R Z5968 u68 68),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3163 127),(R (R Z6826 u68 68) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z484,Z4550,(R Z7756 u116 116),Z484⟩,⟨(R u30 Z1516 30),Z5421,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6182 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3321,Z6927,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z754 79),Z4812,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1821,(R Z5569 u106 106),Z1821,Z1821⟩,⟨Z2700,Z6472,Z2700,Z2700⟩,⟨Z3613,Z7133,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R (R Z7280 u82 82) u116 116),(R u1 Z37 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4972 u76 76) u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u48 Z2050 48),Z5767,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2965,(R Z6747 u68 68),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z309 15),Z4326,Z7479,(R u15 Z309 15)⟩,⟨Z1364,(R Z5112 u78 78),Z1364,Z1364⟩,⟨Z2251,(R Z6010 u68 68),Z2251,Z2251⟩,⟨Z3211,(R Z6855 u68 68),Z3211,Z3211⟩⟩,⟨⟨(R Z562 u76 76),(R Z4621 u106 106),Z7792,(R Z562 u76 76)⟩,⟨(R u88 Z1649 88),(R (R Z5474 u38 38) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2522 49),(R Z6216 u82 82),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3399,Z7023,Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4837,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1837,(R Z5608 u38 38),Z1837,Z1837⟩,⟨Z2764,Z6572,Z2764,Z2764⟩,⟨Z3649,Z7158,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4014 u38 38),Z7303,(R u1 Z104 1)⟩,⟨Z1260,(R Z5002 u76 76),Z1260,Z1260⟩,⟨(R Z2134 u106 106),(R (R Z5799 u38 38) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3037 63),(R Z6766 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4422,(R Z7631 u116 116),(R Z374 u24 24)⟩,⟨(R u20 Z1399 20),(R (R Z5139 u38 38) u78 78),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2326,(R Z6076 u104 104),Z2326,Z2326⟩,⟨(R u63 Z3241 63),(R Z6873 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4740 u76 76),(R Z7825 u104 104),(R u15 Z634 15)⟩,⟨Z1736,Z5521,Z1736,Z1736⟩,⟨(R u113 Z2539 113),Z6280,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3467,(R (R Z7046 u82 82) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R Z966 u84 84),Z4860,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1896 u38 38),(R Z5656 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u86 Z2794 86),Z6628,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3718,(R (R Z7181 u82 82) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z194,(R Z4098 u76 76),Z7357,Z194⟩,⟨Z1290,(R (R Z5023 u38 38) u76 76),Z1290,Z1290⟩,⟨Z2151,(R Z5838 u106 106),Z2151,Z2151⟩,⟨(R u124 Z3116 124),(R Z6787 u68 68),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4510,(R Z7682 u116 116),(R u65 Z441 65)⟩,⟨Z1491,(R (R Z5159 u38 38) u78 78),Z1491,Z1491⟩,⟨(R u48 Z2351 48),Z6136,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3263 127),(R Z6898 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4760 u78 78),(R Z7847 u116 116),(R u15 Z732 15)⟩,⟨Z1796,Z5543,Z1796,Z1796⟩,⟨(R (R Z2593 u82 82) u116 116),Z6410,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3540,Z7069,Z3540,Z3540⟩⟩,⟨⟨Z1023,(R Z4888 u106 106),Z1023,Z1023⟩,⟨Z1960,(R Z5708 u38 38),Z1960,Z1960⟩,⟨(R u127 Z2847 127),(R Z6680 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3765,(R (R Z7224 u82 82) u116 116),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3845,(R (R Z7265 u82 82) u104 104),(R u65 Z23 65)⟩,⟨(R Z1154 u24 24),(R Z4956 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2025 u104 104),Z5744,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2926 49),(R (R Z6731 u68 68) u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4170 u78 78),(R Z7446 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨Z1318,(R (R Z5093 u38 38) u78 78),Z1318,Z1318⟩,⟨Z2229,(R Z5980 u68 68),Z2229,Z2229⟩,⟨Z3175,(R (R Z6841 u68 68) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4560,Z7761,(R (R Z509 u76 76) u106 106)⟩,⟨(R u30 (R Z1525 u22 22) 30),(R Z5436 u106 106),(R u30 (R Z1525 u22 22) 30),(R u30 (R Z1525 u22 22) 30)⟩,⟨(R u48 Z2468 48),(R Z6194 u82 82),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3326,(R Z6968 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z759 15),(R Z4817 u38 38),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1825,Z5585,Z1825,Z1825⟩,⟨(R u113 Z2727 113),Z6490,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3617,Z7141,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3978 u78 78),(R (R Z7284 u82 82) u116 116),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4980 u76 76),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2090,(R Z5773 u106 106),Z2090,Z2090⟩,⟨(R Z2988 u60 60),(R (R Z6752 u68 68) u82 82),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u79 Z331 79),Z4366,(R Z7590 u104 104),(R u79 Z331 79)⟩,⟨Z1371,(R (R Z5118 u38 38) u78 78),Z1371,Z1371⟩,⟨(R u48 Z2260 48),(R (R Z6020 u68 68) u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3220,(R (R Z6860 u68 68) u116 116),Z3220,Z3220⟩⟩,⟨⟨Z581,(R Z4656 u106 106),(R Z7799 u104 104),Z581⟩,⟨Z1659,Z5487,Z1659,Z1659⟩,⟨(R u113 Z2527 113),(R (R Z6224 u82 82) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3420,(R Z7028 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4842 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5618 u38 38) u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6588,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3661,Z7163,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4052 u76 76) u78 78),Z7322,(R u65 Z129 65)⟩,⟨Z1267,(R Z5006 u76 76),Z1267,Z1267⟩,⟨Z2139,(R Z5806 u38 38),Z2139,Z2139⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z6772 u68 68) u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4432,(R Z7653 u104 104),(R Z379 u24 24)⟩,⟨Z1406,(R Z5143 u78 78),Z1406,Z1406⟩,⟨Z2330,(R Z6090 u116 116),Z2330,Z2330⟩,⟨(R u127 Z3250 127),(R Z6877 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4744 u76 76) u106 106),(R Z7829 u104 104),(R u79 Z659 79)⟩,⟨Z1754,Z5526,Z1754,Z1754⟩,⟨(R u49 Z2543 49),Z6292,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3495,(R (R Z7050 u82 82) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u20 Z973 20),Z4867,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1906,(R Z5663 u38 38),Z1906,Z1906⟩,⟨(R u86 Z2799 86),(R (R Z6642 u104 104) u116 116),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3735,(R Z7186 u82 82),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4130 u78 78),Z7361,(R u65 Z221 65)⟩,⟨(R u30 Z1294 30),(R (R Z5029 u76 76) u106 106),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2155,(R Z5846 u106 106),Z2155,Z2155⟩,⟨(R u124 (R Z3122 u116 116) 124),(R Z6809 u68 68),(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4519 u38 38),Z7737,(R u65 Z450 65)⟩,⟨(R Z1495 u94 94),(R (R Z5165 u78 78) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2358,Z6152,Z2358,Z2358⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z6905 u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4765 u78 78),(R Z7852 u116 116),(R u79 Z742 79)⟩,⟨Z1800,Z5550,Z1800,Z1800⟩,⟨(R u49 Z2610 49),Z6430,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3557,(R Z7100 u104 104),Z3557,Z3557⟩⟩,⟨⟨(R Z1048 u22 22),(R (R Z4906 u76 76) u78 78),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1970,Z5714,Z1970,Z1970⟩,⟨Z2855,Z6700,Z2855,Z2855⟩,⟨Z3774,(R Z7233 u82 82),Z3774,Z3774⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3816,(R Z7248 u82 82),(R u1 Z5 1)⟩,⟨(R u86 Z1058 86),(R (R Z4911 u76 76) u78 78),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z1976 u104 104),(R Z5720 u38 38),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2881 u24 24),Z6712,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4140 u78 78),(R Z7385 u116 116),(R u65 Z233 65)⟩,⟨(R u30 Z1299 30),(R (R Z5037 u76 76) u106 106),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨Z2189,(R Z5954 u68 68),Z2189,Z2189⟩,⟨(R u63 Z3138 63),(R Z6819 u68 68),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z471,(R Z4528 u106 106),(R Z7748 u104 104),Z471⟩,⟨(R u30 Z1503 30),(R (R Z5175 u78 78) u106 106),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2382,Z6164,Z2382,Z2382⟩,⟨(R u127 Z3294 127),(R (R Z6914 u82 82) u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4802,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1813,(R Z5556 u38 38),Z1813,Z1813⟩,⟨(R u113 Z2636 113),Z6446,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,(R Z7111 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R (R Z7273 u82 82) u104 104),(R u65 Z29 65)⟩,⟨(R u88 Z1162 88),(R Z4963 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2036,(R Z5755 u38 38),Z2036,Z2036⟩,⟨(R u113 Z2947 113),(R Z6738 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z286,(R Z4188 u78 78),(R Z7468 u104 104),Z286⟩,⟨(R Z1338 u82 82),(R Z5103 u78 78),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2241,(R Z5994 u68 68),Z2241,Z2241⟩,⟨Z3194,(R Z6846 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z519 15),Z4580,(R Z7767 u116 116),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5455 u38 38),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6204 u82 82),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3375,Z6996,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z764 15),Z4823,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1830,Z5597,Z1830,Z1830⟩,⟨(R u113 Z2739 113),Z6548,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3633,Z7151,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3994,(R (R Z7291 u82 82) u116 116),(R u65 Z66 65)⟩,⟨Z1236,(R Z4990 u76 76),Z1236,Z1236⟩,⟨Z2108,Z5787,Z2108,Z2108⟩,⟨(R u124 Z2995 124),(R (R Z6758 u68 68) u82 82),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u79 Z344 79),Z4384,(R (R Z7615 u104 104) u116 116),(R u79 Z344 79)⟩,⟨Z1390,(R Z5128 u78 78),Z1390,Z1390⟩,⟨Z2301,Z6032,Z2301,Z2301⟩,⟨(R Z3228 u94 94),(R (R (R Z6866 u68 68) u104 104) u116 116),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z589,Z4706,(R Z7815 u116 116),Z589⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5507,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2532 113),Z6244,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3452,(R Z7037 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u20 Z922 20),Z4851,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5635 u106 106),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u86 Z2783 86),(R Z6604 u104 104),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3684,(R Z7170 u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4077 u76 76),Z7330,(R u20 Z153 20)⟩,⟨Z1282,(R Z5013 u76 76),Z1282,Z1282⟩,⟨Z2144,(R Z5818 u106 106),Z2144,Z2144⟩,⟨(R u127 Z3063 127),(R Z6777 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4468,(R Z7668 u104 104),(R u1 Z408 1)⟩,⟨(R u124 Z1427 124),(R (R Z5150 u78 78) u106 106),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2342,Z6108,Z2342,Z2342⟩,⟨(R u127 Z3255 127),(R Z6883 u68 68),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z689,(R Z4753 u78 78),Z7836,Z689⟩,⟨(R Z1762 u106 106),Z5534,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2548 49),Z6330,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3521,(R Z7061 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u20 Z984 20),Z4877,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1922,(R Z5677 u38 38),Z1922,Z1922⟩,⟨(R u63 Z2821 63),(R Z6662 u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3758,(R Z7197 u82 82),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3827,(R Z7253 u82 82),(R u1 Z9 1)⟩,⟨(R u86 Z1112 86),(R (R Z4915 u76 76) u78 78),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1984,Z5729,Z1984,Z1984⟩,⟨(R Z2885 u24 24),(R Z6719 u68 68),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z244,(R Z4148 u78 78),(R Z7392 u116 116),Z244⟩,⟨Z1303,(R Z5046 u76 76),Z1303,Z1303⟩,⟨Z2204,(R (R Z5962 u68 68) u82 82),Z2204,Z2204⟩,⟨(R u127 Z3153 127),(R Z6823 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z478,Z4536,(R Z7753 u104 104),Z478⟩,⟨(R u30 Z1510 30),(R Z5191 u78 78),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z6172 u82 82),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3318,Z6920,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z751 79),(R Z4806 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1818,Z5563,Z1818,Z1818⟩,⟨(R u20 Z2660 20),Z6464,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3602,(R Z7130 u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R (R Z7277 u82 82) u104 104),(R u65 Z34 65)⟩,⟨Z1181,(R Z4968 u76 76),Z1181,Z1181⟩,⟨(R u48 Z2047 48),Z5762,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2956 113),(R Z6744 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4320,(R Z7472 u104 104),(R u15 Z302 15)⟩,⟨Z1343,(R (R Z5108 u78 78) u106 106),Z1343,Z1343⟩,⟨Z2246,(R (R Z6002 u68 68) u104 104),Z2246,Z2246⟩,⟨Z3198,(R Z6852 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z555 79),(R Z4601 u38 38),(R (R Z7779 u104 104) u116 116),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5464 u38 38),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2511 49),(R Z6210 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3394,(R Z7016 u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4828,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1834,(R Z5601 u106 106),Z1834,Z1834⟩,⟨Z2750,(R Z6560 u116 116),Z2750,Z2750⟩,⟨Z3641,(R (R Z7155 u104 104) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z88,Z4006,Z7299,Z88⟩,⟨Z1254,(R Z4996 u76 76),Z1254,Z1254⟩,⟨(R Z2130 u106 106),(R Z5793 u38 38),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u124 Z3006 124),(R (R Z6762 u68 68) u82 82),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨Z354,Z4412,Z7622,Z354⟩,⟨Z1395,(R Z5135 u78 78),Z1395,Z1395⟩,⟨(R Z2318 u47 47),Z6052,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3234 63),(R Z6870 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4737 u76 76),(R Z7822 u104 104),(R u15 Z621 15)⟩,⟨Z1712,(R Z5514 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2536 113),(R Z6268 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3463,(R Z7043 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z963,Z4856,Z963,Z963⟩,⟨Z1891,Z5653,Z1891,Z1891⟩,⟨Z2791,(R Z6618 u116 116),Z2791,Z2791⟩,⟨Z3704,(R Z7176 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4086 u38 38) u76 76),Z7339,(R u20 Z160 20)⟩,⟨Z1287,(R Z5020 u76 76),Z1287,Z1287⟩,⟨Z2148,Z5829,Z2148,Z2148⟩,⟨(R u124 Z3109 124),(R Z6784 u68 68),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4478 u38 38),(R Z7672 u104 104),(R u65 Z434 65)⟩,⟨(R u30 Z1452 30),(R Z5156 u78 78),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2347,Z6120,Z2347,Z2347⟩,⟨(R u127 Z3259 127),(R Z6894 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4757 u78 78),(R Z7841 u116 116),(R u15 Z727 15)⟩,⟨Z1783,Z5539,Z1783,Z1783⟩,⟨(R u113 Z2572 113),Z6346,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3536,(R Z7065 u116 116),Z3536,Z3536⟩⟩,⟨⟨(R (R u20 Z991 20) u24 24),(R Z4883 u106 106),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1957,(R Z5690 u106 106),Z1957,Z1957⟩,⟨(R u127 Z2840 127),Z6672,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3762,(R (R Z7220 u82 82) u104 104),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3831,(R (R Z7258 u82 82) u104 104),(R u65 Z20 65)⟩,⟨(R Z1150 u24 24),(R Z4952 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2016,(R Z5735 u106 106),Z2016,Z2016⟩,⟨Z2912,(R Z6727 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4162 u78 78) u106 106),(R Z7396 u116 116),(R Z269 u38 38)⟩,⟨(R u30 Z1307 30),(R Z5088 u78 78),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2217,(R Z5970 u68 68),Z2217,Z2217⟩,⟨(R u127 Z3164 127),(R Z6827 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4552,Z7758,(R (R Z506 u76 76) u78 78)⟩,⟨(R u30 Z1519 30),(R Z5424 u106 106),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6184 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3322,Z6928,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z755 79),Z4814,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1822,(R Z5571 u106 106),Z1822,Z1822⟩,⟨(R u49 Z2706 49),Z6480,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,(R Z7134 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R Z7281 u82 82),(R u1 Z38 1)⟩,⟨(R u88 Z1216 88),(R Z4973 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2083,(R Z5768 u106 106),Z2083,Z2083⟩,⟨Z2984,(R (R Z6748 u68 68) u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z314 15),Z4328,(R Z7487 u116 116),(R u15 Z314 15)⟩,⟨Z1366,(R Z5114 u78 78),Z1366,Z1366⟩,⟨(R u48 Z2253 48),(R Z6012 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3214,(R (R Z6856 u68 68) u104 104),Z3214,Z3214⟩⟩,⟨⟨Z569,Z4640,(R Z7794 u116 116),Z569⟩,⟨(R u88 Z1650 88),(R Z5478 u38 38),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2524 49),(R Z6218 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3412,(R Z7024 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4838,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1838,(R Z5610 u106 106),Z1838,Z1838⟩,⟨(R Z2774 u38 38),(R Z6576 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3651,Z7159,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R Z7304 u116 116),(R u65 Z126 65)⟩,⟨Z1262,(R (R Z5003 u38 38) u76 76),Z1262,Z1262⟩,⟨Z2135,(R (R Z5801 u38 38) u106 106),Z2135,Z2135⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6767 u68 68),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R Z376 u24 24),Z4424,Z7643,(R Z376 u24 24)⟩,⟨Z1400,(R Z5140 u78 78),Z1400,Z1400⟩,⟨Z2327,Z6080,Z2327,Z2327⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6874 u68 68),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4741 u76 76),(R Z7826 u104 104),(R u79 Z656 79)⟩,⟨(R Z1737 u38 38),Z5522,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2540 113),(R Z6282 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,(R Z7047 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R Z967 u84 84),(R Z4861 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1899,Z5657,Z1899,Z1899⟩,⟨(R u86 Z2795 86),(R Z6632 u104 104),(R u86 Z2795 86),(R u86 Z2795 86)⟩,⟨Z3719,(R Z7183 u82 82),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4100 u76 76),Z7358,(R u1 Z200 1)⟩,⟨Z1291,(R (R Z5024 u38 38) u76 76),Z1291,Z1291⟩,⟨Z2152,(R Z5840 u106 106),Z2152,Z2152⟩,⟨(R u124 (R Z3118 u116 116) 124),(R (R Z6790 u68 68) u116 116),(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4516,Z7684,(R u65 Z446 65)⟩,⟨Z1492,(R (R Z5160 u38 38) u78 78),Z1492,Z1492⟩,⟨(R u48 Z2352 48),Z6140,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3266 63),Z6900,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4761 u78 78) u106 106),(R Z7849 u116 116),(R u15 Z735 15)⟩,⟨Z1797,(R Z5544 u106 106),Z1797,Z1797⟩,⟨Z2594,Z6412,Z2594,Z2594⟩,⟨Z3542,(R Z7079 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R Z1044 u22 22),Z4891,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1967,Z5709,Z1967,Z1967⟩,⟨(R u127 Z2849 127),Z6684,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3767,(R Z7226 u82 82),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R Z7267 u82 82),(R u65 Z24 65)⟩,⟨(R u88 Z1156 88),(R (R Z4957 u38 38) u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2027 u104 104),Z5746,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2932 49),(R Z6732 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z4172 u78 78),Z7448,(R (R Z273 u22 22) u38 38)⟩,⟨Z1324,(R Z5094 u78 78),Z1324,Z1324⟩,⟨Z2236,(R Z5982 u68 68),Z2236,Z2236⟩,⟨Z3177,(R Z6842 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4564 u106 106),Z7762,(R (R Z510 u78 78) u106 106)⟩,⟨(R u30 (R Z1526 u22 22) 30),Z5440,(R u30 (R Z1526 u22 22) 30),(R u30 (R Z1526 u22 22) 30)⟩,⟨(R u48 Z2469 48),(R Z6196 u82 82),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3327,Z6969,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z760 15),Z4818,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1826,Z5587,Z1826,Z1826⟩,⟨(R u113 Z2731 113),Z6492,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3618,(R Z7142 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3980 u78 78),(R Z7286 u82 82),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4981 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2095,Z5774,Z2095,Z2095⟩,⟨(R Z2989 u60 60),(R (R Z6754 u68 68) u82 82),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u79 Z335 79),Z4370,Z7592,(R u79 Z335 79)⟩,⟨Z1375,(R (R Z5120 u78 78) u106 106),Z1375,Z1375⟩,⟨(R u124 Z2276 124),(R Z6022 u68 68),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3224,(R Z6862 u68 68),Z3224,Z3224⟩⟩,⟨⟨Z585,(R Z4664 u106 106),(R (R Z7800 u104 104) u116 116),Z585⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5488 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2528 113),(R Z6226 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3432,(R Z7031 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4846,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5622 u38 38),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6590 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3663,(R Z7164 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4061 u76 76),Z7324,(R u65 Z130 65)⟩,⟨Z1268,(R Z5007 u76 76),Z1268,Z1268⟩,⟨Z2140,(R Z5808 u38 38),Z2140,Z2140⟩,⟨(R u127 Z3056 127),(R Z6773 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4444 u106 106),Z7655,(R u88 Z382 88)⟩,⟨(R u20 Z1408 20),(R Z5145 u78 78),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2331,(R Z6092 u116 116),Z2331,Z2331⟩,⟨(R u127 Z3251 127),(R (R Z6878 u68 68) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4745 u76 76),(R (R Z7830 u104 104) u116 116),(R u79 Z660 79)⟩,⟨Z1757,Z5529,Z1757,Z1757⟩,⟨(R u49 Z2544 49),Z6302,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3496,(R Z7051 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u20 Z974 20),(R Z4868 u38 38),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1913,(R Z5665 u106 106),Z1913,Z1913⟩,⟨Z2800,(R (R Z6644 u104 104) u116 116),Z2800,Z2800⟩,⟨Z3738,(R Z7187 u82 82),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4132 u78 78),Z7371,(R u65 Z225 65)⟩,⟨(R u30 Z1295 30),(R Z5030 u76 76),(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨Z2156,(R Z5851 u106 106),Z2156,Z2156⟩,⟨(R u124 (R Z3123 u116 116) 124),(R (R Z6811 u68 68) u104 104),(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4520 u38 38),(R Z7738 u116 116),(R u65 Z452 65)⟩,⟨(R Z1496 u94 94),(R Z5169 u78 78),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u48 Z2360 48),Z6156,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3273 63),(R Z6907 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4767 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1801,(R Z5551 u38 38),Z1801,Z1801⟩,⟨(R u113 Z2632 113),Z6432,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3559,Z7101,Z3559,Z3559⟩⟩,⟨⟨(R u86 Z1051 86),(R (R Z4907 u76 76) u78 78),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z1971 u104 104),Z5716,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2859,(R Z6702 u116 116),Z2859,Z2859⟩,⟨Z3794,(R Z7234 u82 82),Z3794,Z3794⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3817,(R (R Z7250 u82 82) u104 104),(R u1 Z6 1)⟩,⟨Z1075,(R (R (R Z4912 u38 38) u76 76) u78 78),Z1075,Z1075⟩,⟨Z1977,(R Z5722 u38 38),Z1977,Z1977⟩,⟨(R Z2882 u24 24),(R Z6713 u68 68),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4142 u78 78),Z7387,(R u65 Z237 65)⟩,⟨(R u30 Z1300 30),(R (R Z5039 u76 76) u106 106),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨Z2191,(R Z5956 u68 68),Z2191,Z2191⟩,⟨(R u63 Z3140 63),(R Z6820 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z472,Z4530,(R Z7749 u104 104),Z472⟩,⟨(R u30 Z1504 30),(R (R Z5177 u78 78) u106 106),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R (R Z2395 u106 106) u112 112),Z6166,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z6916 u82 82),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4803,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1814,(R Z5558 u38 38),Z1814,Z1814⟩,⟨(R Z2645 u116 116),Z6448,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3578,Z7114,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R (R Z7274 u82 82) u104 104),(R u65 Z30 65)⟩,⟨(R u88 Z1165 88),(R Z4965 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u48 Z2038 48),(R Z5758 u38 38),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2952 113),(R (R Z6741 u68 68) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z289 86),Z4314,(R Z7469 u104 104),(R u86 Z289 86)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5104 u78 78),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2242,(R Z5996 u68 68),Z2242,Z2242⟩,⟨(R u30 Z3195 30),(R Z6847 u68 68),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4590 u38 38),Z7768,(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5457 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u48 (R Z2479 u47 47) 48),(R (R Z6205 u82 82) u104 104),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3378,(R Z6998 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4825,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1831,Z5598,Z1831,Z1831⟩,⟨(R u113 Z2743 113),Z6552,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3635,(R Z7152 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3996,(R Z7292 u82 82),(R u65 Z68 65)⟩,⟨Z1239,(R Z4991 u76 76),Z1239,Z1239⟩,⟨Z2109,(R (R Z5789 u38 38) u106 106),Z2109,Z2109⟩,⟨Z2998,(R (R Z6759 u68 68) u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z346 79),Z4400,(R Z7616 u104 104),(R u79 Z346 79)⟩,⟨Z1392,(R (R Z5129 u38 38) u78 78),Z1392,Z1392⟩,⟨Z2302,(R Z6034 u82 82),Z2302,Z2302⟩,⟨(R Z3229 u94 94),(R (R Z6867 u68 68) u104 104),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z590,Z4726,(R Z7818 u104 104),Z590⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5509,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),Z6248,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3458,(R Z7038 u82 82),Z3458,Z3458⟩⟩,⟨⟨Z960,(R Z4852 u106 106),Z960,Z960⟩,⟨Z1871,(R Z5637 u106 106),Z1871,Z1871⟩,⟨(R u86 Z2788 86),Z6608,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3686,(R Z7171 u116 116),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4078 u76 76),Z7331,(R u20 Z155 20)⟩,⟨Z1283,(R (R Z5014 u76 76) u106 106),Z1283,Z1283⟩,⟨Z2145,(R Z5820 u106 106),Z2145,Z2145⟩,⟨(R u124 Z3100 124),(R Z6778 u68 68),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4470,(R Z7669 u104 104),(R u1 Z414 1)⟩,⟨(R u124 Z1433 124),(R Z5151 u78 78),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨Z2343,Z6110,Z2343,Z2343⟩,⟨(R u127 Z3256 127),(R Z6884 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u30 Z690 30),(R Z4754 u78 78),(R Z7837 u116 116),(R u30 Z690 30)⟩,⟨(R Z1763 u106 106),(R Z5535 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2549 49),Z6332,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3522,Z7062,Z3522,Z3522⟩⟩,⟨⟨(R u20 Z985 20),Z4878,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1923,(R Z5679 u38 38),Z1923,Z1923⟩,⟨(R u63 Z2826 63),(R Z6664 u116 116),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3759,(R (R Z7199 u82 82) u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3828,(R (R Z7254 u82 82) u116 116),(R u1 Z12 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4916 u76 76) u78 78),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2001 u47 47),Z5731,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u88 Z2889 88),(R Z6721 u68 68),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z247,(R Z4152 u78 78),Z7393,Z247⟩,⟨Z1304,(R Z5048 u76 76),Z1304,Z1304⟩,⟨(R Z2211 u47 47),(R (R Z5964 u68 68) u82 82),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3154 127),(R Z6824 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z480,Z4542,Z7754,Z480⟩,⟨(R u30 Z1512 30),Z5419,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6174 u82 82),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3319,Z6922,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z752 79),Z4807,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1819,(R Z5566 u106 106),Z1819,Z1819⟩,⟨(R u20 Z2666 20),(R Z6468 u104 104),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3603,Z7131,Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z35,Z3878,(R Z7278 u82 82),Z35⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4969 u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u48 Z2048 48),Z5763,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2958 113),(R (R Z6745 u68 68) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4322,(R Z7473 u104 104),(R u15 Z305 15)⟩,⟨Z1362,(R Z5109 u78 78),Z1362,Z1362⟩,⟨(R u48 Z2247 48),(R (R Z6004 u68 68) u104 104),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3208,(R (R Z6853 u68 68) u116 116),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z556 79),(R Z4610 u38 38),(R Z7788 u116 116),(R u79 Z556 79)⟩,⟨Z1606,(R Z5466 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2514 49),(R Z6212 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3395,(R Z7018 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z792 79),(R Z4831 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1835,Z5605,Z1835,Z1835⟩,⟨Z2753,Z6562,Z2753,Z2753⟩,⟨Z3642,(R Z7156 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4008,(R Z7300 u104 104),(R u1 Z91 1)⟩,⟨Z1256,(R Z4999 u76 76),Z1256,Z1256⟩,⟨(R Z2131 u106 106),(R (R Z5796 u38 38) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3009,(R (R Z6763 u68 68) u82 82),Z3009,Z3009⟩⟩,⟨⟨Z364,Z4418,Z7626,Z364⟩,⟨(R u20 Z1396 20),(R Z5137 u78 78),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2319 u47 47),Z6056,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 Z3237 63),(R (R Z6871 u68 68) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4738 u76 76),(R Z7823 u104 104),(R u15 Z622 15)⟩,⟨(R Z1733 u38 38),Z5518,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2537 113),Z6272,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3464,(R Z7044 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R Z964 u84 84),Z4858,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1893 u38 38),(R Z5654 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u86 Z2792 86),(R Z6620 u116 116),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3708,(R Z7178 u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4092 u76 76),(R Z7340 u116 116),(R u20 Z161 20)⟩,⟨Z1288,(R (R Z5021 u38 38) u76 76),Z1288,Z1288⟩,⟨Z2149,Z5831,Z2149,Z2149⟩,⟨(R u124 Z3110 124),(R Z6785 u68 68),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4482,Z7674,(R u65 Z437 65)⟩,⟨(R u30 Z1455 30),(R (R Z5157 u38 38) u78 78),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2348,Z6130,Z2348,Z2348⟩,⟨(R u127 Z3260 127),Z6895,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4758 u78 78),Z7845,(R u15 Z728 15)⟩,⟨Z1788,Z5541,Z1788,Z1788⟩,⟨(R u113 Z2573 113),Z6402,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3538,Z7066,Z3538,Z3538⟩⟩,⟨⟨(R (R u20 Z995 20) u24 24),(R Z4884 u106 106),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1958,(R Z5692 u106 106),Z1958,Z1958⟩,⟨(R u127 Z2841 127),Z6676,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3763,(R Z7222 u82 82),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R Z7260 u82 82),(R u65 Z21 65)⟩,⟨(R Z1151 u24 24),(R Z4953 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2022,(R Z5737 u106 106),Z2022,Z2022⟩,⟨(R u49 Z2920 49),(R (R Z6728 u68 68) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4164 u78 78) u106 106),Z7426,(R (R Z270 u22 22) u38 38)⟩,⟨Z1308,(R Z5089 u78 78),Z1308,Z1308⟩,⟨Z2219,(R Z5972 u68 68),Z2219,Z2219⟩,⟨(R u127 Z3165 127),(R Z6828 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4553 u38 38),Z7759,(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u30 (R Z1521 u22 22) 30),Z5428,(R u30 (R Z1521 u22 22) 30),(R u30 (R Z1521 u22 22) 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6186 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R Z6929 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z757 79),Z4815,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1823,Z5574,Z1823,Z1823⟩,⟨(R u49 Z2707 49),(R Z6482 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,Z7136,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3934,(R Z7282 u82 82),(R u1 Z39 1)⟩,⟨(R u88 Z1218 88),(R Z4976 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2084,(R Z5769 u106 106),Z2084,Z2084⟩,⟨(R Z2986 u60 60),(R (R Z6749 u68 68) u82 82),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u15 Z320 15),Z4332,(R Z7571 u104 104),(R u15 Z320 15)⟩,⟨Z1369,(R Z5115 u78 78),Z1369,Z1369⟩,⟨(R u48 Z2255 48),(R Z6016 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3215,(R Z6857 u68 68),Z3215,Z3215⟩⟩,⟨⟨Z579,(R Z4652 u106 106),(R Z7797 u104 104),Z579⟩,⟨(R u88 Z1652 88),(R Z5480 u38 38),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2525 113),(R Z6220 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,Z7026,Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4839,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1843,Z5611,Z1843,Z1843⟩,⟨(R Z2775 u22 22),Z6580,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3654,(R Z7160 u116 116),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4046,Z7305,(R u65 Z127 65)⟩,⟨Z1264,(R Z5004 u76 76),Z1264,Z1264⟩,⟨Z2137,(R Z5802 u38 38),Z2137,Z2137⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6769 u68 68),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4426,(R Z7645 u104 104),(R Z377 u24 24)⟩,⟨(R u20 Z1402 20),(R (R Z5141 u78 78) u106 106),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2328,Z6084,Z2328,Z2328⟩,⟨(R u127 Z3248 127),(R (R Z6875 u68 68) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4742 u38 38) u76 76),(R (R Z7827 u104 104) u116 116),(R u79 Z657 79)⟩,⟨Z1750,(R Z5523 u38 38),Z1750,Z1750⟩,⟨Z2541,(R Z6284 u116 116),Z2541,Z2541⟩,⟨Z3491,(R Z7048 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z969,Z4863,Z969,Z969⟩,⟨Z1900,Z5660,Z1900,Z1900⟩,⟨(R u86 Z2797 86),(R Z6636 u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3722,(R Z7184 u82 82),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4112 u76 76),(R Z7359 u116 116),(R u1 Z201 1)⟩,⟨Z1292,(R (R Z5026 u38 38) u76 76),Z1292,Z1292⟩,⟨Z2153,(R Z5842 u106 106),Z2153,Z2153⟩,⟨(R u124 (R Z3119 u116 116) 124),(R Z6806 u68 68),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4517 u38 38),(R Z7734 u104 104),(R u65 Z447 65)⟩,⟨Z1493,(R (R Z5162 u38 38) u78 78),Z1493,Z1493⟩,⟨Z2354,(R Z6144 u104 104),Z2354,Z2354⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z6901 u82 82),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4762 u78 78),(R Z7850 u116 116),(R u15 Z736 15)⟩,⟨Z1798,Z5545,Z1798,Z1798⟩,⟨(R u49 Z2597 49),Z6420,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3543,Z7081,Z3543,Z3543⟩⟩,⟨⟨(R Z1045 u22 22),Z4897,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1968,(R Z5710 u106 106),Z1968,Z1968⟩,⟨(R u127 Z2850 127),(R Z6692 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3769,(R Z7228 u82 82),Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3848,(R (R Z7269 u82 82) u116 116),(R u65 Z25 65)⟩,⟨(R u88 Z1158 88),(R Z4958 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2028 u104 104),Z5751,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2940 113),(R Z6733 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4178 u78 78),(R Z7450 u116 116),(R u86 Z276 86)⟩,⟨Z1330,(R (R Z5095 u78 78) u106 106),Z1330,Z1330⟩,⟨Z2237,(R Z5984 u68 68),Z2237,Z2237⟩,⟨(R u30 Z3186 30),(R Z6843 u68 68),(R u30 Z3186 30),(R u30 Z3186 30)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4566,(R Z7763 u116 116),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5442,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 (R Z2475 u47 47) 48),(R Z6198 u82 82),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3352,(R Z6975 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z761 15),(R Z4819 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1827,(R Z5589 u38 38),Z1827,Z1827⟩,⟨(R u113 Z2732 113),Z6536,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3619,Z7144,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3990,(R (R Z7287 u82 82) u116 116),(R u1 Z43 1)⟩,⟨(R u88 Z1228 88),(R (R Z4982 u38 38) u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2096,Z5776,Z2096,Z2096⟩,⟨Z2990,(R (R Z6755 u68 68) u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z340 79),Z4372,(R Z7602 u116 116),(R u79 Z340 79)⟩,⟨Z1376,(R Z5124 u78 78),Z1376,Z1376⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6024 u68 68),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R Z3225 u94 94),(R (R Z6863 u68 68) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z586,(R Z4672 u106 106),(R Z7801 u104 104),Z586⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5489 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2529 113),(R Z6228 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3434,Z7033,Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4848,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z5625 u106 106),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6592 u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3665,Z7166,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4062 u76 76),(R Z7325 u104 104),(R Z139 u68 68)⟩,⟨Z1273,(R Z5009 u76 76),Z1273,Z1273⟩,⟨Z2141,(R Z5810 u38 38),Z2141,Z2141⟩,⟨(R u127 Z3057 127),(R Z6774 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4448,(R Z7657 u116 116),(R u88 Z393 88)⟩,⟨(R u20 Z1411 20),(R Z5147 u78 78),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2338,Z6100,Z2338,Z2338⟩,⟨(R u127 Z3252 127),(R Z6880 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4746 u76 76),(R (R Z7831 u104 104) u116 116),(R Z669 u78 78)⟩,⟨(R Z1759 u106 106),Z5531,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2545 49),Z6310,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3508,(R Z7052 u82 82),Z3508,Z3508⟩⟩,⟨⟨(R u20 Z978 20),(R (R Z4869 u38 38) u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1918,Z5669,Z1918,Z1918⟩,⟨Z2806,(R Z6652 u104 104),Z2806,Z2806⟩,⟨Z3739,(R Z7190 u82 82),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4134 u78 78),Z7375,(R u65 Z226 65)⟩,⟨Z1296,(R Z5033 u76 76),Z1296,Z1296⟩,⟨Z2158,Z5861,Z2158,Z2158⟩,⟨Z3124,(R Z6813 u68 68),Z3124,Z3124⟩⟩,⟨⟨Z455,Z4522,Z7739,Z455⟩,⟨(R Z1497 u94 94),(R Z5171 u78 78),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u48 Z2361 48),(R Z6158 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z6910 u82 82) u104 104),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4799,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,(R (R Z5552 u38 38) u106 106),Z1808,Z1808⟩,⟨(R u113 Z2633 113),Z6436,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3560,Z7102,Z3560,Z3560⟩⟩,⟨⟨(R u86 Z1052 86),(R (R Z4908 u76 76) u78 78),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z1972 u104 104),(R Z5717 u38 38),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2860,(R Z6704 u116 116),Z2860,Z2860⟩,⟨Z3810,(R (R Z7235 u82 82) u116 116),Z3810,Z3810⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33664 ok33664)
