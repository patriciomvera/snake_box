import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s20134 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 909817291058266148) (lf 57349) (lf 57349)) (node (lf 133603213631667) (lf 7969795161945964691476) (lf 133603213631667) (lf 133603213631667)) (lf 9224371956933029609626) (lf 3277117)) (node (node (lf 3154255887) (lf 1004423677276291154) (lf 3154255887) (lf 3154255887)) (node (lf 4362543157) (lf 90167201726500) (lf 4362543157) (lf 4362543157)) (lf 8255266859) (lf 112159850332176)) (node (node (lf 10330573015638220111880) (lf 9002812823478508863496) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 14430036103) (lf 972878680487854136) (lf 14430036103) (lf 14430036103)) (lf 16712130803) (lf 117661435084876)) (node (node (lf 6778429477) (lf 1098976173398310924) (lf 6778429477) (lf 6778429477)) (lf 7583948817) (lf 2056439) (lf 136353804124246))) (node (node (node (lf 73733) (lf 1004418176765280294) (lf 73733) (lf 73733)) (node (lf 64324987412501) (lf 1098959680723976212) (lf 64324987412501) (lf 64324987412501)) (lf 778327) (lf 3162439)) (node (node (lf 18143082815497) (lf 7248609375) (lf 18143082815497) (lf 18143082815497)) (node (lf 1531963) (lf 90167202086948) (lf 1531963) (lf 1531963)) (lf 16175194319) (lf 105563585773596)) (node (node (lf 14698373275) (lf 1098953083654209544) (lf 14698373275) (lf 14698373275)) (node (lf 12175328519691929477130) (lf 972878681830260792) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 113643749955257345633878072) (lf 138555109113976)) (node (node (lf 2617548809) (lf 108858631045132) (lf 2617548809) (lf 2617548809)) (lf 5973368853) (lf 8657969217) (lf 1004421473286946824))) (node (node (node (lf 10134560903) (lf 1098983324385181746) (lf 10134560903) (lf 10134560903)) (node (lf 134702322573461) (lf 1098959680724336660) (lf 134702322573461) (lf 134702322573461)) (lf 1876069) (lf 3178857)) (node (node (lf 14161207443) (lf 6124985639985762959368) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311925) (lf 91266713354278) (lf 68723839311925) (lf 68723839311925)) (lf 16577896691) (lf 119857237147676)) (node (node (lf 120957017759892) (lf 765693303332175884) (lf 120957017759892) (lf 120957017759892)) (node (lf 7315497035) (lf 1098999263142838332) (lf 7315497035) (lf 7315497035)) (lf 8255135803) (lf 119858981978166)) (node (node (lf 129204361715851) (lf 134148204068876) (lf 129204361715851) (lf 129204361715851)) (lf 103367511432038939215052822) (lf 3195149) (lf 122609640030220))) (node (node (node (lf 1006739467) (lf 1004418178912763974) (lf 1006739467) (lf 1006739467)) (node (lf 101717107859607) (lf 7969795170742057713700) (lf 101717107859607) (lf 101717107859607)) (lf 6912794663) (lf 3449251)) (node (node (lf 810733704834072708) (lf 738665112659066888) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 96718788228421268288241696) (lf 93465468174378) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 139104933028083) (lf 112162400469046)) (node (node (lf 1237135) (lf 90166933094412) (lf 1237135) (lf 1237135)) (node (lf 1679562) (lf 1098997064119681112) (lf 1679562) (lf 1679562)) (lf 139105067245789) (lf 8043744298613848326220)) (node (node (lf 12953444497) (lf 747678906030800916) (lf 12953444497) (lf 12953444497)) (lf 729175) (lf 3227941) (lf 1004411578487455764)))) (node (node (node (node (lf 1161938600137375748) (lf 1004423674189283364) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1089971177462849682) (lf 828743699323617300) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 6241869853) (lf 3375425)) (node (node (lf 9731956871) (lf 122609640243282) (lf 9731956871) (lf 9731956871)) (node (lf 532537) (lf 891802893152731172) (lf 532537) (lf 532537)) (lf 16846250155) (lf 98965710602256)) (node (node (lf 10330573028833030733832) (lf 7748461248061741924360) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 1769670) (lf 1098979471933276216) (lf 1769670) (lf 1769670)) (lf 16577880279) (lf 136353133035596)) (node (node (lf 15302172804) (lf 972878680487821324) (lf 15302172804) (lf 15302172804)) (lf 1513271052682756112) (lf 2023663) (lf 136354072559706))) (node (node (node (lf 2483200005) (lf 1098983323579875366) (lf 2483200005) (lf 2483200005)) (node (lf 31339638464533) (lf 9002920916466635718676) (lf 31339638464533) (lf 31339638464533)) (lf 1827023) (lf 3195211)) (node (node (lf 87970662170760) (lf 134153237332076) (lf 87970662170760) (lf 87970662170760)) (node (lf 138001260109979) (lf 765703203097755686) (lf 138001260109979) (lf 138001260109979)) (lf 16040911055) (lf 136349911810076)) (node (node (lf 33537319477261) (lf 9002956938666584981512) (lf 33537319477261) (lf 33537319477261)) (node (lf 129207314784459) (lf 101162318364728) (lf 129207314784459) (lf 129207314784459)) (lf 141303956283609) (lf 7527136372163099492404)) (node (node (lf 7046750217) (lf 111057922768908) (lf 7046750217) (lf 7046750217)) (lf 679957) (lf 17249018097) (lf 1098953083654496264))) (node (node (node (lf 13355835527) (lf 1004413779926663224) (lf 13355835527) (lf 13355835527)) (node (lf 134702322458773) (lf 747687702123823140) (lf 134702322458773) (lf 134702322458773)) (lf 7047258149) (lf 3178861)) (node (node (lf 7748434236364146507923) (lf 7748299118475156291592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11658900736126696718364) (lf 972868785957175334) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 16577880275) (lf 112161863598126)) (node (node (lf 188431) (lf 909808493555515404) (lf 188431) (lf 188431)) (node (lf 5167996941) (lf 972888577434910794) (lf 5167996941) (lf 5167996941)) (lf 16980598971) (lf 112162668904506)) (node (node (lf 128655344099466) (lf 6567779561946705330196) (lf 128655344099466) (lf 128655344099466)) (lf 135804250415303) (lf 3375385) (lf 14966128652))) (node (node (node (lf 13624270987) (lf 108858899685446) (lf 13624270987) (lf 13624270987)) (node (lf 135801968418983) (lf 7305739405685070168100) (lf 135801968418983) (lf 135801968418983)) (lf 16577781927) (lf 3187075)) (node (node (lf 712727) (lf 6789149491433807593480) (lf 712727) (lf 712727)) (node (lf 17248559289) (lf 7969822200036403380274) (lf 17248559289) (lf 17248559289)) (lf 139104933028021) (lf 136351656640566)) (node (node (lf 8191210140627507527822) (lf 91263491948556) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 1695823) (lf 140754468946140) (lf 8855419052257054507084)) (node (node (lf 12886327440) (lf 747678909252026388) (lf 12886327440) (lf 12886327440)) (lf 16644776150) (lf 3457321) (lf 1004423673115541524)))) (node (node (node (node (lf 1138823) (lf 122606553235492) (lf 1138823) (lf 1138823)) (node (lf 33538930286643) (lf 828743702276407316) (lf 33538930286643) (lf 33538930286643)) (lf 139103053766813) (lf 3522881)) (node (node (lf 13892706443) (lf 122610042863704) (lf 13892706443) (lf 13892706443)) (node (lf 136901614297269) (lf 7969939285930133831716) (lf 136901614297269) (lf 136901614297269)) (lf 13429788193594314408012) (lf 113259361976336)) (node (node (lf 10537361555) (lf 828737105475076104) (lf 10537361555) (lf 10537361555)) (node (lf 14497136776) (lf 7969903268128231079992) (lf 14497136776) (lf 14497136776)) (lf 16577650871) (lf 136353804124246)) (node (node (lf 3691372583) (lf 1098979471933243404) (lf 3691372583) (lf 3691372583)) (lf 133605361377491) (lf 1958079) (lf 12818645087))) (node (node (node (lf 11074084997) (lf 1004403883382341674) (lf 11074084997) (lf 11074084997)) (node (lf 64325524299813) (lf 9002956945263654748180) (lf 64325524299813) (lf 64325524299813)) (lf 1594336947366314084) (lf 3359063)) (node (node (lf 3422740499) (lf 738665108095467528) (lf 3422740499) (lf 3422740499)) (node (lf 1126004372998078618) (lf 7453313359374526644262) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1974385) (lf 8855247889082935050268)) (node (node (lf 51131384569869) (lf 9002983960264349253640) (lf 51131384569869) (lf 51131384569869)) (node (lf 129207314768011) (lf 990902974870536252) (lf 129207314768011) (lf 129207314768011)) (lf 1153058410315284696) (lf 113261777895476)) (node (node (lf 7046897673) (lf 1098993765584617484) (lf 7046897673) (lf 7046897673)) (lf 958553) (lf 3162371) (lf 122606552645644))) (node (node (node (lf 7305658333200028598407) (lf 105015709335608) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1098977826827436180) (lf 8117315080136474017828) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 958565) (lf 3309933)) (node (node (lf 434197) (lf 9002677715489687502856) (lf 434197) (lf 434197)) (node (lf 516143) (lf 91266713714726) (lf 516143) (lf 516143)) (lf 16309182643) (lf 102266661453876)) (node (node (lf 1319063) (lf 81371108376588) (lf 1319063) (lf 1319063)) (node (lf 893005) (lf 990907373722501202) (lf 893005) (lf 893005)) (lf 70926889558125) (lf 112163071557696)) (node (node (lf 11745452199) (lf 7748371182666264117268) (lf 11745452199) (lf 11745452199)) (lf 118211661586583) (lf 3375389) (lf 134155384815628))) (node (node (node (lf 909820593553129611) (lf 1004421477716131914) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 9076653869361651925142) (lf 828752498369429540) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8121098345) (lf 3539325)) (node (node (lf 12282159239) (lf 747672311913824264) (lf 12282159239) (lf 12282159239)) (node (lf 1468229559387799623) (lf 97863783120946) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 9298276040563618513076) (lf 131953878499386)) (node (node (lf 270353) (lf 972868784883023884) (lf 270353) (lf 270353)) (lf 131405532717199) (lf 1056863) (lf 117661569302606)) (node (node (lf 131954281660560) (lf 765693304540315668) (lf 131954281660560) (lf 131954281660560)) (lf 138003542139091) (lf 3359023) (lf 122605479493652)))) (node (node (node (node (lf 1089541) (lf 1004403883113906214) (lf 1089541) (lf 1089541)) (node (lf 33538661834773) (lf 945837291111677972) (lf 33538661834773) (lf 33538661834773)) (lf 138553297944732) (lf 3227973)) (node (node (lf 7600842263877932630150) (lf 120953259155548) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1116998273120780468) (lf 972867686445547556) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 7584210991) (lf 136349106503696)) (node (node (lf 12550627475) (lf 945830694041911304) (lf 12550627475) (lf 12550627475)) (node (lf 58829979623499) (lf 945857083797553208) (lf 58829979623499) (lf 58829979623499)) (lf 66528306077785) (lf 2031736)) (node (node (lf 126456052433063) (lf 6979813388) (lf 126456052433063) (lf 126456052433063)) (lf 133055538421906) (lf 8658067569) (lf 1004393985495842824))) (node (node (node (lf 2617319431) (lf 122606955888682) (lf 2617319431) (lf 2617319431)) (node (lf 101716973740181) (lf 9002983966861419020308) (lf 101716973740181) (lf 101716973740181)) (lf 1925351) (lf 3514795)) (node (node (lf 10403094675) (lf 972852292208394248) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311931) (lf 9002839861568947552294) (lf 68723839311931) (lf 68723839311931)) (lf 1990771) (lf 105563585773596)) (node (node (lf 121506840682645) (lf 1098953083654569992) (lf 121506840682645) (lf 121506840682645)) (node (lf 1053962173263995018) (lf 118754235842620) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 1153058410180837560) (lf 136351522422836)) (node (node (lf 1342130966160039946) (lf 1098997064119549964) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 761877) (lf 3285391) (lf 122607894986764))) (node (node (node (lf 9731907719) (lf 122609103093820) (lf 9731907719) (lf 9731907719)) (node (lf 93696104730989123407757334) (lf 6789167521225479897124) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16376438948) (lf 3277173)) (node (node (lf 810733704834072708) (lf 738665109706276872) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564847) (lf 828755793951522858) (lf 1564847) (lf 1564847)) (lf 8121131061) (lf 119858847760436)) (node (node (lf 1269911) (lf 90163980304396) (lf 1269911) (lf 1269911)) (node (lf 6241755149) (lf 1098993765584830546) (lf 6241755149) (lf 6241755149)) (lf 68727329366077) (lf 131954281152576)) (node (node (lf 16040452263) (lf 738671709997269012) (lf 16040452263) (lf 16040452263)) (lf 9076798002144061472918) (lf 3408159) (lf 1004396185324437524))) (node (node (node (lf 9887797112474236461066) (lf 122609103372362) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3825655861) (lf 909817289648865316) (lf 3825655861) (lf 3825655861)) (lf 8255283307) (lf 3506559)) (node (node (lf 3825377289) (lf 765686707470549000) (lf 3825377289) (lf 3825377289)) (node (lf 14430101703) (lf 1098976173398753330) (lf 14430101703) (lf 14430101703)) (lf 1135043461982748852) (lf 131954281152576)) (node (node (lf 12953329809) (lf 828755793682972684) (lf 12953329809) (lf 12953329809)) (lf 1071978770998050958) (lf 2105591) (lf 138552290541646)) (node (node (lf 11289920815357093109778) (lf 801722101559345172) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 138003407855819) (lf 3309875) (lf 1004393987374891044))))) (node (node (node (node (node (lf 90117) (lf 1004413778584485924) (lf 90117) (lf 90117)) (node (lf 133602945163411) (lf 801722104512135188) (lf 133602945163411) (lf 133602945163411)) (lf 9224371956382669815962) (lf 3309885)) (node (node (lf 5301739535) (lf 115455701016658) (lf 5301739535) (lf 5301739535)) (node (lf 4362543157) (lf 1098968476816998436) (lf 4362543157) (lf 4362543157)) (lf 16040943819) (lf 117657408552976)) (node (node (lf 10330573028833030750228) (lf 828737102253850632) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 118211393151111) (lf 990893079265771576) (lf 118211393151111) (lf 118211393151111)) (lf 16712130791) (lf 119860458373196)) (node (node (lf 1315106070263537668) (lf 101159096745996) (lf 1315106070263537668) (lf 1315106070263537668)) (lf 7583932433) (lf 2056431) (lf 138552827412566))) (node (node (node (lf 1409392645) (lf 1004421475300212774) (lf 1409392645) (lf 1409392645)) (node (lf 33538930286629) (lf 891794097328144404) (lf 33538930286629) (lf 33538930286629)) (lf 778319) (lf 3211591)) (node (node (lf 1140957193) (lf 14966161512) (lf 1140957193) (lf 1140957193)) (node (lf 33539064487979) (lf 1098968476817358884) (lf 33539064487979) (lf 33539064487979)) (lf 16175194287) (lf 112160655638556)) (node (node (lf 8043618171440365453450) (lf 9002920909869565952008) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 120410416455883) (lf 9002983986652628320312) (lf 120410416455883) (lf 120410416455883)) (lf 136905775554777) (lf 119858445107246)) (node (node (lf 7046750245) (lf 972888576092618764) (lf 7046750245) (lf 7046750245)) (lf 761939) (lf 17249050873) (lf 1004423672310235144))) (node (node (node (lf 11208302727) (lf 1099000916571226162) (lf 11208302727) (lf 11208302727)) (node (lf 101716973625493) (lf 1098959680724369428) (lf 101716973625493) (lf 101716973625493)) (lf 7315726437) (lf 3211625)) (node (node (lf 12013756563) (lf 6567707497755597504520) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311901) (lf 1098969576328626214) (lf 68723839311901) (lf 68723839311901)) (lf 16846332147) (lf 131951865233436)) (node (node (lf 270359) (lf 801722100888010764) (lf 270359) (lf 270359)) (node (lf 5167996941) (lf 7248609340) (lf 5167996941) (lf 5167996941)) (lf 16980599027) (lf 131953610063926)) (node (node (lf 102266259726474) (lf 134148204101644) (lf 102266259726474) (lf 102266259726474)) (lf 119311441748167) (lf 3244301) (lf 118753631862796))) (node (node (node (lf 2885787659) (lf 1004421477447696454) (lf 2885787659) (lf 2885787659)) (node (lf 135802102669479) (lf 801730900605157412) (lf 135802102669479) (lf 135802102669479)) (lf 16040911047) (lf 3473785)) (node (node (lf 98966516703364) (lf 738665112927502344) (lf 98966516703364) (lf 98966516703364)) (node (lf 11806492703664705601568) (lf 1098971775351881770) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 136905641320629) (lf 117659958689846)) (node (node (lf 1826967) (lf 90167201529868) (lf 1826967) (lf 1826967)) (node (lf 14765629642) (lf 1098997064119713880) (lf 14765629642) (lf 14765629642)) (lf 141304224719069) (lf 117661435084876)) (node (node (lf 16174817455) (lf 7748380189865518874644) (lf 16174817455) (lf 16174817455)) (lf 8120901719) (lf 3260709) (lf 1004413777510744084)))) (node (node (node (node (lf 1106053) (lf 105014367158308) (lf 1106053) (lf 1106053)) (node (lf 1089973376486105234) (lf 7453313349478921994260) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 8389369885) (lf 3408193)) (node (node (lf 11745239183) (lf 1099000918718709842) (lf 11745239183) (lf 11745239183)) (node (lf 8120705081) (lf 891802893421166628) (lf 8120705081) (lf 8120705081)) (lf 15772246187) (lf 100065222246416)) (node (node (lf 1269787) (lf 7969822176946659196936) (lf 1269787) (lf 1269787)) (node (lf 14497136776) (lf 7969885253729721565240) (lf 14497136776) (lf 14497136776)) (lf 16577880247) (lf 138552156323916)) (node (node (lf 125356406513796) (lf 990893079265738764) (lf 125356406513796) (lf 125356406513796)) (lf 184725470281744) (lf 2023647) (lf 138553095848026))) (node (node (node (lf 172037) (lf 1099000915765919782) (lf 172037) (lf 172037)) (node (lf 64325255864357) (lf 7969939277134040809492) (lf 64325255864357) (lf 64325255864357)) (lf 876645) (lf 3178833)) (node (node (lf 1204243) (lf 134148204101727) (lf 1204243) (lf 1204243)) (node (lf 138001260044443) (lf 801731997163995174) (lf 138001260044443) (lf 138001260044443)) (lf 16040911023) (lf 138548935098396)) (node (node (lf 33537050976269) (lf 8117540244724680163336) (lf 33537050976269) (lf 33537050976269)) (node (lf 120410282221707) (lf 1098979471933636664) (lf 120410282221707) (lf 120410282221707)) (lf 141303956283577) (lf 105565196386356)) (node (node (lf 3825508361) (lf 1098989367538040844) (lf 3825508361) (lf 3825508361)) (lf 7852417045) (lf 17249018049) (lf 1099000913752653832))) (node (node (node (lf 11208417415) (lf 1004418177973239864) (lf 11208417415) (lf 11208417415)) (node (lf 828761849185206420) (lf 7305658340891777351716) (lf 828761849185206420) (lf 828761849185206420)) (lf 7852630117) (lf 3195245)) (node (node (lf 1220629) (lf 7969660047360073564168) (lf 1220629) (lf 1220629)) (node (lf 532543) (lf 972868786225610790) (lf 532543) (lf 532543)) (lf 16577880243) (lf 1425454)) (node (node (lf 778263) (lf 945837291111350284) (lf 778263) (lf 778263)) (node (lf 51132458688525) (lf 990902975944425546) (lf 51132458688525) (lf 51132458688525)) (lf 16846250171) (lf 117660227125306)) (node (node (lf 1053944579064422538) (lf 6789140490831622602772) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 119311441649815) (lf 3408153) (lf 7248535564))) (node (node (node (lf 11476885643) (lf 122608834936902) (lf 11476885643) (lf 11476885643)) (node (lf 135801968320663) (lf 7453313358275015016484) (lf 135801968320663) (lf 135801968320663)) (lf 15503777959) (lf 3219847)) (node (node (lf 5838921751) (lf 747672308961034248) (lf 5838921751) (lf 5838921751)) (node (lf 1153027620231119008) (lf 9002839868166017318962) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 136905641205941) (lf 138550679928886)) (node (node (lf 270365) (lf 891803990382395404) (lf 270365) (lf 270365)) (lf 5302214727) (lf 139105000128732) (lf 131955086458956)) (node (node (lf 16107700398) (lf 9002758786880050085908) (lf 16107700398) (lf 16107700398)) (lf 1794139) (lf 3506473) (lf 81370840555540)))) (node (node (node (node (lf 1204359) (lf 1099000915631702052) (lf 1204359) (lf 1204359)) (node (lf 31339638579237) (lf 828743702544842772) (lf 31339638579237) (lf 31339638579237)) (lf 139103053652125) (lf 3547567)) (node (node (lf 11745222791) (lf 118754504335448) (lf 11745222791) (lf 11745222791)) (node (lf 136902151184567) (lf 8117513238520078680100) (lf 136902151184567) (lf 136902151184567)) (lf 13429788191944845590604) (lf 117657408552976)) (node (node (lf 10537361547) (lf 9002839845076273135624) (lf 10537361547) (lf 10537361547)) (node (lf 1769608) (lf 909828286778523704) (lf 1769608) (lf 1769608)) (lf 9150697582724241866934) (lf 1785946)) (node (node (lf 100617059360903) (lf 108856349261836) (lf 100617059360903) (lf 100617059360903)) (lf 133055538446547) (lf 9445859000902036996286) (lf 74773166129160))) (node (node (node (lf 11074183301) (lf 122606955495466) (lf 11074183301) (lf 11074183301)) (node (lf 64325524299797) (lf 8117540251321749930004) (lf 64325524299797) (lf 64325524299797)) (lf 1892581) (lf 3424599)) (node (node (lf 3422773267) (lf 747672307484426248) (lf 3422773267) (lf 3422773267)) (node (lf 1126004372998013082) (lf 7969822193439333613606) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7584194665) (lf 7527109337371195686940)) (node (node (lf 85837127663781805736280084) (lf 990866691792273416) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1053962173398221003) (lf 115455969345596) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 1153058410315284664) (lf 117659824472116)) (node (node (lf 1333096278577676296) (lf 990910671452045324) (lf 1333096278577676296) (lf 1333096278577676296)) (lf 729109) (lf 3187075) (lf 105014500835340))) (node (node (node (lf 1122313) (lf 122607895380024) (lf 1122313) (lf 1122313)) (node (lf 1098979476296204436) (lf 747687705076613156) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 7852564517) (lf 3342701)) (node (node (lf 3557007381) (lf 6125057697579801018376) (lf 3557007381) (lf 3557007381)) (node (lf 1581247) (lf 1098969576328986662) (lf 1581247) (lf 1581247)) (lf 9224480056519836713138) (lf 105565196386356)) (node (node (lf 1319055) (lf 1098959680723648524) (lf 1319055) (lf 1319055)) (node (lf 630797) (lf 9003002015344788996178) (lf 630797) (lf 630797)) (lf 70926889558077) (lf 9150503900445091135552)) (node (node (lf 11745452175) (lf 7969732111551181389844) (lf 11745452175) (lf 11745452175)) (lf 9076798002144061571270) (lf 3391773) (lf 1004392886789505044))) (node (node (node (lf 9887580933094851559428) (lf 1004423676739420234) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651826838) (lf 828752498637864996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 13282196226605860044900) (lf 3359103)) (node (node (lf 14429642887) (lf 747672312182259720) (lf 14429642887) (lf 14429642887)) (node (lf 1468220762757849094) (lf 1098976173398392882) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 1135043461982863540) (lf 136351925076026)) (node (node (lf 532513) (lf 91266444738572) (lf 532513) (lf 532513)) (lf 131405532684431) (lf 974943) (lf 119860592590926)) (node (node (lf 16107700368) (lf 765693307493105684) (lf 16107700368) (lf 16107700368)) (lf 121510733439131) (lf 3457327) (lf 1098983322371915796)))) (node (node (node (node (lf 872488965) (lf 105014501015590) (lf 872488965) (lf 872488965)) (node (lf 64325524299827) (lf 972858889278554132) (lf 64325524299827) (lf 64325524299827)) (lf 138553297830044) (lf 3260741)) (node (node (lf 1187857) (lf 120953527591004) (lf 1187857) (lf 1187857)) (node (lf 136351858475188) (lf 972867686713983012) (lf 136351858475188) (lf 136351858475188)) (lf 7449731119) (lf 98966515908636)) (node (node (lf 14698111123) (lf 990866690986704904) (lf 14698111123) (lf 14698111123)) (node (lf 12175328519692063703115) (lf 945857084065988664) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 66528306077753) (lf 2064508)) (node (node (lf 126455515504774) (lf 7248248844) (lf 126455515504774) (lf 126455515504774)) (lf 1089990970954113170) (lf 8658067521) (lf 1004403881100640264))) (node (node (node (lf 4764803079) (lf 1099000916034355242) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025331) (lf 990873288862040084) (lf 134702591025331) (lf 134702591025331)) (lf 1990887) (lf 3162467)) (node (node (lf 12013707411) (lf 74773770108936) (lf 12013707411) (lf 12013707411)) (node (lf 33539064504349) (lf 891803990382575654) (lf 33539064504349) (lf 33539064504349)) (lf 7852679251) (lf 112160655638556)) (node (node (lf 87971467575444) (lf 1098953083654602760) (lf 87971467575444) (lf 87971467575444)) (node (lf 1053962173398212746) (lf 118754504278076) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 2056315) (lf 9150449851752004452406)) (node (node (lf 1342130966965346314) (lf 120953527566348) (lf 1342130966965346314) (lf 1342130966965346314)) (lf 958485) (lf 3318163) (lf 108858027065356))) (node (node (node (lf 9731907717) (lf 14966128700) (lf 9731907717) (lf 9731907717)) (node (lf 101717107957927) (lf 765702100633337892) (lf 101717107957927) (lf 101717107957927)) (lf 1892455) (lf 3252619)) (node (node (lf 85771907383428) (lf 7453223270889304653832) (lf 85771907383428) (lf 85771907383428)) (node (lf 1581121) (lf 7969822195638356869162) (lf 1581121) (lf 1581121)) (lf 8389566565) (lf 1474612)) (node (node (lf 1269903) (lf 891802890870751244) (lf 1269903) (lf 1269903)) (node (lf 7315496973) (lf 990910672525819992) (lf 7315496973) (lf 7315496973)) (lf 68727329235005) (lf 138551351017536)) (node (node (lf 16040452239) (lf 9002749779680795328532) (lf 16040452239) (lf 16040452239)) (lf 9076798001593970114710) (lf 3440927) (lf 81368088805396))) (node (node (node (lf 9887797112474035109892) (lf 1099000918181838922) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 66524816023607) (lf 972867685371576356) (lf 66524816023607) (lf 66524816023607)) (lf 7315742795) (lf 6641530507245635469328)) (node (node (lf 5972860937) (lf 7969759126551875895304) (lf 5972860937) (lf 5972860937)) (node (lf 15503843527) (lf 1098976173398786098) (lf 15503843527) (lf 15503843527)) (lf 8121147479) (lf 136352327729216)) (node (node (lf 105563922071696) (lf 93462515236876) (lf 105563922071696) (lf 105563922071696)) (lf 1071978770998018190) (lf 2105583) (lf 9298239990318203011150)) (node (node (lf 102816619602099) (lf 7305712375291212873748) (lf 102816619602099) (lf 102816619602099)) (lf 120410684874907) (lf 3359031) (lf 1004396186398179364))))) (node (node (node (node (node (lf 155653) (lf 1004418176631062564) (lf 155653) (lf 155653)) (node (lf 837769598330101906) (lf 801722104780570644) (lf 837769598330101906) (lf 837769598330101906)) (lf 1810525) (lf 3326269)) (node (node (lf 5301985295) (lf 122609640210514) (lf 5301985295) (lf 5301985295)) (node (lf 466997) (lf 7453376408669798318116) (lf 466997) (lf 466997)) (lf 16040943787) (lf 1179664)) (node (node (lf 10330573028832359645192) (lf 7305739390291907379208) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 1035945575865442438) (lf 101162049568824) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16712130775) (lf 1671244)) (node (node (lf 12080947332) (lf 891813885987192844) (lf 12080947332) (lf 12080947332)) (lf 184725470298188) (lf 2056415) (lf 9150666042126304673878))) (node (node (node (lf 2483134469) (lf 105014501376038) (lf 2483134469) (lf 2483134469)) (node (lf 33538930286613) (lf 909808495569223700) (lf 33538930286613) (lf 33538930286613)) (lf 1827035) (lf 3227975)) (node (node (lf 9731956873) (lf 134148204068959) (lf 9731956873) (lf 9731956873)) (node (lf 102816351084699) (lf 6789167522324991524902) (lf 102816351084699) (lf 102816351084699)) (lf 16040943823) (lf 1277980)) (node (node (lf 1286173) (lf 7969939270536971042824) (lf 1286173) (lf 1286173)) (node (lf 129206509478091) (lf 990893080339775544) (lf 129206509478091) (lf 129206509478091)) (lf 136905775554745) (lf 7527109350565335220276)) (node (node (lf 3825524745) (lf 990902974870536204) (lf 3825524745) (lf 3825524745)) (lf 6241804309) (lf 17249050865) (lf 74773770788872))) (node (node (node (lf 13355786375) (lf 1004411580903374904) (lf 13355786375) (lf 13355786375)) (node (lf 134702591025317) (lf 6272640672762163413028) (lf 134702591025317) (lf 134702591025317)) (lf 7852597349) (lf 3228009)) (node (node (lf 14161240211) (lf 6789068426640514777096) (lf 14161240211) (lf 14161240211)) (node (lf 68723570810909) (lf 945847188192903206) (lf 68723570810909) (lf 68723570810909)) (lf 16443662547) (lf 138548935098396)) (node (node (lf 778273) (lf 828743699054886924) (lf 778273) (lf 778273)) (node (lf 6241755211) (lf 134148204068924) (lf 6241755211) (lf 6241755211)) (lf 16980599019) (lf 7527136375461634375738)) (node (node (lf 128655344124075) (lf 6125057704176870785044) (lf 128655344124075) (lf 128655344124075)) (lf 135804250415315) (lf 3293453) (lf 122610311200780))) (node (node (node (lf 5033271307) (lf 990900776048754758) (lf 5033271307) (lf 5033271307)) (node (lf 135802102669463) (lf 9002812838871671652388) (lf 135802102669463) (lf 135802102669463)) (lf 16040911015) (lf 3506553)) (node (node (lf 1237015) (lf 9002749773083725561864) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705568800) (lf 1098971775352274986) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 139104664576181) (lf 1490998)) (node (node (lf 1564815) (lf 1098968476816801804) (lf 1564815) (lf 1564815)) (node (lf 14765629642) (lf 134148204101736) (lf 14765629642) (lf 14765629642)) (lf 140754468946164) (lf 8855401037858544992332)) (node (node (lf 16174669969) (lf 7969741118750436147220) (lf 16174669969) (lf 16174669969)) (lf 991321) (lf 3309861) (lf 1004421474092253204)))) (node (node (node (node (lf 1138821) (lf 90166933577764) (lf 1138821) (lf 1138821)) (node (lf 1089973376620322962) (lf 7748461254658811691028) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 139103053766861) (lf 3440961)) (node (node (lf 13892722831) (lf 990910671653404760) (lf 13892722831) (lf 13892722831)) (node (lf 991289) (lf 7969903257133114802212) (lf 991289) (lf 991289)) (lf 1126030764498567338) (lf 105562780467216)) (node (node (lf 3959660571) (lf 8117396129536604045320) (lf 3959660571) (lf 3959660571)) (node (lf 1622152) (lf 891813888269008952) (lf 1622152) (lf 1622152)) (lf 16577781975) (lf 1687630)) (node (node (lf 125356406513796) (lf 101162049536012) (lf 125356406513796) (lf 125356406513796)) (lf 1728595) (lf 2023615) (lf 9150666044325327929434))) (node (node (node (lf 303109) (lf 1004400584847409194) (lf 303109) (lf 303109)) (node (lf 64325255864341) (lf 8117513229723985657876) (lf 64325255864341) (lf 64325255864341)) (lf 876647) (lf 3211601)) (node (node (lf 3422724115) (lf 134155384815724) (lf 3422724115) (lf 3422724115)) (node (lf 855786745484361882) (lf 9002812839971183280166) (lf 855786745484361882) (lf 855786745484361882)) (lf 16040714415) (lf 7527082315773431414812)) (node (node (lf 51129237020685) (lf 972852293282758664) (lf 51129237020685) (lf 51129237020685)) (node (lf 129206375243915) (lf 1098979471933669432) (lf 129206375243915) (lf 129206375243915)) (lf 136905641107641) (lf 112162266251316)) (node (node (lf 7046897701) (lf 972892974139195404) (lf 7046897701) (lf 7046897701)) (lf 761945) (lf 17248952513) (lf 81370235961356))) (node (node (node (lf 13355901063) (lf 972882535221231672) (lf 13355901063) (lf 13355901063)) (node (lf 1098979476296319140) (lf 7453232293481722200100) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 893029) (lf 3244397)) (node (node (lf 3557007381) (lf 666607518621007880) (lf 3557007381) (lf 3557007381)) (node (lf 516155) (lf 9002983976757023670310) (lf 516155) (lf 516155)) (lf 16846315731) (lf 131953073193006)) (node (node (lf 86441664369572614215221262) (lf 972858889278226444) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 59928551710733) (lf 1098989367538319434) (lf 59928551710733) (lf 59928551710733)) (lf 16846119099) (lf 119859250413626)) (node (node (lf 1433647) (lf 738671706776043540) (lf 1433647) (lf 1433647)) (lf 135804250415255) (lf 3424537) (lf 14966161420))) (node (node (node (lf 13624369291) (lf 1099000917913403462) (lf 13624369291) (lf 13624369291)) (node (lf 7010591510958326464662) (lf 7748461263454904713252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1108016365720617126) (lf 3391869)) (node (node (lf 12282159251) (lf 7969741112153366380552) (lf 12282159251) (lf 12282159251)) (node (lf 178127595208708) (lf 972875381952970802) (lf 178127595208708) (lf 178127595208708)) (lf 139104664461493) (lf 112162668904506)) (node (node (lf 2214830097) (lf 909818389160312844) (lf 2214830097) (lf 2214830097)) (lf 131405532717255) (lf 140754468896988) (lf 136353133035596)) (node (node (lf 16107552912) (lf 6567806583544469602324) (lf 16107552912) (lf 16107552912)) (lf 104576584825608357357895706) (lf 3162411) (lf 122605479460884)))) (node (node (node (node (lf 1204363) (lf 860285396503117862) (lf 1204363) (lf 1204363)) (node (lf 64325255864371) (lf 9002839851673342902292) (lf 64325255864371) (lf 64325255864371)) (lf 138553297944780) (lf 3178821)) (node (node (lf 13892706439) (lf 122610042896472) (lf 13892706439) (lf 13892706439)) (node (lf 136902151184565) (lf 945846088681275428) (lf 136902151184565) (lf 136902151184565)) (lf 13429788193594314358860) (lf 119856431841296)) (node (node (lf 12550643867) (lf 891787497708158984) (lf 12550643867) (lf 12550643867)) (node (lf 1663051) (lf 909828287046959160) (lf 1663051) (lf 1663051)) (lf 2039929) (lf 136354072559706)) (node (node (lf 127005875364007) (lf 111055640952844) (lf 127005875364007) (lf 127005875364007)) (lf 119861130453138) (lf 2105473) (lf 122604673400840))) (node (node (node (lf 90169886703749) (lf 1004418177033715754) (lf 90169886703749) (lf 90169886703749)) (node (lf 64324987297813) (lf 972858890352525332) (lf 64324987297813) (lf 64324987297813)) (lf 1925349) (lf 3359067)) (node (node (lf 5570453523) (lf 828737101985054728) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026805) (lf 828753597881057318) (lf 35738222026805) (lf 35738222026805)) (lf 8657969261) (lf 102265050841116)) (node (node (lf 85837127663781805736280076) (lf 9003001974662858768392) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 981897982156300426) (lf 1098993765584617532) (lf 981897982156300426) (lf 981897982156300426)) (lf 1121531563521802424) (lf 119858847760436)) (node (node (lf 1333122668064718856) (lf 118754235842572) (lf 1333122668064718856) (lf 1333122668064718856)) (lf 7852466197) (lf 3219847) (lf 122606686879756))) (node (node (node (lf 1140924423) (lf 105015709368376) (lf 1140924423) (lf 1140924423)) (node (lf 1499191) (lf 747687705345048612) (lf 1499191) (lf 1499191)) (lf 827429) (lf 3285391)) (node (node (lf 99516339626131) (lf 6272631650169745866760) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564859) (lf 801734196187250730) (lf 1564859) (lf 1564859)) (lf 2007157) (lf 112162266251316)) (node (node (lf 1564833) (lf 747687700647411724) (lf 1564833) (lf 1564833)) (node (lf 7315496973) (lf 115455969525842) (lf 7315496973) (lf 7315496973)) (lf 70926889492541) (lf 113262583201856)) (node (node (lf 16040452267) (lf 8117306064141126238228) (lf 16040452267) (lf 16040452267)) (lf 8191327264458147414166) (lf 3490077) (lf 860278798225293332))) (node (node (node (lf 81000833945388945089052676) (lf 111057654505546) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076653868811560468630) (lf 9002839860469435924516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925227) (lf 3383707)) (node (node (lf 14429905047) (lf 9002758780282980319240) (lf 14429905047) (lf 14429905047)) (node (lf 1468229558850871302) (lf 9002920932959310135346) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 1117027414004498612) (lf 112163071557696)) (node (node (lf 10805813393) (lf 91266713174028) (lf 10805813393) (lf 10805813393)) (lf 1071978770998051014) (lf 115457138689183988937637950) (lf 131955220676686)) (node (node (lf 11289920815357227335731) (lf 765693307761541140) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 138003542139083) (lf 3162419) (lf 1099000914557960212)))) (node (node (node (node (lf 1409359877) (lf 1004411579695415334) (lf 1409359877) (lf 1409359877)) (node (lf 29140480991253) (lf 81370840268820) (lf 29140480991253) (lf 29140480991253)) (lf 1826911) (lf 3293509)) (node (node (lf 9346855575561) (lf 122610311331932) (lf 9346855575561) (lf 9346855575561)) (node (lf 136352328261814) (lf 9002983975657512042532) (lf 136352328261814) (lf 136352328261814)) (lf 16175194347) (lf 100066027552796)) (node (node (lf 12550627467) (lf 74773770502152) (lf 12550627467) (lf 12550627467)) (node (lf 12175256455500821782538) (lf 9002956965054864048184) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 113643749955258445950812216) (lf 136355548954736)) (node (node (lf 126456052375686) (lf 134148203708428) (lf 126456052375686) (lf 126456052375686)) (lf 729171) (lf 8658034801) (lf 1004411577682149384))) (node (node (node (lf 4765048839) (lf 1004413779524010034) (lf 4765048839) (lf 4765048839)) (node (lf 99517816152213) (lf 9003001981259928535060) (lf 99517816152213) (lf 99517816152213)) (lf 1990891) (lf 3195235)) (node (node (lf 14161191059) (lf 1098953083653816328) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860061) (lf 972868784883204134) (lf 68723570860061) (lf 68723570860061)) (lf 7852679219) (lf 113260167282716)) (node (node (lf 120957017759898) (lf 738671705165299724) (lf 120957017759898) (lf 120957017759898)) (node (lf 1679437) (lf 1098997064119550012) (lf 1679437) (lf 1679437)) (lf 8389615707) (lf 112162400469046)) (node (node (lf 102816082649227) (lf 1098999263142838284) (lf 102816082649227) (lf 102816082649227)) (lf 1761367) (lf 3326211) (lf 122608834625548))) (node (node (node (lf 79174032212100) (lf 12818677820) (lf 79174032212100) (lf 79174032212100)) (node (lf 101717107957911) (lf 765702103586127908) (lf 101717107957911) (lf 101717107957911)) (lf 7047274567) (lf 3375481)) (node (node (lf 98966516703378) (lf 7969732104954111623176) (lf 98966516703378) (lf 98966516703378)) (node (lf 11806208975238779568160) (lf 828755796904312874) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 8389566517) (lf 138550545711156)) (node (node (lf 1564827) (lf 945846087204503564) (lf 1564827) (lf 1564827)) (node (lf 59929625468941) (lf 9003002018643323879512) (lf 59929625468941) (lf 59929625468941)) (lf 68726792364093) (lf 113263388508236)) (node (node (lf 131403384971407) (lf 6567788569145960087572) (lf 131403384971407) (lf 131403384971407)) (lf 1777753) (lf 3490079) (lf 81370236289044))) (node (node (node (lf 9887797112474236461060) (lf 1004421478253002834) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 466999) (lf 990882084149493796) (lf 466999) (lf 466999)) (lf 7315742763) (lf 85771570872336)) (node (node (lf 5973155861) (lf 765686710423339016) (lf 5973155861) (lf 5973155861)) (node (lf 13893165191) (lf 909828284765143096) (lf 13893165191) (lf 13893165191)) (lf 8121147447) (lf 138551351017536)) (node (node (lf 1351717) (lf 1098971775351734284) (lf 1351717) (lf 1351717)) (lf 7583948877) (lf 2105567) (lf 119861129461846)) (node (node (lf 100617462112403) (lf 7453286327881157722132) (lf 100617462112403) (lf 100617462112403)) (lf 138003407855771) (lf 3424567) (lf 860288694903832612))))) (node (node (node (node (node (lf 155659) (lf 1004421475165995044) (lf 155659) (lf 155659)) (node (lf 1089973376620331187) (lf 9002812830075578630164) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 8389369947) (lf 3350935)) (node (node (lf 9731956875) (lf 115455969452114) (lf 9731956875) (lf 9731956875)) (node (lf 8120639541) (lf 7969885242734605287460) (lf 8120639541) (lf 8120639541)) (lf 16846250187) (lf 136349106503696)) (node (node (lf 10330573028833030750216) (lf 7453313342881852227592) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 14564253833) (lf 101162318004280) (lf 14564253833) (lf 14564253833)) (lf 16712130743) (lf 131955086458956)) (node (node (lf 15302295717) (lf 909828284765110284) (lf 15302295717) (lf 15302295717)) (lf 184723188580368) (lf 2056383) (lf 131956025983066))) (node (node (node (lf 106501) (lf 122606687453222) (lf 106501) (lf 106501)) (node (lf 64325524332597) (lf 909808495837659156) (lf 64325524332597) (lf 64325524332597)) (lf 1827031) (lf 3162443)) (node (node (lf 10805715081) (lf 134155384815720) (lf 10805715081) (lf 10805715081)) (node (lf 138001260109995) (lf 765703200144965670) (lf 138001260109995) (lf 138001260109995)) (lf 16040943791) (lf 131951865233436)) (node (node (lf 33537051025421) (lf 8117513223126915891208) (lf 33537051025421) (lf 33537051025421)) (node (lf 113813212455051) (lf 9003002001051137835064) (lf 113813212455051) (lf 113813212455051)) (lf 136905775325369) (lf 102266661453876)) (node (node (lf 7046897703) (lf 111057654333452) (lf 7046897703) (lf 7046897703)) (lf 958547) (lf 17249050817) (lf 122604674187272))) (node (node (node (lf 11208351879) (lf 909832140437930040) (lf 11208351879) (lf 11208351879)) (node (lf 134702591025301) (lf 6789149506826970382372) (lf 134702591025301) (lf 134702591025301)) (lf 860261) (lf 3309929)) (node (node (lf 14161436819) (lf 666607515668217864) (lf 14161436819) (lf 14161436819)) (node (lf 11658900736126696767540) (lf 9002956955159259398182) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 16443662515) (lf 98967723868206)) (node (node (lf 221207) (lf 81367887151116) (lf 221207) (lf 221207)) (node (lf 7315497035) (lf 134148204101692) (lf 7315497035) (lf 7315497035)) (lf 16980599003) (lf 105565599039546)) (node (node (lf 128654538793098) (lf 6272631656766815633428) (lf 128654538793098) (lf 128654538793098)) (lf 119311441748119) (lf 3326221) (lf 6980100108))) (node (node (node (lf 11476787339) (lf 108858631249990) (lf 11476787339) (lf 11476787339)) (node (lf 100617327796375) (lf 828752495416639524) (lf 100617327796375) (lf 100617327796375)) (lf 16577781959) (lf 3539321)) (node (node (lf 450583) (lf 6272640657369000624136) (lf 450583) (lf 450583)) (node (lf 12953526433) (lf 828760191998033970) (lf 12953526433) (lf 12953526433)) (lf 139104933028069) (lf 131953610063926)) (node (node (lf 1826959) (lf 828753594659684364) (lf 1826959) (lf 1826959)) (lf 1802445) (lf 1153060609606975708) (lf 119860458373196)) (node (node (lf 16174817425) (lf 747678908983590932) (lf 16174817425) (lf 16174817425)) (lf 16711885015) (lf 3326245) (lf 990873288258060308)))) (node (node (node (node (lf 1204357) (lf 122606553202724) (lf 1204357) (lf 1204357)) (node (lf 1482805) (lf 7969822183543728963604) (lf 1482805) (lf 1482805)) (lf 121510733389981) (lf 3506497)) (node (node (lf 11745222795) (lf 118754235899992) (lf 11745222795) (lf 11745222795)) (node (lf 106115288719541) (lf 909817291662245924) (lf 106115288719541) (lf 106115288719541)) (lf 13429734148749317144652) (lf 112159850332176)) (node (node (lf 6107389979) (lf 828737105206640648) (lf 6107389979) (lf 6107389979)) (node (lf 14497136776) (lf 891813888537444408) (lf 14497136776) (lf 14497136776)) (lf 16577781943) (lf 1753174)) (node (node (lf 1368103) (lf 101162317971468) (lf 1368103) (lf 1368103)) (lf 6107619411) (lf 1958111) (lf 136355548954736))) (node (node (node (lf 10000343173) (lf 860288695306485802) (lf 10000343173) (lf 10000343173)) (node (lf 33538661720085) (lf 945837292588253204) (lf 33538661720085) (lf 33538661720085)) (lf 942187) (lf 3244369)) (node (node (lf 5570207763) (lf 666607512983797768) (lf 5570207763) (lf 5570207763)) (node (lf 1126004372998078634) (lf 828753594928267302) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 8855513644349823500462) (lf 98966515908636)) (node (node (lf 51131384569877) (lf 972852293551194120) (lf 51131384569877) (lf 51131384569877)) (node (lf 129207314800843) (lf 108858631045180) (lf 129207314800843) (lf 129207314800843)) (lf 141303956054201) (lf 8043708256622689763380)) (node (node (lf 7046733833) (lf 115455700910092) (lf 7046733833) (lf 7046733833)) (lf 6241853461) (lf 1157563659344281792) (lf 122605478772748))) (node (node (node (lf 13356032135) (lf 1004421476508172344) (lf 13356032135) (lf 13356032135)) (node (lf 1098979476296319124) (lf 7969741127546529169444) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 7315693605) (lf 3260781)) (node (node (lf 237589) (lf 666607518889443336) (lf 237589) (lf 237589)) (node (lf 516151) (lf 990883184466690086) (lf 516151) (lf 516151)) (lf 16846315699) (lf 100067638165556)) (node (node (lf 1319067) (lf 81370839941132) (lf 1319067) (lf 1319067)) (node (lf 761933) (lf 9002984000946279481426) (lf 761933) (lf 761933)) (lf 2072701) (lf 138550948364346)) (node (node (lf 11142328850567594819598) (lf 7305649324896429572116) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 135804116164807) (lf 3490073) (lf 134148203995148))) (node (node (node (lf 13624500363) (lf 1004418179181199434) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651925158) (lf 7969822192339821985828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8121032807) (lf 3416479)) (node (node (lf 14429642899) (lf 8117315064743311228936) (lf 14429642899) (lf 14429642899)) (node (lf 1630279) (lf 97863514685490) (lf 1630279) (lf 1630279)) (lf 1135043461982863588) (lf 1523770)) (node (node (lf 4362346525) (lf 945847186716147724) (lf 4362346525) (lf 4362346525)) (lf 113813078204559) (lf 1056887) (lf 138552156323916)) (node (node (lf 131954281660560) (lf 6789167512429386874900) (lf 131954281660560) (lf 131954281660560)) (lf 121510733439179) (lf 3244331) (lf 81371108990996)))) (node (node (node (node (lf 80273610948740) (lf 860288695038050342) (lf 80273610948740) (lf 80273610948740)) (node (lf 33538661834789) (lf 909808493555843092) (lf 33538661834789) (lf 33538661834789)) (lf 121510666272924) (lf 3195205)) (node (node (lf 13892968591) (lf 1099000919121363032) (lf 13892968591) (lf 13892968591)) (node (lf 105565532897460) (lf 9002956954059747770404) (lf 105565532897460) (lf 105565532897460)) (lf 1957999) (lf 131951059927056)) (node (node (lf 14698127515) (lf 909801896486076424) (lf 14698127515) (lf 14698127515)) (node (lf 58829174317131) (lf 8117513249515194957880) (lf 58829174317131) (lf 58829174317131)) (lf 66528440393833) (lf 1966192)) (node (node (lf 100067236438150) (lf 118753161871372) (lf 100067236438150) (lf 100067236438150)) (lf 133055269986450) (lf 8658067577) (lf 1004392885984198664))) (node (node (node (lf 1105927) (lf 1004423674591936554) (lf 1105927) (lf 1105927)) (node (lf 101716973740197) (lf 972858890620960788) (lf 101716973740197) (lf 101716973740197)) (lf 1990885) (lf 3318163)) (node (node (lf 10134659219) (lf 74770817318920) (lf 10134659219) (lf 10134659219)) (node (lf 35738222026781) (lf 828753598149492774) (lf 35738222026781) (lf 35738222026781)) (lf 17181843694) (lf 7527136358968959959068)) (node (node (lf 121506572230805) (lf 74774039298056) (lf 121506572230805) (lf 121506572230805)) (node (lf 1053955576194228362) (lf 990910671452045372) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 1153058410315055288) (lf 131953475846196)) (node (node (lf 1342130966965370923) (lf 118754504278028) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 958557) (lf 3252619) (lf 105015708942348))) (node (node (node (lf 139273) (lf 122607895412792) (lf 139273) (lf 139273)) (node (lf 31339772796967) (lf 9002758795676143108132) (lf 31339772796967) (lf 31339772796967)) (lf 16443547813) (lf 3482023)) (node (node (lf 99516339626117) (lf 6789140484234552836104) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564855) (lf 9002812842170206535722) (lf 1564855) (lf 1564855)) (lf 8389599349) (lf 117659824472116)) (node (node (lf 1826977) (lf 828752495148040204) (lf 1826977) (lf 1826977)) (node (lf 7315628109) (lf 1098993765584797778) (lf 7315628109) (lf 7315628109)) (lf 68727329366109) (lf 119859653066816)) (node (node (lf 11745419407) (lf 738671709728833556) (lf 11745419407) (lf 11745419407)) (lf 9076798002144061571222) (lf 3522845) (lf 1004393986301149204))) (node (node (node (lf 9887797105876965343236) (lf 111057922941002) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1515577) (lf 891802890870947876) (lf 1515577) (lf 1515577)) (lf 7449976939) (lf 3441023)) (node (node (lf 963870385950048390) (lf 6789167505832317108232) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1468229559387742214) (lf 9002956961756329164850) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 1135041812513980596) (lf 1572928)) (node (node (lf 12953329821) (lf 1098969576328445964) (lf 12953329821) (lf 12953329821)) (lf 999912930287337614) (lf 2105595) (lf 136353267253326)) (node (node (lf 11289920813158069854226) (lf 9002776801278559600660) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 121510733373595) (lf 3277107) (lf 860278799299035172)))) (node (node (node (node (lf 2483101701) (lf 1004413778718703654) (lf 2483101701) (lf 2483101701)) (node (lf 64324987412517) (lf 81371108704276) (lf 64324987412517) (lf 64324987412517)) (lf 778331) (lf 3342661)) (node (node (lf 1140973581) (lf 1099000919389798492) (lf 1140973581) (lf 1140973581)) (node (lf 136352328261812) (lf 990882084955062308) (lf 136352328261812) (lf 136352328261812)) (lf 16175194343) (lf 102265050841116)) (node (node (lf 14698111115) (lf 74774038937608) (lf 14698111115) (lf 14698111115)) (node (lf 12175328513094859710474) (lf 972878681561825336) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 113643749955258445145505848) (lf 138554572243056)) (node (node (lf 3825524773) (lf 972886377069330444) (lf 3825524773) (lf 3825524773)) (lf 7852466259) (lf 8658034753) (lf 1004418174752014344))) (node (node (node (lf 9597689991) (lf 122607492759602) (lf 9597689991) (lf 9597689991)) (node (lf 134702322573477) (lf 81371109064724) (lf 134702322573477) (lf 134702322573477)) (lf 133056612319460) (lf 3260771)) (node (node (lf 12013723795) (lf 6051198663690790535176) (lf 12013723795) (lf 12013723795)) (node (lf 35738221977629) (lf 91266444918822) (lf 35738221977629) (lf 35738221977629)) (lf 7718199347) (lf 117658213859356)) (node (node (lf 120956816408724) (lf 747678904554258444) (lf 120956816408724) (lf 120956816408724)) (node (lf 630859) (lf 120953527566396) (lf 630859) (lf 630859)) (lf 8389615675) (lf 113261912113206)) (node (node (lf 129205167055019) (lf 7248609292) (lf 129205167055019) (lf 129205167055019)) (lf 103367511432038939215151126) (lf 3178765) (lf 115455096930316))) (node (node (node (lf 1138699) (lf 14966161468) (lf 1138699) (lf 1138699)) (node (lf 135802102669491) (lf 801730897652367396) (lf 135802102669491) (lf 135802102669491)) (lf 7047274535) (lf 3424633)) (node (node (lf 98966046916740) (lf 8117306057544056471560) (lf 98966046916740) (lf 98966046916740)) (node (lf 11806492703664705601592) (lf 828755797172748330) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 112434676557187077582389300) (lf 105565330604086)) (node (node (lf 1826971) (lf 972867685371379724) (lf 1826971) (lf 1826971)) (node (lf 14765629642) (lf 118754504409176) (lf 14765629642) (lf 14765629642)) (lf 114852675792889672658288700) (lf 8855365009061525962828)) (node (node (lf 8781505959233624260750) (lf 6789149498030877360148) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 8120901719) (lf 3178789) (lf 122605479100436))) (node (node (node (lf 1171471) (lf 990907373118521426) (lf 1171471) (lf 1171471)) (node (lf 8120639543) (lf 90166933291044) (lf 8120639543) (lf 8120639543)) (lf 7449960491) (lf 105562780467216)) (node (node (lf 10330428900450144256008) (lf 9002776794681489833992) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 15503909063) (lf 945857082320977976) (lf 15503909063) (lf 15503909063)) (lf 7986667575) (lf 113263388508236)) (node (node (lf 3557072901) (lf 828760191729549324) (lf 3557072901) (lf 3557072901)) (lf 5302231057) (lf 2105535) (lf 131955757547606)) (node (node (lf 133602945179827) (lf 7748434233061047418900) (lf 133602945179827) (lf 133602945179827)) (lf 9224371956933029675162) (lf 3473719) (lf 1004411579561197604))))))
set_option maxRecDepth 524288 in
private def p20134 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb7a16ec2cb05b90fb620f83ec8c0f184c308414d8c7205322eac6390ba9173e31c85ce8013181c00446058c0e18122f3c6070bcd171e30385c68b8b18dc2e245f38cae17ca2f4c6570bd118ce33086328cab19bc336463b8cea18ea31ac6750c6918c633a86308bf719d42fd463f8caa1962300c6550c0118be32d862e8b87196c2e1462d8cd618b22edc6690bb516c633485b08aeb19e42ba463d8cee15d231dc6730ae910c631f84308bbb18f421845db8c7610c20a6c5dd029916f62ed814c801316f400445b18b62002260ec36706712ea62258ba8877f10841df43c188420f025b3c3b316cd2ffe16a8bfe97c30b4c5f043af85aa0eba5ddc46b17752f062688bc09837113c5804b7d88222df25c1c0331705077e16c81de86ef10a41bb437588520dd21bdc42906f509be16b826e84e70b5c139427585ae09d2157c2d5055d0ab616a82ac87b7109c1ed43d9884e0f621ebc42707ad09b616b826c84e30b5c13843d3884e0f4a1eac42707a90bae16982ea8807109420143ff884a0ffa200c4250801062e22b818a9727109c5c94b9d85ae2e7206cc02f17ce03622e6c6610b9930661dd8a74861f2dec1874acd87e605a22ecc5d9029927964f289eb07662b3260bc43b09e117f633085fc982b045409d4ac7825625d24f1c9e3158d304e0e98c1180ce071a607c043009e0c3a606c04f08d60c12605c5490a860832049c093011e005a604cbf9096d301e1d883a7077628aa4f2c3b1077627924f1c3a70776278a602c031125610cc0c44c0382de0adc08681329803047c04381688baf184c2eb4bff8a920aba5fec1bf055d2fee4f28abd025625c25fcc49f093a10fa32fc6610cbd2fde0218bf3805e01724d5c34706b626aa5a9ca3d07522d4a379c4d117e51aa637986a8958f27ac1d48ac697eb1fd41d4888a966b28841d48b3497e7031c1cb4bf1891610fa379c6fb056e1bca158c2d505612fbe018804300b91cee144827d0e752fb605e839897d71c544954be9805e036c5f3c01300b92f9621383e89527083400b81bd023a0aca495c0430339249e212842707251c5623484650b251c46388838f0e29249605e8396875f152415843a5874a249c1d0892a874b0ebc1d2892493ab2a4c4e883a313a92a4e1dc83a915252f8e23e8b22898316942604be18b4e0baa040c081039d0ace16a82b297bf0b542a482b297bb045409e4bdb891601bc0e44bd997aa0d5a4d2c4ab094e10fa1abc06303750d161ab8345068e26ea1a2c34506af26a41ab89a497af11f40318ba103762f565c485be97a700cc06c4bd18b0215dc29b461d8c6e18725bdc46b16f52f3e0698132979b169c2b44bcb8b360b820c5c24903152f261a8844d05d92e860318ba0978f112c2ac84928373113c23e8063160206e45c485de978b2ecc2d185928beb19a42fa418b8066062a5e1c08d01512f06063839a977f00841764bbd8092025c1824bbb84b62dea101c01716fe080c1384bb9822e044c19a4bb7884e2e0400b811102d117c633a85f0976b05540b280a88ba719bc2e94bb38a8a150c21f4bb1890612ba24cc547082215a21bcc429012e0de20a4c2cf032212640e7814904b1130624e85928283130421f850309e904fe09f814f02812c8e2188b2309252ebe230803d05ed2eb6035843903962eae08c80168b6716cc58f4ba98462060a29cc5490b2514d629c85790a692e9e57485e0974b18c433a85c897470d4c4c44ba180360d540518076973f11f45cc4b9588622c8e32486690c752c0601281828c9b11f424745b78ab210aa2d9cb9513121104590835b05da18642db864d0b662c8c5808559096610aa5cdc2ed09262e5e30c8ae98cb61932507c4b103d916ee21a81c68b672c842dd85b308ae29bc0168b21088210cc426884f0306083c0d181af1566242c0218b97033a066c56d81d71742283c10e8ae904ce2e6c00b80c3173e05a25cdc47d088210dc007820b13120a841ad806303760bb42f6cb9b0bd92e860178017016e2e7e053805c972f10cc0d18b968b67115c537802d164211045cf82ed08ae29bc590805f002210cc30a85b30bda068c559819b03a207342fb8ada973f0d6c4c445bb8bca16ec30e845714de00b4220835105d92e7628880f504e1189e3138b9b8cd218525ccc4b3091d2e5e55981d103352e5601389889727144407a83d6970b041c28f84958b9e18e433240e3859e039c27e82590a3e17ec33a865c81bb038c00780dc89230d045c2442b892a10ac2484b91816e03622b6c48b00de0cda05bc0b9016e05a21bcc4ad06f115ae2b585770ad92dde1208b76970b000c5c24b8f88520de25c6c1d103d92e2e33486268c4316cc3104b898cd217b25c3c01501c1190e31186288bef11f40dc40018002117417a45b58b6a190a2dcc5b90bed188e2da8622970b11ec18f4b83848606122f7c65b0bdd2e0607780f3002d2dfe07880ed002d2df62a3811707fd2dee027819c85c70b2c1714b7980ce074c0e544f9847202ec10444f389f210dc2794b7781762dd6263820896e7044c08b8338962b0d241ad8b1496e315fc2be8137027205a25b7c15302b604f25b6c57f0aee04541584b6b960a12cc5834b67873a0eb4516401f96ce2dac00d801f12792dae5b38b69917e00944574b67803a008c01488b096b72d9c4db835916b52d9e1ad83571365) (ReplayFast.packedGroup 6 0x203e0d681a3101d21b63fa886390de0e9c43d47f988be11743fc8c0d0ffd1fd61a482ec8fc7314417647e18fe21f8c3e483490b1e15f425b836106bf12cc3b5434b86960d7c3f483b70fe91f5e213842908be11743eb8c0d0fc1216e28c885397ca21c21afc35f0696332442983b71115214e1d1835e904716f4080476983a2065a3b2c4270852208c60688628e07109c214882b181a21b21afc87306be332444087c90b1e15f42138425113a0d3425b84b30ed20e3c3b2434b8f92214c1a5835f069233144408427084a1c0c1c787008697214c032834b06be111c01382ed0c3e171c03d842508121d9a429ccc510de0e8c439483d88922c0240fc4c701760904105480f90b2085c40f8849107a096c5bb47ed88aa326231ec65f0c791f2642d87ed101e115401688a7198a22141ce8891084e0fa429688530446060c2f2861d0f920bb23f6c8a7199a1fb2669c245030d0bd601e846105e9229e66988a68fdb062c3f64cd387760e9c66987ec99b710942148cd980de122c19d4cd7898e082a66ac54f0831334e664888499a3109c2128bc0999f02ec06f48a382ae057c09e47c98f920d6c4514ccd87760ea44538cc51109307e60f855e999718741764cc9884e10943de4bd381762f4a663c3a70f81331626289268f7b02f41ca47b58f7a30343da4cc38a9a04841594cc18b5214da29cc5a50a712f2e0a78bca997f10f40e44cbd8b5214c465dc589096d32e60e88cb7838e10e40cd4cb589160ce25ccc355173132ce2e38653195932c61aa80a300f932be20a8117083532b623d84b30fed0c7e032847b063d32ae22e803b05e932a623e8356994f15242b2431f869a0c7a652c25b0411328e1ad82ec994316042bc8c9f89da159264ec06d00de0aca635c51118d5326e182804506253266016818282df02d410b81f902de060a62ec24118b9325e1f78bec82df17d42ef413582de04d264ac34708f6124a649c00703f1199e29684f28c0f167c28e86670c0e0b92648c59f05c9190e1f78334892302f406d421385b20b4c0f8400186d61244321800082ab055463d8bb50425323e2628396991b12540814c8b87de0e4a644c00b190f004c06f4c5b85aa0b5c16c81970026083421d81989053018c03b482585aa0b64245806f03951fde1a0848e8f671d8c1f1876c84270b6416981e882ab05543fb8213041e115401681830bca187417683530f650bc622e82f0903713142774817818e134410647d5990201da39dc45703111aa60e281c30d3b10d4006818882ab1ecc62d881704260b540aa815d05ae0b4c40d873b04921f5409d812b0d3a1a7c350827b05721aa427486aa8e7720a462d88170afe163441285330a360b5c169873a98b7084c122824318b620a2641c4c7040d32062e185e098fb0f0c4924815805e085605e80de8427084c40a8c7d1901084e10a87f705ae0b4c1098c8185ae321c3674215986620a410a8c5b87761f5214cc00f0319085641482d505ae0b4c62d8c83102a085440b8c810531321e16b82d3052e09f440b4c85898a2fb2641c82905ae0b4c4128c810e720a6428d8816990315fc16b858d05a60a5c299421384260a5c40b4c7f8062115c0c64c7d85aa0b5c103820518b610dc263800f0faa063441482350fed31ee16b82d918f3010c0cb4c7387c631ca265c4cf099531de0ac840298eb01a41b044ff810e022400b42598a1e09d2075c4ff01d60962639c0e909f60efa638cb7f002e07f41384c6f84fe039c27e8258826304bc098894c98db2f6c201806b0237046c00b4c6b81ea0f6a371c0e701d21b8a5a5c34506920d6c5a540c1818a03040b44b4996920d244db4c69805e036a34cc69906fe1dda633c2d5022a05a2171c09509420b8a632c115056530ee0e384a51875318e3c7869907021dda2a0c4ad012e0dea087c541021d317e62f869898c304541d74c5f8f1e0e0c3b64c5d898e13d262dc0bb0409316607a83d898af16f4083414d81d613fc0a64623823605a22dec5cd0b79175e2eb813287db0fb42af440182b610022eec5b50bb9170631185c098ab009c1768c5380ee31462e3861e989f16d430b4c4d8b4a1962625c13f16de04f4054802f00b230ba624c08d0942311e17c837a8ce319c41724c45816e037a621c02f0aea005a620cb3d0776286a61fc57500b930f62e6860d05c930ee2458b8e98730bf41bb4c37805e037a61ac435087a13d2619c457030d30c60c28187001a16ea171c2fd06f504d617181350baa183a617c1110226005a616c117027930ae0b4826703bd30a608a8bde984f15e42c08568984b124c2e386528a1314242c944cb8996164a5eec17717b9308e013807a984312240e54c1f8caa182a600c5e70c3d0b8617086718cd6041a31acb7f04e5176627f80eb0781174631a85d08baf174c2ec43ed8bae19c2087c10f07d92ff6021819a9797056c054467986460de233bc2f906ed19d606781328ce7128c25b466f80620632336c5b10c2919ae2e7860e8cd3126c0e7466186ce0d8419184188aeb00fc0208168829b05342ba465b89420dea32cc4a1096d195e17c83d88c7300c40c24637818e1344105420385ae080a071c27f01c5184e2128c0089830b645fe42d18a8a1302040c2d101011846146873a85970b2c5e542e585960b9212cc2cf04b1073e16881ce85c30b2c17042df8596)) (q (ReplayFast.packedGroup 6 0x10c0208274873718342fe80ea80fb03041cd407980fa000c03c488b89ba13643904889969a0d244e1487d817e0822438c175027521be061820890db02b421848638022071a430c06b038d217e0a782b090b311345cd4853889e32b200dc01b1961212e2218b98908b31ec5f547c187ca1f0229cc2d50a71210e2268c94906b110c656454b88aa20d2260c54b098120fe065835c9077023432d4839884a2df241ac02d05d920ce2238bbe8bef018c2fb482d87de0ce2415c1751895209e2888c589043131c11d84f4903b244c1d38908903316242c184d317f1204e241833a901f103c1cc4805809205a23fcc7f91402085c4e947f9845e086453047f182ea02240b447e182aa068c0cf88508fbf132c10547d982e6040a3ebc46b17651e0621087808d5f0ad415b86ae8f830f843c047b5891601bc209841106711e76252843e8f2b01b41fb83388f1b168c2984623884a188a2fcc17705d516e643d8cdb107510c625e81f6831b0e7c177818d06110c6611d8208862f00dc3ca418d862e06b418c818d0f610c66014835c862f0c643dc818d805200da055c52d053500a60148cc5031a0ecc1d4887d063206b44254029831a00a4224817d0196095c213842508520eec5fa882b17820e54493884301560054009843b097210f410e833b10f60c5c0fb825503390c5e2fc85b90c3a10c41768251062d06363c6818d07430eec409418d8196109c212879d07760ecc5fa882b112e0e54493800f002610ec21b83a103191e761dd83b30f4e225a3c6c3a9198a201422b878508b6212c0d8879e8f0b115c669470388ae116a2eec56508310e7e1cf878488b700c40c443b5848a31fa1d0c19d05220fa212bc45d08be095c1cfc3bb07520e84381425788ba117c1cf876508b6095c66483190f3a0e9c38143a1998a1e721cfc45d08be0e7c1d08702873f117422f839f076a17743ce43a188ba117c662879d07421e1222dc45d08be116c3c2c0370f091776664825688b7116c22e845f0eca03f43c6445b88be117422d8cd10bba0ea43cec4270852208460688608bbb177412b479988ae08fc337445b88be11743c685dd0fae1e6440e81630b1609c422d892b08be11743c685dd0fae03e43ce479988be109c2148c0d060e03e43cc479d884e10a43ce8c0d0f31177622f845d0f1a032c1ae81ad0bb91e9e2be84270b1614cc1f4478d884e10a44228c0d10311e1621384290f691cbe11c8cce8d4f068c0d787988bbb109c21487f8863314b45f24317884a10a418c83170e5d146e239847b0bb90d7601b87af17061ee43e687c90afa162c0c585330966062c3e887c90a36163c2be84b719921f0421384250f1a0e3c3c24357817608f410584370319095e01b87ae81c300cc0c44037806e1f241ab825706ba336c07087d886bb1f241ab8257006e336c3ec87e906ba11f42218027173615743ef425786ae095c01b86a70f921e9c4048cc9074620123d3ccdb01c21fea353c7c906ae00dc3538cdb0f4e03861ad802708860bb423e806306b6009c07047a78f4e33241d388348f4f062c41d4769989e0bb2353ccc90d4e1da40c583a311151da60c5889e8d4f0edc1d3888086af095c3f88811199222240c583a711590d36019818484af00dc3e486a70ed21fc412b834d1992222212bc4270852117c22e8256869b0d340d787a6869b109421484490fc20d5c23a833306760054006833d004a068c4138bf701360d3441447e180c6009421284290b7e177c41e81af0346083c3d38827005e2fdc04d882900e60cf40928b8706690d5e5c485db06ae12fc25d82a1107e207c45647698f92163c2be84b3096e1c5a378c61f0b8e20a2353c03719b61f242c785850afa057c3ec88390ed21f841598833096e12cc35386f1057a0aec2158ba718351f86212833d06ba105c41b4769824a00942248cdb0b0a057c15988330ed2179460d8ba9042e20ec40f882c8ed3171430e8871084a10a419a805f06b601ea1a6c5c50bca20f410780de85eb0dac17a434b98a201ea070c42501c105be1b5864917160c7a01bc34b0fc200dc0b78769069a11ec03280270f92110c212880f0a9e124c32885c500f604941b08416901f0d2c3f0816f006e1f2422180270ed201941a6842508320494659807a8feb00bc5f380de8ed3009c3e4803710061da43fa880f18351fd63e485e50c3a110c65147698f9221ec42c8cc910de12ec2218559175208c42f1863f09be0e7c28a885282df1f84664818b10c60d2c3f0803708f60194664835b004e1f24221842510da038630f86190b8e2ba403d8493024a335201cc55917c500de013816f0f4e00e443c803700ca1f243b486150c3e171c0d7881100661fd40708125069201ea3fac0ab0b611da643c803719921f243fa876910211fd6019818b031a1104436476988921fd20b7c879005e00dc64387c9005e019402e809b068601dc2e3861f0077111c176403780ca332444487c9041e05bc1218239102220fc012883d016a177c2f285b10b8a00dc01c87a7005e017404d834300ed00e62138429007600e412bc86b181a209a0b7c20f199222243e481630b16215c44882490482217c4088271107e1124012883d016a12fc0b785df0b620a8c2fa8037107207dc12b8769104d224666488890afa162c4568533073e2f9444a488586c21daa438c33d05d9) (ReplayFast.packedGroup 6 0xd44165473f851a0a243a940e391e6016c0718143031113961a88353131d038e66684e51a1a038c68f86f197f23482325c62d0c9512a637882ec88cb07fc4d241479572068c53a40e39a22038c25484a51266343466684e5087d038e2bd814711e6342c2c18589155215942728465014a029c184846319361cfc14e81e117620d8466980e28e7f24a45c944658b12051c55484650e7e0a740f0830908c62ec41b082cb0e091cfe4798059051e24b407a8bd481c70d4438487070d92038c37046a38dea341c35142cb86a60cfc4d4414791e6016c02c8acf0b22051c0ba8ccd09d20fa4052887102262eda0a3c5830af62b4447983dd1a162b3c43784af03d605e414780a5059610340a3873f0e321b2c38b86e501c712cc25a80e28e7f2d5438c84710e2d0b2e38c87050e2e339c1be859d05961cfa612cac11502068c5a14bd785f2209a59ccc0707660e745184abd96722af40d18a7a97ab33bc184466b820e19ac16e4b358086346a50cca1916692d5e5ab83a9148123f65ea88fd13b52f561d383bb13a128661d383bb143125964bb896503462702567c5830af6091c2b248f39a2223ca496c2911259294611b827491bf237c52881af03422b3a49bc1fb17fd24b62c1857b0b120a742b2823b04e922ce45d81a7116523ce4798d1f1a2523b649688ed03462372499c5830af632ca47dc35b10b123ce2c48933155223ca0dcc1b911f523ce499857b08ca2f2c2a7809b0b06050c2b284e50476091c1228d21075e007c0f0860f1a32238c479893719a624b21a0c3550682268a49bca451a4624dc5eb844f0546298a499c5830af624cc568c4e90ac92a865d08bd50bed24de5228d2306aa3092499c5830af6050c2b284e50476091c1228d2102f202a449983e891e712cc38b48e391c62b4455081a1126d238e67f88e3034623ca67fc1af1a0524ce5e58b4b006a0c3427f83c3019123be67f86f691bf23bc46f81a31265349607a83e89a4725840d089729a4326940f54d1f82f22f8254fc8b3034622ea52ec96103522552528ca9f03522942232c46514ba07640bc81ea91c3238414e4a8f88a22a8a526ca8f03522932681ca5503522a82506ca15074e2832566c7ed1802152a523c2531a060932478c25311c3096c12848d3948e23c447088d3034e235a478cacd035a067c4784acd959a243a523ca47036206940d58a52948f347c52381a914e1347e0d781a115693476226844715412a561d48a949a3711940cd4b1d88ca07640cd4acd834623a254bc3bb07522c72494c5910b1e03041cc8acd072d232649488c9074e2342494c3bb075224a247ec3a9152d239e47e81a311cd346668c891d11b2068c4754d199a3229fc0d48a489a3306840d78abe9a2f0eec4eb4d1581b60942689c86f03d534462c1857b0aca050c2728bf8826b0adc09a4aa989d21e3252ec1d903d606641478be0948b29740d481af1489297652e81a11551343e1b68bb099f7134467d4c2588fa018c612807696ab28fc1d48b5490df160c2bd8565028621ba686c4ed08b1342e2c1857b0ad104d608681349a130f943b64d07856e1bb2566c5910b1e2e4c07a8acc9a0b03041ca41478b22163c0a34a2d874e28b2681c0bb01b533fe67f86a49a0313a42994cff856e1bba5a5c15102c202a2598c30d19da0c4a3a7c34f067e2cc2161c74f05720b0c35a474f8e9e0adc362486f89ca26921acc2b310de0aba1a2c34506b22d2a33ac40b0ce933f617c83da8bff139412845f38be617fa515c38f14551dd61bf877495cf2824573821d14cd33ee0638398989f07ec62782b086070c0c0284cf988f62c8a67bc2fd00a133d623e88588eb71ae43a382bd0eb533ce3c783e30efd33c61e1830c99df118c1824ced85f20fa2675c08d06ed33a62cf875899cf0df435e4ce5802a082a3aac7590eaa0df43a84ce389060cda670c00b001a026266fc485038d33760358168989f056413846d185160f94099453d8a7a1d32165c3e50595183e24281c48597033c0b585830af609fc16545d599360c22257c43b087a12ba165c6d109aa1592099c0cf02e60b0c20582cb0c1a183c2e685d502651b4607384fd189d1a7e14187388d371a7c34d82b70da11a7e15f82b50d3d03c6138826f01e2066a66ac2af10c321841584cd387ca1c625e7c10d05762f3a668c11503f60ac2099c133020533362c1857b0ac91e76254879c8b2f165c26b851c8d430b143504cb3848a1592658c1ff04e132b61198a9c82130344238859d07ca13640844c9f97020f622afc2b90a7e135c2af4bc187b22f041e942e181d20b8264ac4dd0e71323614582870da5321e16186a498b3104c2b44c4f991a1472625c0f504e9038e0c880e28d63033c06886b097eb033c068869a97d715ec2c482950a652f8e1498532974b2e940834bc181de0e625d4c1fb075d2e9e0fd83af02b209d25cdc66b0fb10f0627d83c0973330341864b87861a0f9c6064b7d816e03da5afc4fd04fe147a2dec5bd02052d360618168962b2c544c78347130d2c062ae8559164d298609081190731125608384950a39249e07a82728a432d7c1ad89b4828f03041cc41438b0615ec64f41098a4219942e781058212050c0824133828e04ca170c17305c1229e31b8274913b0d441a98962912f013c0cd48958a5a0a7a366c1910d99224629684588bfb))) (q (q (ReplayFast.packedGroup 6 0xf642828511011a07c41ee80c509aa15cc0a2814b0ae212dc1868c5f00a6100420e8383070e1cf220ec3870d1510061c3874287b316041e7831c82cb05940b0841d0b260be41ed83f906e90e16191836086e305240b0858906e60f641f3814906e20d842c4814902c20dcc1ec808d07ba12840628573028a052c2b88c5f063713542004149818a13542b98145029615c418d83dd02920e141f382f906ee0c8c3b68401861a0fb6029828d09290e460a8813a870f09fc24a438586a20d4c3e5433f88160fb433a414986360f7406284d50ae6107c0a2814b0ae20f9c17c81490f1233ec18680530ba61252194c13701b505261ee83e705f21e242a0865b18d61c8c3c3874104fe147432e85f10bf6052218dc0c50652311c18d84c505f207c218dc58917820db4062879d08ae0cbc18d889307660e743f78bed110d0ca66238329067e0db4184434386a222aa194c0c5065213143ce433f818a115c197833f06370d0c18d8875100212cc452434397161854314862d070a152c406433f865e110443b87910f950cbe1a8833f10ed0ca62c4832903e10bc62bd857917a9031606282f10f9e0ec444743298b060db463b83d6863b056c1b7840283e30f541e981610b120dea062c423083e108406281f10efa1dcc1bc87c307860dd467584a103d90bce0b083da83e30bc43e787bb0652031418e8375018a0ca418e8387094207c41a1842105e61dfa18ec2f10f9e0c1c3d28451076e0c7444c42f3884233ac1978693081a0e0c3b141f18652031417883870f9e10841a1878309ae137426d87810e6607c417987ea83e312841bc8ceb17d607c21a1c3910f390cbe1ba83770b061002194c42308421dc43e783290ef2135c1f387768653108c3e782f10fd610343ae80c505e21f1c1a1887485e70bc43e783070f760c743d2410389422e3a080c08d06f5031606282f10fd61f3a062c2f10f9e0cbc3c9862f0652172c081806d06720cf43e7845105e2108c20f8421018a014c5df8bcb0c2a1a5464d862100aa0bca062c41f0c5e172c081815907ba0bc43e78145029615c43e180c507320eec08085cf0cca0f9c3c484d90eae2d7c39a827712521d022e5c62f0846107c0a881530ee6172c3a68c9b06f51d5e2b98145029615c45c2474d8b120db41ed45cb8c5e108c20f877302a60f0c1bd87cf07ce160c2bd841f0f12135c2b2878a820718bc211841f0ee61f0c1e1810302ca16441bd41038c5e1f0c67d83c7065210141ee82f10f9e107c20e8145029605a4034882d07760f9c3c484d70f16104c1d786c10e9a172c08185d384ee09fc5ce87408b9715cc20f85710b96173c2e986651806147c3ab827717c11f0e17887bb0f9d18be3e782f1065f0fbc3dd43298c5e0ca419787c306a2108c3ae47c385e222823ddc3a7110518be20f871285e31f3c178862e8f27107c210877c8ec30f0c1f7882d087a0e4a315c1d1112d0bc62228351070a0ec4315862d0c42185c1788bc9177e1e4a317c7cf088a1d8419e83b111260edc1dd83a711361fbc443862f078621a417886210c2a0bb401387ca8c5f02f41ca83ef06c1189631786248ec31f3c222841f08421f2c1a9802707621e441d382ed112621dc4438615076e188444d82f107de21a41e187608f23009c3c8862705d91e4e01387bb0f260c1c3e14cb1847a333a64dc423083e10843be82f90ee52236316862890ff1284432c5a9096d1f9e2d485050a611efe00980da8f5b003402e43878f9e0e1c3d687bf00560edc21b889b0fce0e141d8862b111a18841788865074e31f443f47bf88821efc1768bc911570d3c44d47bf8c2e18b41c283b711350e16211835109660e123d6c3870f9e10dc22084230f5a0d4c01383b1074e0bb430a86170c422e2c31682f10f220e14259888710d221dc44983ef07860e4a3d6c3870f9e10dc21187cb06a212cc1c2862b0c420bc41dd83b1074e1eb23c8c423083e22aa1c3c7cf070e1e423d6c7bf0f5a1eec63e87c28f231e943c887eb876e22623c8c441074e220c21b831d17da0eec3f5431d8846107c1f78875067e2efc30a8b8b063a01943e343878f9e10dc20e83870f22116401883b707760e9c44c87eb11062fb424883f3027230fa433c04506110bce1798866870f026c22084231962326c1c382ec9963009c3e34c9b86a61f1a18dc423083e11ec18d42f18846108417848ab80ca0c721c3cc9b070d22962118cb08f9f1f3c0138353084622ac5e486170c5a0e1425988a4897f12fc0fb432188f60c82337c66f08662ff2681c3810e6133fe27084e70f3933a616b85070b2532d60378cb499cf132c1034c9589ae3252659c4cd0992164a658c54b19360e12657c38b193718bc30c484f81aa035c0494669810a19a2426c84f109a05a2280c5030a0210fa639c5ab052a17e2615c50517ab0be432b816106f50eae07484fb0b3e0b9430685cd0c66197c3ec8c73075614721e0c0e907c60f025e9c5470a8616041f3878d09ce2f0417f8bb2976f0be42a04b558b4a12da568c4670b252b3e26283929573160c2bb84b6914f03d44138b93112e229a554c18d0f911d6e657887108350b0e161875a8b83170403c49a988aa3472499c59d19d124b611e8bd29253142c65849278a22249a44bc46b112d23ce16c8c2a90df12b425081ea8c97192c1c5475394e62adc0d18b288597) (ReplayFast.packedGroup 6 0x52c203c18d0352069c3cd414b8f0a055c41f815f0276101c0a585850afa10942ee47e5887613d2362c01503911b0601b87b085330a6410446a7884e1f0207ec16702c6055c0af80fc83e3028c0f840fd909a1e8407c87e481f703ec07e879a8817063c35381a90f2d101e2c284070afa10142b444079016109420586c1080e1b12360c42508161b0244cc00d002a037a405c4051145159e1cc84c50a86159a3f0c7e1101514761478899189e09c42bb851c96a316ac28e83d2969f0fa43e08b3a969b13ac271843e969302ec12080de9673330c1064b178efe0c1257bc3e10e1d2016026880494bf2a0c1108a5e95a3025400b4a9f8a8e159216ec5890af614ca141c0d105060f840748b9b05b929162318ad091cf1fac432466d8f4a009c33648d5948a239c46a466b82e619aa547ca8f06c1202e0aa880b034e1ff2494c50507ce3302455c967034626320aec15d1251189e2268626910f00bc455455f8522221a200c45508010d0e05d834282130a34084450b8b36157a101c50b04052a5e04a8cf6951f0d9c207833a94c702345c74a5d82ee30b2507c1cd141d293e3bf83e88d171a2c54f88b0947305840ef4a3795862a0c0d08920894f129c0ef48998b0215e444c82b0941b06a40d78a4e93ff16a460449e383a207aa294c5230a52164a4e4c3b907522c5a450c5890af614c2281c50308d91d0e603874311410b7e2cd8c1f05bd26ee0d489e28f17008442c440b8812102c3c542f185e219624dcc1e7053926b65e5813a9357168c680451d82a20baa13dc4fd04f61472444c9ab11110f362138169079a164a4b7c5ad0bf124a60af85929157091c06f426f8a0e09ba313c36b0f4a189c18f47f7846208bc51c469588f61fda136c1fb04de09b42c08694914b11342478b97177d228651c83a9169d227e2c085648e870f7459c421f843e1d0a44dc26303391a2e3458a5c9133053c175455d91c6237c2ae8d18912705dc5f0488f96a20ea451d488783f60f4a441c4cd07251f9e1f387e69103287c5408235168d21de43b82310e8521de43b89db0436272243bc219046629921fcc59307f21d8a43aca1107522c62439c1fb053d21a6036833a90c7168c29b483787de1062416c4eb08b120363d185190ae520263bf80c71725200654883a913a503be07787888fdf13141cc47eb8b1215ec29b47e989c2139c21f45cb8b56172a3f1cc4107660ec4510408f85b2023c03681688f9f1414288829a8f97169c65347c78f8e28dc1d88a428f8f0ecc1dd8b628307060c4d683a713711f160e381c30f87122415847bb80de0d823d6c4670a0a0c123d2c353004e0bb23d1c35306a226fa3c4c50507ad092612487a30f12091458f83b314211e8e1d883bb14691e2652083b316c1092612182490f111e4e4eb821914c51e4601582ec8f132c7c1d88b2a83770a8c64981ba8f0f0f8c0748ba507811e0e2508cee82070234081478188260d9a3bfc51118951df61f78cfa87cb0f946064779890e0fd419c477380de122c0e3476399660e623abc4c50e9b0fbc1cc421f843e08c411a89f88e871d0c10e822f15e51d0e5108217140d1d062d38c588e7b1f8c03d4739887a0e62284c4270a111cd6265820c8e47075c0cd469582b20ac20ffc50b04e609d40ff829e8d2706940d4851e8d1706bc69146758a922f32332c5ab0cbb05e417540f18386071400a80f08caf32ec299462f8332065c21c88628c5316ac2fc43718b560dc22fdc4130ad5174e0e1806719b9172e14985070a6d16c654b8a0c81e310e421e820b01e115ce1a98351138515c6142828d0e71153611c829e836b11c40da44dd820a12fe0b98c3c816b02d425f44db92de0e9c4bb449596fa05a2228c353004e0bb46288074865f0d44197441f8e160ae437643ed86a60fb220ec44d088e11445b24401888e2a3a0c1c39d076226c2039c0250306320403943ed8fc601e21a0c34116910f965c98b7a87b30b5c0768b4d07a7141c1384387985e04ea1a1c2d505ae08e4102432f86a60d3c4dd42f3816e30da0b2c47d0925052e0a5880905e61e8c0b2863885e71f14051814b10120d7400e87c9065e20cc30f85c705e50cbe1a987c48647018c2d84165829620240b2889f049233143f483a911010c761c0870c863700443d642f380ee20a4032883719b621ca0b2c3bb074e05943f441f198a62efa0b2ccc91101052e3e481a3005200dc3e241498292281c1d389fe82930eec1d48af6823f14141e9411b823e046a0a2c23f0561031606284230e190316062814905e20592062c1f1029215ec2bb80c50a5205141918375063a0f0c1f4414582921084197876305e60f0c06285290eda0f742b98145029615c418d42f3818a05242bc857b0a520bca197c0c5029214a40f8857b0af20d0c19783ef05e70fa417c82f2870b2e7467d8b9283e30e140628573083e05140a5857108421df417c81f0870b05243c9857b018a107c3c4852918550c761ba831d171d0bce179837a86e30a4c2fc427f82421534158414982920596210870e829305240b0816504fe107c3c4850507ce195a13fc3e5083e05240b282f9011a1a5406284d50ae6107c0a2814b0ae20e143a0827f06e10e1626a8c6b19f62e7413b837180ae12520f8c4d506120c341ee83ec82cb05241b8816503e20f141ec830883e30dc40a4838502ca)) (q (ReplayFast.packedGroup 6 0xaa4061820c8e9f0fa418444098e9e10244354b9b85ae2dfc00b807d018609d25c8cb4b0abd1da6223876908e52e16073866a8bb318cc2ec48f397962ed45e188f28fa302dc06d476782d21f42204c76708121aea09ac59f02692df640383e882070c9c081485d805624f2286c50d10b92dce0cf8ad293170d3c1a9898a915722ac4ab4b6389462cd25afc41906cd2d4e16a807c969f2cf459f81a913c20eec5614b3f968a0eec50e4b3d92420eec4634a518052226a2bfc57f0b2212da4dcca5113712cee0d48aae8fcf127c24e81e5112e079c053804519de016c18387e70b222d342c288a288af115c5a68186966715e465d4af184e609d411b829e8b77002c00885bb03112aa621c830490e709cc4398274950b1e941a98cae8a372a245258a850886117c28d4a838fd2159252fc2610539293610784f291b7293446d486190c21aa2522c433087613ba51ec33b07ee0d9a446c06d02360cea312cb7f05390e2617a836b0c490c7e1b5831f111a0e22518c06b002d28b628880f504e608dc3bf469d9582247c0d48b4286670ccc34e8334936316942b2459d80d6072228fc59d0a3d252e1d98a3c9023004440848f380520c12470c327171d16e62d585b8915b012c0cb458f8b1e0d1244dc89b0619228e45087eb169a0a5a44dc31307ce33ba442c507052226aa440c5a3073d1ffe0c2818700161ffa43dc163033921e613180f890db05ec14e826100f917761dc85dc90d717741dd8b528a131424286843e90bb0bfc236485b8fd20b7242bc361081e3362426c3ef19b121261d483bb136121161d0883f81820e5a41bc953074e252a1a4c349144d0d1e4a88347129120c62a08cd89047106c41b8360890f121c07c48158a4a14ac07c4811802a03da27cc30b09f1149e293852f01f1202e5b38b370772286a403c30d07960c4a402c56d0595200e3f8858113551ffe219819c8ff711a444d47f189d21f7e2d185648233046403e47d58b0215dc29947d391c20a7a312c62507111f4607b807c8f9b2c2411a8a088f932dec18647b98a02055a3d8ca7906d629da116c22d150519ee617807c81a3033c068867a8f5f2f6441447ab80da01f23d3c0bf01ed0f565c083d4864720a419185be8f4308d459e479f861608223cdc48706750ff61fe815c85570aac0e5479782360cac0384765823a2eaa3b1c4ff0151087e10f8a5f13991c5616780e7104514760fd851c8bbf2fc41b044a58126077a12ac1d10ee5012e025804700f9031e0ad8bb916e612941bd40b5876a2d1c05a82430776287a05ac0531686247c3b18a8103462b0402180b5032e1c5414b8a1f03c22fca05ac04310ba098405a8a1f005e2fcc05280a70b1502d612d8af104aa266c540821d107a177c2fa886d016a2d1c0638b328ec718e448f41f180420d4c0f8475f814e01f2063c0c7102a287a063cb430ebe1d8c06384c5194a2b041da81a315011d7e296875e8ec7131414d829f0ebe13d427984330ec60ee459f47638b4e21742b08b4f078a1dfc07c81d917f91c5638a875f87662cea39ac37d0e191c560658b430e2a1cd410780ab11011cd6540844713361e94600883c8e2b0ed4360c3bb168d1a9e110886c81f700bc07d45dd8bba0e8c1db8a308bbb28b451e45d380d601f22dcc50717c5164e0bb8c148b1f0cdc19a848707fd162e03e8c2f01f514de28283e70a6d161628880f5114e202400b84ff023a01f2014c029100915f60148c3e8aeb00a45224529805214a229cc02919cd023e014808e87f300a41fc44cb80521d8a24ac029092910a60148c44884f00a42e9442580521cd2179c02905e50f6601483d8881700a4682440780521f7a1d0c02919650e7e0148ce886bb00a43f84317805214e2185c02909950b460148c66818300a406042578052310a0c6c02911e505a6014857482cf00a4168416380521c520afc0291089055e0148bc481f700a45c840b7805202da07cc0290b2501f60148168807700a4659807c806f0de461d4005800e001403b4023804a008c4e54029805200dc01487af1992331c3e887c906ba2aa40d187b0805300ac3e480fb007618645748157062a336c01481a703460eec22380f902be2e7c4568857076a20420afc0f90b7220c41da87fa805300a43e4415780561f2407d803b0c2e16d4223825702ae21e425984730a2a058c554815e82c71f242238257005603ec01d86170b6a055c43c84b308e6145407c81a70346212440183b502bf216c43d41578f9203e40af8157073e068c3ff83070766201a0abc15f02c6163c2be815682c71f2425988110346059a0afc02b0f9203ec01d86150c42057c259847102c60bd40b3caa9077622b20b1c57d0f9203e42c5839f10d6069c1838857076a14c41b0876c82bf163c2be84b701f622120abc4b701f610a41b583610ebd03ee1a980fa82971f5441e40fd983600943ea40f981f2055a07dc3510f9903e607d81ab01fa1e5c07d80f901fa1f4c07e80cb0d8103ee07e815f0f62052c07d81630a5a0e8401b416397ca052a0afc157035e1f220abc31707760ea43d58cc50f3d052e0a587a101fa201c18582ef03421d920a5c6a701fa15f42c587c90a62102c0c640fb82ae058c0a5816702be03ec42687c9080e1e9a0a5c0370f7103f60a58427084a20fc1f487c101f91096212814b0afa162c29944258f92) (q (ReplayFast.packedGroup 6 0x5a1ebcb8107ae0c1c1ed40bf817e195a52fc3d1078e0c22435cb93060e31aa286c50d176517762ee886a947b141c298434986b625c21a3c34706b60d22281c1950a050ff61fe856e945b0a243694a0d96ea131c4dcc0c3017e2d4c10349b3890e0ce2299c5a30a650a1e143871893071fa420c40e98b4e03a2243c483090d1ce639c833a8f131fbc3c4439587de0e523d7c47d0f5d252e39b8d030d111dae3aa84dd0b421daa476c881052d21ee1cf887a8e670f8439948a78912121440a48a5873e0a5a41dc83b0ee5228e4d9812b1465219e1cb87428ef3338c3bc80f88823104409f485d87e60e622efc439086a10f42ef484d87d22e743be8c6a907715042b64839851209f436f48298062219c02e4805946a0eec5b047e7804e21723aec68f0eba0e043b5477198161fc23acc5810aee14c23a3c82306cd1cae1f783668e4f1dcc1b046fd86c221341b346fb959a29ea368c79d06f512a601384a88d9f07ec158858110e519ae33587588d97003c5f346b98e0e11c438445fd8bfa08bc10b8a028bfb2bbc10e8a1c8a9b2fdc18d802f00ba18d42a685fc8b3f110c5cf43df86b60f7a1d5c173075509ee2cf827a86af00cc1ab4319898e0c6235ac29316a110862678ba482c7063c0b1414d8842053219fc16b067d0f7e23e88a487570f7c1d543ed888e0fb2357c511114d0f8e1f187708d570a7418d803117de189457846a1845e08c450a469f867a2012349c35106a626da33dc3ad0762252a338ca3d06c119a621c801103350f9618383e48caf030c03e4633961626245908627162118c61ad89108c131824318872b05761d1a318c6af057e1c9a304c6b90d5e1ad2099c76f02661aea2f8c7f9143629ec10e8aec8bb315ac2e6ca9f082d048e54f81228adf03042654509991a1a7c37d44fb8a1203e224dc6db071b0e3435086fc877f16942b4439b877e1bda1a7c0331961079e036833483cb012c0cd41cf898a09420b3c6d10ded041e0c886ce82070b440e440eb8dca064436540e98a8e03e2042c1e70dee03ac1a781e7185a079438c86cb01d2167c0b98c4905ca1c34304849b010a17c40e7818f0322249c37240eb83ce1bdc144834f125216a40f28103189a03ac16b85070a66059c25b849f0fd103ae365870f0dca1c340c88c2b01d5040e451834f1252040c1cd870f0e36041c16082b90db62e44377439b869e24a40f286cb0e1e1c6c37281730b3606441cd82e4869f079c1a786f6877f321c38d435d85721bba1a7c34f077e0d740f3829d0a220a7c08184fb01c60c5c47744fb869e0efc368835d83ce0a7407a82d7053e05d41ae840382ea029402c805b0cf50d765a58bcb015204ec1ae80870783035406b8016877f0d3c13b80e98f82079438c86cb0e1e03a42cf817309f60b9430686090c66197c2f883c10d260bbc334883b0e190e3e4768a0d1592068454c40e98e321c3c2cf817301d219c21c6c2c1057e1aaa1a7c8a3071a0f9c18983e7069d0e3613b870f020e0c3413b838d0a5a1c3c0f386f702e616a408182ef071e1c6c55c8564871f09dc160859b0db60b94148860d0bb21b921c6c70f0626041e07481e70dee05cc08181e500a6016402d81070b921734318860d05ca15bc2cd83bf0e360e341c787130236151c20188390ee62f7c477434f8b520c2417c87e7096d040e08181e7069e30b44c181e501362c141a98027088e1e9430f85c700ee20a40328ad90ee62bf21a7c10303ca0d3c62086568fdb1fb44dc8a7f035624724dcc1ad036223623f6cb0514ce06bc48146578b0a17962f2891d034a2afa2f2c1b1034e23aa2c2cb051676240a1a7c1030b5207941a78c3f05050fb601383ec869f16a4381865685070a0c5338a49034e29fa141caaf035a067c55f410382060c340f281030506225c68c81e5112e2d2c0f3829f166626e209ac2d70b09040e14181e7169e0a7c14e83dd00a609dc0f2810308b608dc599843317fa09d40728bf082072d3c02d80590506079c14f820f053a0b5c08180a5014e0794258809b026a2ff452f843b00fa046c1f48a2d18d504d616b8a7908aa1fb401685e507d2187428880f505da1e94439807d185e0d3c09a4a79949229fc4ac8a77088e0d4c3d280270712187c53c85c70ee620a452d4b4f8612040e183828303ce040c14f4a2d81820e62081c04503ca225c05280a700a60a0c13b81e700b60a745a7845b046e02d45168b33086609d43e08b9b060a03941a881030de92d3e14181e5112e334c55e4283970a0a0c29681e5169e310644b830c969f34645c18b4e970b0c4c141cc41170a0a440f383e7050531065c282910c72228c2d481e5157a30fe59a84b6970b228c13b81e700a62e1437b48a387ba0c4c1ee85a91146196425b87e7104e2bda451c3dd0b52079c25b849d093e228a3d3c1590f4e12541284c3b969609ca61bc025029530b614682890df530ae2f98668983f127424f8b4d05b9301e0c7819902c705540b141358dee1a9438c81350ddd300e3bf889718d52e165c286e4980312dc32c88128da31c6c38c86d10d490a0e37b870f0db605cc14147018e0203a437ac66b0de92fc633586f68f0f1bd4380870902e61e1a557caaf03462c125f5c13d027e00bc6174be582b201c45bf4be380da1d9a5ecc44715092f566178494978b07ec1564bb984a22ed63798742974b) (ReplayFast.packedGroup 6 0x268a0a5c0fd0295047e5468a9b15322a1c4af8471063d03fe0e0882b00b6016405383870196047405285ff002e01ac03e80e5006e01bc1bb805f041e021404d827700a6145414887a7077a0f9c282811f0e9a074413285310b2a03fa132c125067a104c40784b906d6099207fc75502e630f407f4363933e2b244b8426584ca0d8c07e8999132a25a4564899286d709941b1844f01fa0dac4b989a11382269c230855919f10dae25981a312da25ac4bb836b0ab21dea1b1c14b12ea068c4df414b804a01cc0a5845316c909961b1840314a625841328a88880712cc221851b08ba11cc32086470c8a18842e28ae9175e01e441a896c86c72a2c52a896304cb17045d741c1814e029408e805b00b200dc042852b0bfe005c035807d05221e9c1f3811f03d606f440b8d14823b016c02c80a7014a04741c380b701be029402c805b023a30bc0538387016e005c0388403105602140f5823903820a7413280f504c20e540ef858309a611644d241c180b2016c08e8c2f014e0e1c05280b7002e01c401b87830611047604281eb006e070414f82970a0e04742d185650b061e344488502823b070414f8297014a029c07d808503d6016c02c836307ce119400b86e30b42106c5f280710c260474161840b08111b8e1b3879708310d8e0e080a5014e03ec14b808503d6016c02c803704ee014c4138465002e0d8c2d08af70682126c38045a1811e09743b5446581f602fc3b54363852e0a7c00b879708320d8c04788a10b4107060e0829d00b6029405385ff010a07ac22c80db11e2094423281de89a30d0438241c1814a029c2ff805b052207043b88d148383029405385ff00b601640e083e70f06036c1b082510eb61bcc2ee41c18522029405385ff006e016c02c878f01b609440e0850509a22ce45e041c1852217fc00b827700a61d9c0e0811d15ee1b8c1a082c30de9202621c892b094d1e3e2ff801701b609443cb8cfb0832047c0e083628f070f9c0e045a184c2077a295c29d053e107c2ff8d1483ff07fc3aa89330b421e3a281c50302ad134608f882709221344128829683830a442ff8be3002d04663c184b6806f046401b81c10a561e260f4867303e50f8e4ff81f2823300dc0e08307008a0294053805b07c60a5c08c80f5172601f4060811b0f11046605380a50382011408c84dd80b60e1c05b888682330f8c14b803700b6029c05281c1008a1d3408c852b0a4a09842358c0d00fa0de408d806d090e260c60e4119806e01143a68119014a0f8c053829700b613740ef8aaf05f601bc34f87b386c21c121f1c0a5010a070401b829116f60f8c17f8b4d114e129c0f543e38382091c02280a7006e0a445bd84e3105a083c0528307107e1d3408c81df114e10fc17d869f07c51d3604281ea838300dc1838cbd03e6070414b8045014e016c3a6840301da1e1e06f83868e9b0c1c01b88a103820a5c65e81eb00b6029c052804501f61d3412d876b843e1b6a3a6c4dd03be2abc17d841f00de1a7c10f83610e591a66052842883830c1c01b8cbd03e600dc1488b7b060e228465e80a5014e016c0f581df060e0a443ac8459008a17fc00b81c100d614043b3807d05fe0f4421f84d304721d0a2ffc0b7017e094226ecaaf03be01bc20f8379162d0f9605f8a92843f21dc10f43e395ee1e1a177c5fd14fd07fe1f184dd0ea904662568cee806f00dc14e804503d607cc05280a700b607fc177836107ca077c0378bdb16fe04621f2c58910da2e6c07a808e85df07fc01b81f300b6029c052829f053a0114130825b08d601f4201811b0fa20d841b3806d002e03041f28325083234342ff843e83ff00dc0f581f300b6029c052829f053a011413b80530d3207fc06580b70472005c3bf886d03be01bc53182cb0f661daa0ffc699006e07ac0f9805b014e029414f829d060e0114177805303fe09dc07181df083e1d320ffc38703d607cc14e880910da077c20f886f16fe06f403781fe90df01f412c811b0baa32d41bc480985f2202407a801700fa184c4064699806e07cc05380a5053a09dc130807d060e0bbc029869900b6011408d82f9101921b64378cee901b079c208441f84ba02fc518807c83ff0b2c0ff43fb98020d8201bc037067a01140428bf30d960a7c107829d060e107c1fd8c8f1019219e13f8418901b1f043c3cacd10011cae17d8325087d0fee1838b93098a0fec1cc441f806e02140228bf3053e0a741838251176a2e4c67d83fb8e560d821c8c159072107fe3d981fe806f0a7c14e830705de09dc029803704761d3420f8037010a07a425186cb053a0c1c177827700a6075c4368699172613141cc8aed07f60d14382474d8efe1a6220fc045010a2fcc01b86cb053a0c1c177827700a6107c34cc7c10d261e1a20fc13f17261d5c208c2cb0e0900de042804517e60a7c1838037101a2ee4042829d05f203d42888873157226c434c8d0903ff0b0c55e4037810a07a4251804517e61b2c18d8307101a10440ff815102c230540ef8bdb006e2aa40e441ff853a07fc4334411853a03d45c985110efe07fc4398cfb027e1d3420882cb0ea2342420f8abc901b02140228bf30fa51a66349880d0d312bb65aa841a959312cc1c443e387c61eca557c50717351dde632820c87c733cc1be83e30eed29e62198c168233046400b46e9851a09f43744657817e))))) (q (q (q (ReplayFast.packedGroup 6 0x1adc15d87448d8b04ac4eb42d785ae075c13086c3827204dc03e46c18efe108463542b985720b7a35fc0a307d91af62678c648d5701f415482648a8f151c441450d8b061432354c0a312b11a7e1d08924899b2e4c3e042af998633ec15782ad099a2982347ca4f0539066662d81988d13152429c467d981e065a210ccfb198618da0ccc199115a10840b1466b91ca2a8c0d48a568cd3275c1198aa2895f081c25785388cc72cbc0d18aba806f0a5401b421d8cc617f410e86688cc717f41178662843b08740d18aaa8cd327840d189cc8cc7085c32ac1a313b90e06361867d07021af2323c9b9041119162a08b7b0a1d190e147808e8287050c396464194fa2734096895883d707ac4af41cf99f6073c1cc463191421e7c10f414382861cda317cb7b0611189645881b112c1184e07a851107fa31aa305c333091d17fe5ab83bb074e28ba2f4c489054e1b1421245dd909220da2e9cbb30ac917362a087728b8b019c2e943178b820c5a08cc1190b52234c25b849d093e115c16e45c1893a127c42d45a18b5213842738c088ab72c04596855b164915fe15e86ee883f307c432430381e60c0a20bc8cb077624c2181c09506050ffe31888b4867301a419c4333972e0bb20a7c16117c905161b08c9d0ce20aca08cc119061a02143c481e90af605140ef84170c220cca0a2c11903d20c3418981d3028a33b434f870510ae0d9a0a2c57f010a2cc40bd869f028a1cfc272817b0e0a0516189836117b6336413f82a516fa01f208ccb330b5a0bac2fc814f02a209cc4698145023215c4199c4e5083d046655c865911a612dc24e830d062634440e285a1066e0ccc00881190786106c1ff45a1867a1ba420fc4b10b42107c0d2847d08a6123c5cb87a4838b0b2c3d941458b5a12dc24e82eb029e17e40f1830d15720c4c3b981c50b7630c4430814506c21f2c08c834f08360f0c2ee446d8b0211b22d0c911156e06a4594459582c607922bac5ad0cb1064e0c981e880a30c04028454d916a26340d789568a6306a455b452b85121bda1fec3fd00f9143e256809703bd105e4938161177a143c13941458d522ae40a241a5882e22cc0d881a512e5147e0e8850b03d214740e286690385146e02b868e8a170744317450381f215d428944dd80161efa269c66503d112e60f481f30116077a232c54103d9114e223844d1651107e56e88f703522a9220bc98d116a06a44b3440983c6225a201c89303e50e5e0df81e886f3075466f436b8f3a298a131c2d304c50ac63e68a6684cb02fc105414b850a28b20a1c3830d11047e4b1812b13b103964aa812b1389023e01b803104ca029c5c18059070e029404280e5053a07a431c845b086e0ed4047811f0ad632840a1836b05b2105c08d854700fa03b407a8261072e31b40ef411f8eb602d61978704811f00dc0188265014e2e0c02c8387016a029404280e5053a07a416c8639046e116c1da8361023e32840a1836b17b6077c130808f002e03043a1411f86ce047c0a5841884cb02d4414803681cb02d401b8639046e2e0c1da82910c7200c43ac87f1180a1d6445081e901ca0294053805903be099415881bd1755047e1b0836710ce2f6a072c8a110ca07ca05ac0e5014e029405a829d006e07a416c8639046e116c21b83b5023e15ac1f480f510d601f4060885c86d724dc4f18ba6823f029c08f42e58d82287a072c0b5006e07cc59986aa816b00dc22d843700622e0c1da852f016a1e240f480a7014a0b6402c83e7070e20fc2ee85cd0eb502d601b8361006214bc3c480a7014a07a433983070a8218e414883dd05b208dc22d8435170601641f38387111a1d9c03e801501ca03ec3f882b10169052e08d8797029509961c382c30fc5047e052811f07d102d601b83b504ee014c1618b3f0cd612cc05a4037806e098e16c81e98e9a07a2099c507026507065ed83788267269428140fb86ce0d841fa879a806f00dc07d81c102660a74184808503d2150418d86730b4a0fa4435881b086a07fc19b841083ff2a3c3a341eb8256274a0e0c03703e603ec0e080a5014e016402d829d053e13740f58541061208ec527826304c201f408d880d06c20d9c43484870ac62d7a0e0c0fb006e04ce296830881f703ec09981c1053d04ce07d803704ca07fc14e886b03e607a42a0831b02660cf41658643065d04ce0f485410d960c6c099873907de0d9c3824133853a209c3c485a50b2a2ae4288854d07ba09dc1b0875102e60b94305865506d604fc099436b880a106c668876f0e92142c3b6436387061dd21a0c4b70cb2338a132c1ff006e1d3a0e0c1c10b521e220ffc0fb006e0c242978788838303ec0f941b5805e04e409b857c8297189403e411f80b2021428880f510d61dfc2d7807d163a0ff208ec1b508e217a4331851e821b1a9408686ee81ff0f8435f40fb80b6016405380a5023a03fc14f82970a0e107c08f807d16fe01bc07f829700b6029c0528059023a0a7c283841f023e01f4076878701f5047e0ac827503a22eb45fe40fb80b2047405280a700b603fc14b841f01f6087c01b8377010a0d84396873706fa1cc207fc11d00b6016405380a5010a026c01b8277041e17fc00b805f00d601bc03e837703820e1c41580ff053a03d413080cb024a014c1f487c1068207fc20787bd04ca052c548811f0e2109964db89b506c6) (ReplayFast.packedGroup 6 0x2fd4504433184ee14ac332828d0e3104ce283853310c61384273830702650b562e987bb083509be1268253148e099c3cb8bea829f005c12084eb110a053c271826f01b610fc5f5832d0662105215fc57904be0b5215bc5a30bb10ad635b82b70d660ad435642b7856e0afc39244a597a21fac43d41bd802a00340de84a48bc304ac35244498c8624aa15ec5f318dd01ce15e8a6515f201cc0d18aac80e72be457d807303a22b5c0e689810bee2e2432483aa80e71a6415e8a651302009457c844900e62b5c579821f15f620f41aa807b0bc101ce3f2890100861a6450389810cde0af45328af9089232dc579821f063604ac04d80728d331a643f289008d331f9c420802f17ee029c34c47e7857a094410789810cde2be415e8a650fca24045fb809b15f60d5461b47e595f20af40d78a648fc70a4c0f447cd85220f4a337c06500c61f3457a459d85da01ec30c42bd857a2bac337859d12011f3612a8ad68cdf2bec15e8aeb00621f3457c866f0966062421981a705122ab437c81e117f91f36042866f857a2bac57c8bef034e2ab22cec1b115f10af65c18a0715e626040958afb057a24042268355177e187c2e3801a857b18e457d8243140e2be4221898106aa0af4328861d0f210af61218a0700622bcc4c0812b15f221040c486a5086a0e44337875f0392167415e831a8ebf164c047466f87562b5a2f7c1970c8619ba2e1c20f05e6087a15ec0a50ebd01ee03185ef0b862ba4654807b057a05923e1c02b0f5b009c4a9414181f214a461a8140870b0f741c287c08f4f272c1d48a6c8f4305d402d8059070d1dbe2b586c316e21dba323c29f0c8d1e7e2bc889e8deb0a7c5d4829c8c8f15c4289c7c107d216ca27fc5490ad1136e25281ec890b119c03e42d98392070c21c848505b2055a1e4c0d700690f1e37a8646825b04fc09686a4873b0ecc1ce436b8966182a12bcaff07462c0a0c1c2d10a2503be0778137105503be0f083c90f3e0a3c63c824706d603bc27f8b83024a05e4169809b04ae01f402f8183078e0f46200845112ca136c1d389af034625720c1c3c905a603bc0bc825700be0dac27f807d0f3e091c5c1812506120f44200834b03051e7e077876386d6037a1e4c36b01de08560bc876281df078406a80bd0176300c14d83e706d608545c9829b01de037a1b5c02f03c21e8444b82e90066003400582d30f3e1dcc0e38cdf091210e407c83c9087a10d41b587ad0f7d0f260bc83c911e51e7e0f087a105d2003416980850f4e1e7c1e482f905fe1dc407d8361176203e23cfc7a7005e07843d0889700661a2c46a806307d200bc0f087a1112e00cc345852d0f3e1004092834a8f7f334c1c747bd852a334a3d3c02f06251e86017830c8f3f0a5406e46c78526023a083c1070d8d1e7604287708e7b009c39e479b805a1f9a1a4c34915951d5e06087568e3f074428f8c30809b0f2c026413d807e0262025c04b0ff504c60ba813d01aa035c3cb412d825a04c4451412d9436265c0968b368d13168c66686890fbd1c761ee8cd30f362bda373c30107d1181e0ba89ac81ef021407b871c88c7212c259864a82e7118c68740f7810a1be4373871f09fa05cc26b8606809b013407b44278722109c1c882d08ef709743bd807c8f3714143c6451384ca09d2264ccf107d1119e1e3883e879f0f3c23384c90a2511b6666846c8f2f13fc36145d388321e5c20d44f798221f0c21342ab8a6a218c27b42598efe0964182415d88b2174a035c06b02ba1224155432180ca0c823c9c9e707522b120e0c1c10c891b7664a888b0db90ac624d821f17fe0ac219bc06d066d1e3e59583a716311e1e21987e482471f2c091478383b221e23bdc06b054a32fc132422184422d12177c5fd0f260bba0f3c3f703cd1dd6054808b03d11dc638287350e2d1dbe2c385648d1b05cc0b8868c8edb06d406c41958872065412c81c914711dae1a8876a88db159423685d28aff1a942bf871a8ed70d4c4cd4759947e0d6c4a7475593d20d6c49f42d585aa1e7a3a8c9e104422aaa3a6c21b046627723a5c8c9137617fa0a7c507029d0e761ce89d08a7b14fc29e43e187c21d2a39cc8c70da328740d789cc86971e941a9834a84df0654137459f85f61b42194c30d112e046205cc0b906510eae1aa859e85170a2c1d54095812a30e2074c2d301d1077624281dc8b231644528458f867a163a0a6c2cf02991b4e2d18a828bd30de42f446a1895a0bf639c809185fa024218ec717063a1a1234dcc2f027909c65ce83e8829f053c13845e98bd203e2116c22d0e090e0e2ff88fd035e2322061c209040e030c5ef42b18d361b4a0eec1dd182108b634283830e2d08ae5db83e8844f0ac41158227045a2732113c227044a276a158c2b10d4229d411989ca8697009c1a5474986120c4c0228bf2845708a4111822b14411d1e05f82048e8b1d143fb8cad13a5198e3318a7680e3044c038474594361e8453d43fd878e0f141fe473f82b60dec446409181220dea16ac2d504091ce600b809111c11cde02480988e6305dc1c3472d81ae2f5227dc50d09f51ca636184dc8e230f0c606436386c61d72380c15b02a604ea37ac25d04be1aac0ae807c8d2f1a5c11886e392720684569469784621a460d781a311e90df60d188c086c70d8c348837d0d2d0db61b6830c8123024456846b78e52)) (q (ReplayFast.packedGroup 6 0x94423680bf05aa005a060c00300760a6c04781e100b2065c011870507d2008c1838003011e0ba416980a7014a0cbc16580c101c634341bd850d03ce0f32060c41b01de1d6a01dc023060e000c04782e903c20b4c05380a500b2190c06080df00760b2a06fc053010a1b5438381090e110306001864300460c1c04782e903c20b4c05380a500b20d8401dc77307d21b0458e86128047000c04782e903c20b4c05380a500b2016c0428309112e008c3218293026a18e406f87c10d261c141b0817300e217c436d40238006023c011829519a6008c001808f05a6029c052805900b6030401d872d0fa100ee01180c101d6000c047829503c20c2444b82e905a6029c052805900b602143d0812d0d4a2fec07b817301fa09440c484370a060fd401d874281fb02fc21280f18eca1d9a075c003011e07841848897048e1e8435280eb17f5030634980030046083c06083b5048e1bec3d08acd03d61a92060c003011e008c14a830905f21e741b082d3014e029402d805f010a000c04781e1061205cc17482d3014e02943a180c1079e0fe2011c0a5014e000c047863905360ba416980f11142008a078c003011e037c3d086a50c7207841848897014e029450680f106c20b2c07b80e5043a1b52072c0e5149103c6001829b0a4a029c052808f01be1e840f08309112e18e407882e905a6016402d848701fa0bfc57b40fd8fd22bdc17c888d00fa297c5c082d516cd03de1b082cb0dc2064436440f18d4a2fec0838745141a17c206fc08f015f0b4c05380a505e5008e011807186160f1a02fc0ef0fa1008e2e186da800703c41988003131a259c0d189570e06026c02d8059014a029c19880f109ca000c011897f131a263c259896708be111c3db80df13220c1c25e89850712261c02f897900de1dcc41d80170a821bf405b85dc80bf11f45ca864c804b12cc53840038662139404d802500e2000c02f806508a60bb430f85c700f202bc02d8059014a029c1988023002e03f407b80b7024a092c08e8765075e1f140f0849b16d504762728bdb03860d8457e81e1056903f607b80b70c721c0c12740af88a602ba07bc825108d02be04d8a8480e3139404d80f6804b139404d80f70136018c56e8adf088e12cc542402381e20cc405380a500b2016c04d8023060e0094057807100be005c05f87b700c620ba038c4e500e21e6406f80f788a6315206fc98907622642038c4e513523154455402586620d8408e40238662029c052805900b6008c0578b15004603c4198805900b60294053809b00e20092057c82500de195a038c0a7014a026c1318189069e02fc220801700be01bc1b08071131a26144c789671592261a038c085013601c41af8b0d0c4e2c4a038cb07142604ac22840258fc222ac05f801700be01bc3a98025026629c2012c02500ee16fc2e386210ca601c455a8b0d05ea2c4a038c1a310a62ac2011c33109ca03c4198802300e22b7455a898d161a2ca4582846108fa1e6459580f70ab2112c3248b230c4212ec5d78b19077a1bca038c331013601c44bc898f088612cc325864c80e30cc401180a5014e016c038882f017e02bc06f89ee815f0cc456c809b02560fb2038c3310046026c05280a701e2016c0318071161e215455b803d017e009c03b83230b7e18845d783bd01be284c05786f31635037e11e80de80e311f4231402380b6016405280a701e2008c107808504c602fc03880fd02b21d942c58cd7044d03f610782b319ae037c11340718aee160c17584b880470cc407880a7014a016402d809b029e02fc00b805f01fa008c06f82410fa2053c05f80170d3601c43be81250136017c1e8414f82aa1ff40d1885081fb2ca44c78c3714e5008e011898d01fa29c2011c8ab004630dc03b8a590b8e194c1d5411b88fa0daa07bcbc710962caa078cc7b014e016404280f713c6074428f8cb70b8a142c1758bfd04ce09ac2bb843919aa03c207bc11b00b2029c58e8c7b0662029402d80f7029e0d9c1b0818d173a1f040af8c0d109a0c220c6c0bf04ce1eac00b415f86f60c9c192830708d6080c2d9843e829f0cc408ec4e50e0903de31783dd00b2065c0f080a50c8a046c63d818f0662029c02d80530f3a0d9c372814f0fa21c6420984fd023a03da0a7c0a700b2065c32280a510120cc408d879d033a10ec3178c7b00b60d84446807d08ce0fa45c083670f4216c42e985610ac6057a08dcc7b014e029402c805b023610ec21b819d07b2105422d84e304dd04ce539895714d229ac259831e8237016c0538c7b031e0cc40528053082a046c0be873b0a6a0f741f3883f036617ac2e78133049e032c082413380b61cec20a8c050a0e1f54627833106ae16c208dc415010a01640538331163a016c099866503d2278c1c68c7b014a053c3e8824b017e005c2e9824d03f6063408d8cfb0586095a126c0bf07ca08342bb82a90a6e1d9a0a7c4150cca02144f181e918f6029c052805900b60e1c05b814f0faa09341378776829f31ec05b814f0e5a0f9c317441582661b6a1c6cc7b0b4621ec2c089ab0db504ce02c80a7163a31ec19880a500b6083c33284d303a218e420a84290f42089c1c685a3026621ec06185490ac22b9c27283670d450e3610783310719105602d8059014a029c1988b1d041e199463d843b087a10dc0ce87b907b2037c1c6c7a1071a) (ReplayFast.packedGroup 6 0x217c5ed4075818a1e4430c8ae90c2e16d430a85f5003a01cc0568075138504162e38b4516ca2704095801a8057091401e89391242000411b833d041e09dc18983dd1276110c3c8861915d2185c2da86150bea00ac3d48073015a01d2078cb4703522b0c38f8ae31742267203ac4b306d610ac216842f08ee11e42aa847303f207dc27e8597059a18f202acae30e3e2b0a004c5c70012015403a40b381062d02058c177027502561dd867b07722d72041c12f025626f201ec003007a028404782d305d20b9c18383dd0062062421a864300a609dc02e831b0afa042c041833706821192041c09505961b8437f8681059e108c04180e702e2315a050c309013f00c4022809d8006017201ec031031210d4001808f05a6017418d803f00820b9c03e803d05c619c201ec08f05ce0b4c0188189086a000c02e8041007e01f4365831b03da1a8433840018002090c4a88a3f000a233c01e851f035227a201ec243000a00044678245017e28fc22289f500c607c2003c0a317b100161218001000a28fc1838a2308ba091420e8a1f046e281404782db0c8602fc1078c0513d200f400389f512a20a8c25e83530f4a018c30a861f0cda0d2c62a86210bea176c30280b30252027c17b81f5090211fc16385530299001e0008243000a190c60289e9060e288c122841d046e02c451382f50c4203c44a840058002091412187c68003091412180bf0896001c1ad8027000a15640008333085500061228243017e001c013835b08960bb41078245048602fc0028559013a001c013835b089609dc30d86190c7e01ec26f8515000212cc12484c90bfd000625982450486000408283070bfe02842e680ea820b02fc1d88804800f0004121820f048a02fc002823712860d44003894100de122c2ac844b0bba0ec4075894d020a10ac328861d177e22bc1838541038d041612184b3129d02c65ed877304fe20c2050c4b313e502762178245048602fc22580050ab208dc25e894306aa124c3288027199500061218347048a02fc0028559089600044a487a50c322ba421584b3144900061228243017e00142ac847b068e083c0008859013a009c4a7409d897a1564225847b10862c8c327863f08de137a000c245048602fc225823713fa280c23d836b076200840008a0111860c1c4fd40078ab2112c23e81650c922e242fa84bd037500161218a1d048a090c05f844b128e009c1ad82ed0c322ba430b85b5000a014c3ed87dd04ee0dac259842d08ee11e421584730aa2146428b863b0b920412002c243128e00144f888c7048a02fc031844b03e100161218947118e091405f844b000a2f6c50b806503e100161508243128e231c12280bf046e27e425e87db0fba083c1ad83b7000a20cc50e40058c2a187c2fa85c703f2001c05880050166308c04e80a10bad053e3808426817702ec3b1413584b60c62099c771010a0162090c34309f1012e2c6804a820f161c083411f8b120afa023c0470e45047610786308237157c3674109889a182a048c00b0121041e26786aa81fb17140e340f18c2a1e9205fca41148603c44ed895306b62b340d781ad0346234450a89eb017e31e412d821e817f1eb4521844d12a60d6c1768615171202fa078c0f111a203f44f581a9148103f638f89f7148611344a980fd144103c65208a43096603c207ec7c306b61672078c45b086a03f452080311486110c3f9800303da07cc1a887c301e20bb44fb86170c321c7c0ea85b515d227ac22f81a708e6285428a82e706361b2c2be81c90d721a5417e812110d228a207eca4306a2290422d843501fa27dc38f89eb020e069c50a4107810a0c6c0e381e3011d03f65218a41088612c4078c47d0f86182a075c6fd0ad902fe0e881cd0bee27da052cbe9005e000c02e804506361b2c5fb80a716de037c05f81e901d606fc05240eb96de037c05f81f30cb6072408a8b4904fe321466c858f06ca1c1205fcbdd017e072206fc0c10bf225bc2bd84da818307cc0f484a303bd02960e48489017e07cc1df80a4817f10f421a88930c5213ba053c0a70006084c0da40a7810a098c0da40a5886a10f44ff84ee80ef156c5848b030aae2c1a030c39d1001017e29e82de80b7067c0d6879280b31c14342837f0e1900ee1b9830880730dd40ee83768047069c0d68a4a8007000c04781e100b2016c029802307ba00ec3c285ef1706062431c82370f42110410786a500721dcc0e2403980721dac172805f128e26644bd802b0235017e042809b0f4a315430a80630bea2a9c5708ae315aa27c435384b30d9900e604d803900be25441dd89c280bf04ac1a984a913e900e604d803906b6009c0958129024e0bb406286150c3e18642fa85c700f601dc00289f713da018438a84308073017c4a1894f127e25044a984bd08be0d4401c405f80560eec2b9897d0236270201dc0230006023c16980a7014a016402d803b006e14b414983e70db6170c05f80f10e8d00ee0118003011e0b4c05380a500b60fa402f802300b601640528003011e0b4c01d829b01820d841b383e903c21dcc0cb82e90f42037c2e9832d01c6343427d40df8006023c16980a5014e03041b0836700b601641748023060e078401d819705360fa43d080df0eae1a9419e820f002e2e041eb807d0c46162439f841908ea153c3cd8acd10b2047c61240df88b2))) (q (q (ReplayFast.packedGroup 6 0x46449386cb041104f601e84c7027a16940a08413104213d4449814f185207ec3da8611162a1c120a7c03d098e04f42d2814117f2158405c882118ba053c0aa820d0b4a158405c851111261c042098499007a07a40ef87b5070a0fa42684155801e004c02e8118829f09a4234819d002606420a0c4ff103e04fa09ec03d1042100a07bc1d50c1d00f627084e709d2168c01e8549185203dc296852302820c5c4d2837903da22640ba814e81ef00f463084e91852152407b8b7711320de444040f7807a138408a854909ce02c443880f703ba26945fc81ee81ef00f408a80b11852139c43183970a0100f607b803d09ce138444983e281ef03dc082c003062503de01e85a309d2139c270889301ee04fc2b086f1028103de07b85a3093204146858b6f06ce13a444c85a304262e3c099410581ee168c2098561017233fc09940f7903e168c24c84e709d216042c485050a02309c2838413026e04e46448899032e05840aa848d066a2ccc046822c807b03dc08281e9027a07a40bb84e909ce061c29685250b4602e42b0813f16de3224126803d071d0416296852509c2139c27485a3134a02e40638561027e2dbc40f889905b206540ef8065061d03de57b852d0a4a168c24c84e109ce13a407b8297020a04f62c18cff0e8204ca082c5a30a4a2f4c05c40f7978203d43578b93134a33ec05c87d704e9031606285bc812b19ec04a8105146503961f98164810305a41258bed078a0fc405c4059804e1134651404b826202c200ec003006900664558019033e06b44b9401992c2069c4aa400980060c1c18d808f00b20a3c14a8001041e007417482e7003202040f685410eba0cbc3d182cb113a07dc0f381a3009604ec13186a506a20022040c673096e0d0424b82cb01ee1c2437086810d920af4040401993520c6c365833d057e196433984b7093a04f463c8671151e06fc0f586a500320ef41768acd0c2a03943108baf0cc6256c09589ce857f07b42a0831c856b25843628a7e80b3000c02c42638f4622740d1875480b3023c174830700b2150432c81ec8283098c0a0418384c6060a159c2630949053e131814e8263098c09842a984c61a22137c2630ef501c6131807084d7098c3c1426784c61d1a132c2630ed9079613181e484af098c257425184c617a2127c26307f9093613182f28497098c34f424984c61ca2122c2630c25090e13186c2823b098c08e423784c6165210ec26304c9084e13189b28407098c45341f984c6121a0fbc2630ef107d6131856e83d7098c3b341dd84c620520edc2630a4d071e13188ac8053098c01441bf84c615f20ddc2630a5106d613185388367098c265419784c612520c8c26308490636131840682d3098c1d0415784c60c2a07cc26302d1031e1318156816f098c05b40b984c603e203ec26300f90166131808f05ce016405c818d03b6031a0c6c263011e0b9c02c816906360264063c07d018e0a4c69240c784c61b2c04782e7018e0a6a05cc08f05d202e2063c3e70ecd016618d808f05d201643388361090602e625b831c815f076459a401d811e007405787f4803b098c0478295005e0c1c001801d02b602e41f48be906ce031c33b805882e7000c06c417184c621120b2c263090904161dc810482c70aec002415f85d614b42b541598432086c05f415584c6056c0e984f6829b0b9c14f40cd819a0012097c3b1076602fa094c3bb119903c62a081e8807315043b98038800b287c0028a1d128e020c30c8ae9075627c438f8a1f143a251c041861915d20eac4f886170b6a187c2f384b306a203c44638005008611344e68c1b091e10ac0d6820f03a210b42a78a09033631e423984330876096c28a84f1043d001650e89e1025203c446381a71412001431c412993c227340d18a1c81e304a44e68a1f089a251c1ad8bbf0c3e171c078412982fa1b42085c053062504161db80be81fb03f4001873881fb000c4638a1f089a2efc30f85c7128e03c65d089f10e3e27840d48a1c8167098c07e40ad897e1f62041c4470f4901e623e810880eb15842b1816280cb010c02ac00317e500f63f18196805716a4339401d811e0b9c2be401b800218e2004cac715810006015801b00020154122800916ca270c09586be8013007402a8009048a15cc28d401d848a019400d800100aa08dc1078277003a15cc09589c1083a0f7403a401d848a00040048055003600f4121823700ca083c20e808307ba09dc03c89c10bba0f0c00e888900e901e604d835b00f2171c30f8bbe8107020c09f86a4807b00f41864065807a0c4a00dc02b048a2d1c1a8802b048a2674122802b00aa2d14419861f0b8e006c5a34055807a0154122802b124101560598351007a091412180010012015403283bb11fe0a8c46482af0dd90196000803d048a01941dd83b9126901960598009000200f41228243005622f446480ad12460d6c095844d00ca1cf2059c245007a00ac49d40ad87de32d202ac237048a01cc015c3bb000100761ca80150ec1002600083bb00020ee400082450486002409f80b30d49002612280010056107419e87910c3e04142e3800901e1006e5d081a900a900261078245000208dc03980ad0056107419e87910c3e04142e3801d007a09dc1b08313061a0f7403a812b00120ea4031801b11522d6457286fd07de0f0c1b7840b1106) (ReplayFast.packedGroup 6 0x1c7c2f28b05025f1e145c18b3e82530eec002411595c203ee5d0899881e3083c566408d811a03ec4738571011a042c4738cd2811b0f7407d805301e216a429b88650b821c6c4b786f7011a0b0436d408d8b360234170870e81e325bc0788ab9022a104c1df4115810a03ec284868d01e20f740948307040e0d9a078c307026615d407840fb883e25bc08a83dd01e625bc042868d083e03ec1f489270c2204a637b87190e363244306865f09ae09ec372411388a61e4207dc96f022603ec08acc2d04c5044e042896f063607a40eb851f015e0c1c20f837b02660d9c1b08a8f109a202207dc0430b520aca011c02308ba1da207ac5710c220c6c07a40ed805e0452072c3e90499030e50c81590291025604a80c301da06bc077409581ca002404a874313ca02bc02187fb01f6044c001812901720fc436581b28253000c0de41138812023a07dc009061103be097880481cb04bc07281a30342063c077818f027903be40280090252086a076c12f082d039607280c3001209440d4818f0436030c00482510352345a072cc19000d030e09780c2816f059451a409784ba2832046c2810db5021e02c8bbf116901de1ae871a809b03941cc404b93c6234a024c30700ee05d43ba807703c2225c026815b02c20124043808d00960d3404b80ef19de076c07d8132812f0c1c4694077860e02dc0f9809703d201dc076824300560d9c616898b0e0903b60eb8118816f025c4b7804d012e0c1c0f681d7109e0d344694097970603b405b804d022607b404b831c82270ba40f1811318e6226432c873682270fa41e1857508b212dc670872f103102de0f481f3016e08e4015868f053a0b5c05ac367016902de015829e80ef0c1c5a581f3079604646068307169607cc43f81ee809b05dc02685ab0b4e0ba40f7807d0486044c03b86e7078101de279832f06ce15c403b870a809b0c1c0bb80a9016e07d41248293009a0b4412183670382196409941c183da07041b142498c5207d60f7824307d20be41b3813283df0f2c1f4403f813a010401f801100062fa412481ef0f8229742c481f507a9099e00187f48333096c17382e9033106ae0d5854c84af00bc26e809c846b095c0468266817f08d416f80bf046222fa16fc22f0466239211ac005146e08d446c42dd887a130c2638cd485b30044006809c8373237449781b911710b56000829e85a7272400342cd851a318a145c68705161a0a0c9c52f03250b2e173817a837f153c0df42bf8faa1f7a15ec2c501990ae65db81e884d31b740b7420185ce01c2062c0e70189072e21e82010395098e669810a84a322fc1dd88e4849f0b0c5e2849a83cb05e40f081e4849b1f0408541ab8c4a06b40d588ba844314fc15c421b8dc619aa10cc2e9011d059646581af13a5044608880bf000a086c501411182222bbc11980728223086411040f582ca31c2079cd1116a90146079805080cf019c08840918026024201bc001006d03b612380dd0cce14b41f487cf112a03bc076829b01ea09d42d38499190a31ac67e889703c60b5c44c8367186a0cec1a2875c81031e7c666856b01020fa41ed856508b21f5a08eca3d0239048e2d381228237147408d4245888e0daa098c13110e105c61278170827b04f41dd819e828f0b74432413d828e09140d6813c833f001c0cf81ad034e27120cfc9d7033e279a125c24b14760e8c517424b8772223a122cb731545084e0ea81c90a8a02e207cc0f90139033e35d80dd019d00960128a72841b042c1d98006841308a41118004840f21341b040cf819e0012036cc7500da01f2102c79504260ce4408807c83ef0f9c18241f18df2021433f416f97ea05ba0f7c31b193e1f020f5c0cf0701079e0048282822b045404e407580ea29120efc00317dd076e0ed83e8837b0ba40f94015802a06f410541c397ea037400341bf89e6325405f410b8216242c2d98b1f03862acc0d181be83872c7c59084b31746111c085890b0b66116c537854b0c322ba43268adb0c56095431941bf88b629ba0cec0dd0009065610286bd0411064e17485ae832308bc11880be830723b414f40838c9a283c2fb40079426001c2598a10800f25140038a1080c7018c22a81f0800f020c30c8ae9000e284c1d5818313de010c41a8a0b00de32e2003c0071189060e1a884b3088e277c0d189cb006225143d2861915d21cec05f85b71411017601885bb00b905be06e80be82d3009c010802d116105960058011032618d20aac2f9012e12b4122414d82de20d20a3c147165504f60d38a56822b00fc02082488187274c1dd8a9c817708ec1378a0c8167045417381e10166153c12d80ba816708ec263887d01860a6c10180b2817708ec05d81e105ce131c149825f04ba30d405982e7027a1c040c1413d80062fd461988e311aa11f41a888590f162da208ac23b053e08ec26384e70a4a168c08a825b03d22694045839f03be152467282d8822b0824061801504a104460e981c281db00f4263813d09da045440f86370416081c0768111029a04fc20985090a26144467e8132829f0f74266414d827a13b408a8111007a0a7a088c4c70416044440f80b082830f745eb4115985204f4276803d098e050408a8b77185204f42768435007a053412e8c1305a1045608a8c29027a13b401e84c70282164c37a41419126191c0f981e903a2)) (q (ReplayFast.packedGroup 6 0x2a6001822c8143000c3a4409b8006050a04cc0031295022e00186ca8113000c068408580060c72041c00319c1019e00181f2809f000c0f6404b80060262016c00302f500860018684802b1a1c001c105002a045402480030c0e005200ec56b04d1005600e8015020a00840568666803b0084016801d002a09a200ec003002a0074025876b022a0c4c235804f019d012e00a80031796007424d802102f2078414981c6803b007400a871b0d4a0b1436d401d8006017402584b30d3900560108083015a019c04580150a5a03ec2e580dd17ea182400240158116168c03380ad0106000c0108a9f0fbe150c00a8b83030a028400786090732286200acccd0116019c00a810108d6168c0ae4015810a020c05680150e2e022c3ef85430b462a7c033808900062f2c5a5873517a62fd406e839301fa007406482150561022e056806700060084050829e81130084059825b05520a6a033c083015a0054010808500ce05e40f082e9011202cc11a82930e3205bc26c86da8113000c0568083002a019c0bc80a901122f0c0108b4b0116061c08a8313086609640fb829a8117000c0568083002a019c0bc8bc3010a1c5c39a8bf501ba03f4001801f01362354471868b0f5e12cc1518a0280cf008404281e9053e12e404584a70b0612ac369401580062d2c010808500ce03dc054817903d2278c14b81830b0215dc2a18275002a084a056c02d0041020e0018bcb0042152404187cb0fbe1bd2041c0031796008405983ae80970214358819c805b0004016402580920c32010c02100060c4c18680490c0d0086010802504fa1b92012c0250042000c04181e1029622140258b910585020e2698025804a008400180a11859012e02e81b100c500960128021185a05e4175857901061ba2012c0210006234c2f280db0cca126c161828904fa09b436f40218042000c07080f5004a036c3328b6b09360b0c1868b7b112e11ac28381fb189e130422b87d4804b03d40568025035e00840258add09a602b401281af1652000c0e68aa10355012e00180850cca012a070c0210006234c06d866507360382010c02101ea02b408484b30a610426010800311a603840d285e1000e062c01984910f1d03d6042871681c3000c2c240218042021438b80e1165203ce238871881c3021438b809b09661c7c229835115ba12a44c640ad800602b205dca75035e2caa010c0210189020e0018c3a80cb034c0b1406380c62364032878517062cf2032c06311b201941a68c33167901961898903123e017403188d900ca062c0708921086e0edc1d3891b1232325c63e88b7122e053448a4065923e0d4402e844300c6236400287910c2a186445b80bb17122ba404188f90a3e1792031c91f00ba068c47584b302fa22dc031806481cf0d4412240e396aa342c55c85a50cb203cc0998413081a1a9406e8bf5000a1b6c1b083fb0576327437740c58ae2070a010c02d0042000c46940ad922201fe259890e805b038c010800316962f2c09880f5005a1ef40018d19053a0e6c274871c805b000c47186a5010a1c5c13b8003096612d4016816b015a05e4054868b00fe178409380c4815b09dc34580e70bc202b437b40c5859e031207ac6e501c700840018b4b179604c414782910236038c5ed810881c7021414782910972038c0b3402180062d2c5e58131010a04545bd80f504b618ac1568717051e23bc01084b3123e06bc54040f58252000c5a5811516f62f2c23581e502620c4c07a81fb010a1c5c61688ef16d504a60018b4b022a2dec5e5846b03ca04c42af880305861fb208ac003061904260018bcb16960a7408d813111c61a2c68c835506c21a8a05dc109022a09dc0018b4b017609dc13985790cb9045600180a10213000c13b8b4b0eea07a40a58839185a05d42af88850586000c186808b015205d41898b4b07ce04245bd83d3125a08fc3798a188213000c2c280030bc9033e0fb8661019d03ee0018b7b053614b418840f5973a0f4c1f440db857e03662748c32819b00f406e40bb8cca1ba2050c1e118810196032835b004e042423e814911f101961ad805d10660f7c30a8621035e296c3158a7719560da42b687b080c7018c02e81af08861aa4542406386b6009c1b0810908fa095447c405d80ba29fc031899906a62b340108b0505060194104402180c600840048749133200b4031805d14fe0d4c566820f004204a4177875f168a1b2c66b402d93320d4c02e8a7f159a26641a980a1005a033435d40a180ba018c4cc835314fe0084566820f01b100b602e8b4313320d4c0508129168a29fc016845500420bb456686150c3208241778b8915d22c140418ae10bbe304c16580ba8143018c4cc835300ba29fc0108367159a083c132406380ba29fc48e80a115c2018c4cc40a180ba346405080211719028602e8a7f123a12c45a1844f06a22efc30b862d1332028c1c5405d968604bc5828021089a0d4407d8031133202842588b330f4a1864574864d15c2017401581e301e9028607d80a1004207b407d8307004215040f980210d9600c40978b05059a1c0c3148b4501b604a207dc12f160a03ec570871f0bc903ee2268351123a2efc30f85c701f50086010800312390086010805316862f2430f85c7027a29fc0d08abf022a0526315830c827b26640108bc90c3e171c0298ba115c2) (q (ReplayFast.packedGroup 6 0xeb400180ed164d000e01c8003041900c62f6805880371c0c01c801b0062077c12b820d01de069c4f24031803600c40c4843503be0b64045809d0022006404980ad008205dc0814039860e00ce00c85410045002e00c800b007a0c4c11580228017002c01484130ac600f41838c7f0032334c06080c501420b9c01186db095a0dbc03885f080170c340148413081a1584202803d062a002c35280df06121b6c38980230a8200e437782af05ba00cc1ac4039821e17445e7403390d60fa2004c009019d00b600481928057002438b4029801202a2011c00901090066004804e80230024033400b80723362004c0e30066008c00880190016006c16c86a50b5a12dc24e809104ae014c19e81ff0e3600240308acd041e0b14069809a801700cc011801905ce16b425b849d093e078c55c8091005600a40008361061a05140c2818700d2002c006843711360c140ff821d18060a6a015c0330046078c3934029806600a419e84b102d2238c03c88d48053008c00c85ad03c62ae40088199180e1ad414784f304d1006601181e30652008c01985ad096e2d8c00c849d093e004404882d9011607fc6348029060e00ac1f48147083e115c0088bf5033d00ae4948c6b0dd100a62d684b7093e02442ea88e717261ba200cc0290066008c2d684b7004e2d8c24e8b330022024419e82d9011607fc63480070226187c2f380190e0600c404f814707ae1d3a00cc00700221a9400c88750f4e034c41e402980a6008c0f183288047008c0478313005214b40244029802200b4019836706c210641fb8023011e0c340148313065602441f482d5053a201c17f807d0096011c0e9824f01f5008e008803306ce208c1b0841907ee008c01580e5014a046412b80a3000e00c400c85e1050500ae008841f0385008e008802d00662ae419e84b104ee30b420f892900be14542d4802b028e239c63f8267060e08dc02d879b033e008c54a405f81220192024c03306ce0d84008809110ca051c20c802d011e0fdc2c8830c802f156438d401180660d9c20783610122005c2d488651802004416c889a802f00cc02f8313009201fc1b0809106ce103c66c83e9100e005c63a806d05ce02ca00bc03306ce017c18983e900922ae403f840f06c2024440983fb0b5a0b5414e80a70d1e07f400b405f80fe00cc1b3840f05b208641fd404980fe01245b18219096d01260198ab900fe09dc1b3840f080a1e04189830d16f62eec44b840904d601245b680f709aa1bdc38d807700bd01fe01987810122023408c8313016e0ca418681e300fe3032065c8e30ab2031e33586910435030e3638a78817b08fc35a40b781222e1a053c29f0b52229414f40a3805a03e2043c7c91a31017603181af00b901fe61680a2802f0c341e48301002d01be12087cd04e101a603480d08067024409940279222018c03f80a70e3e009c019844d07fe021c30c8ae9014e062c4898bc708f6241c037881d076e02f44868017072a0c0c075407f80fe234a013c007019622d4013844d07fe0eec1d483b9041a244c484890d098a0bb430a8621171602dc1de83c3120a2ebc03f88e8816f0e4c64583eb0642241a053c8b5004e23dc23e80e7121d01fe03f83ff116a029c46b8027089a018c05b842b091e16dc2a7842d1226243c3b48acd0a2a293205bc6510c3a152a053c0270e3e01e447b409b800a05cc0314099807a14d2044c277012901965cc8118804b009440180250b460a54060402581fa00f43ef87d505ce16e45e985470f3e1e342a2856b0b462a7c01282050bf6037400487c90e95009601e802506c20ada012c025007a038c2fd809a804b00f407e85b905521f7c5e985470f3e1e342b580c301ba029c012403d822a04042748109013219d42e58c83019a036401e85a30ad22f4c04485f101fe01941f040898a8e1ccc05b83a500ae022204cc115020213842738523020a031c07a81530b3e033401e84e90b4214b404c80db050a001a08ac5a100cd04260848105037614b408084e9007a2f4c2a38c7f01ba0b4c12581ad13a904260808d0b007a13a408480dd03ba0ed42d186c70a9206d40808bd30a8e202c5b380610ff22d6c566410989ce138408084e9184e0aaa080c10109d200f406e8bf500090406080810589c2139c4d28bf9009d04062b084e9007a168c05c81dd0376141406e81010216001c39980d301fd04062b085a30172141457b8101081a13a401e80dd0b46158407184e703760e7c270809b044a088c1088104820313a401e80dd0b46158405c850503760e7c27084e702020894111821115ee0416500829913a5040656784e9007a037436c8bf515ee28ac36b40cd89d2033207ec5a3018103ee0f38d1881ef0b543e940f58b46057a070c1410f81037e0b68020819f16e403340a5814624a4052830d015e12dc2d68166814b028c204892902cd028e55c89290122023408c8313061a1c44204862b00920b4c2028c650e361c6437b84d704421bba048c09101be15d443f80a510fe037c17887c08123037c2ba808f06220bec43f82d505e21284048829f041e1f041c787c10962066c31581cd0372028c06781f08147028c4af81af1369037e2ba887f05720fa2052cc2d0215000e00180a481b7000c0f540d180061cda067c0030515032600182ca8183000c3c440b380060302056c00301bd) (ReplayFast.packedGroup 6 0x400a8011000a001c0008009062602642e5800304f21baa002c0050012000400780068013000400640058022001c00086290d4a0b1400480130016001200ac007001a003e18982870005003601c8079000d002618982850005001e000800700220c4c001827d051a1b942e58718800f00ac00480250e3211c4146800d000d0026004800d8022006c0108057004e09f414686e5001a1c62004c01100561c6c2cc802100ae00e401388d304fa0a3400786e50e320024027807f09aa06ec2bf810d0d4a14ec19f4013841e00b2006c0650db5002e1078bf4800f001c53840018002083c005801b0072099c006801305ce022c00a8007041e164c09d8cd7022e17c43f7839c802b0004005820f04ce003400982e9011600e400d8745043e047400b8421029e0652006c00700260ba41738001041e002c13380390036005416c808b002e003400c820300c21fbc13f81c88033083c133801b007217c414d80e1029e1bf4099401781160b6417482e70036083c10f811d023e0a6c12e803b041606340ea81ca802b083c3528015004a2fd400282c50e350056003879b041e034c4ec893d138e06fc00e4013811e002a006c08b007a2dd412f803b19ad002e005878500260034000820f062600b4008800b05ce1c042c98017043a10dc0c34013801a000410783130022002c17482e70ffe0dc41f48c4102aa008a005c001041e0c4c0168011001a0e4400580130cce1e040998a970069002e107802d027e005410f86670f02002c208400f83b20062006c01f0f0a00040068011041e0c4c016801f002e083c0c381850d4a10dc007820b0f96017a00fc01106260004107802d001a007c014852d0cce30d41f480070a9e0b9c000820f05361dfc12e88e30d1623ec23d847d11b623540058bcd0cea2de408340298002083c189802d001a004a00ec35b19e9005e088801702b201cc119874d0352230a00bc06303521d445614013800e346403680bf018e06a411989c4801b00041078017062600b40648011002a004c10f81110ffe09841498c41041e075c03e818500561a94006800f08e2048c15e87208027005417480c90a5a13cc3c38561008e02ac13583e90336300c00984c50099005e00b87850022000410780170ffe0a4c00e40178002083c189802d0022005410f852d0002083c189802d0022005417780f3005500560cc81d703b201a2000c029002e00e40088015005e01bc36d829500021c041f48051006900be00b80390022005409286db05b6000401488e31a32157416486030c3a0164345402980221b6c1478b7b0065005636d8017007200441478001010e00a40378295002900a600b803900221b6c0178247052a0004014402f802e1b6c01c8011051e00041868b7b11be0edc0634029800e1a9400a8640802f001c36d80010032004417382e9052a00a40458031005e091c02a80930082011412b876f007e2a6c53d8017153900c600880310052022c00380b1022e1b6c00081cf00c100c636d800100220a54003802b0d4a03cc15a40298db6004400082950f7e0044147830e802b001c01586a5056a11c400a8057117e04ac458400780520cf407886db006e001c0168312800f001c2fe81af000e00dc031822f042e230a003c019006e001c02186db00220b9c1748053006201245bb812103b21a5a024c6db045e064403380488063010c36d8053045e08c4003801105ce00640e6803702fa096c02588e30092031c46a881f08fa1a2c1508031036d014e01b805c809300dc0be8048808705f40038277003200dc107823b0472004416d82e705d20a3c02181d703b20e0c0b88094800f00dc1898053005a001a029c20f159a0cf4014404b83a609ba024c077035e0df2021c03702fa100464c85e30c02346403882c70542205c1c14035806a1cc2003c0370db60824003822f02fa1fb201bc0370072028201bc049041e00e4045805300b601ec057804300d606b4025808f043200dc3fd844900ea29140968b6701d2159a03dcacd00d6068c3aa83b30691016e01c817d00b501ae566875907661482024c6db02fe060404582d900a60204111822f042e012c047821905ce099c0c8806b00f6047c01e8cd700760124661808303f20cea041c3470f6500ee01c82a7054a02e403e803b03aa020c07c407b8caa17f2035c2190072022c16c80af00861fec09a80b91286281402c83550c3201ec4f681d100d6308433e8bfd075e030a040c267000a1b6c040805302fa08a4025808f0b2600e4045805b0db6335c1d985f081032fd4029809a80ff31cc36d407793ae279c0d088cc80df00a4042807f01da00440448419004a0fa42d38be102a201bc01086e900ed01be0168025173a249c037823d0101022600c8679004502160168011052a0fa400c8bb7004501fe01680d701aa0064350802280e3032c68c402d838a01c406e80290f0200b43338c89004602d45c18039027204dc22c830d06da1cac17c836f02ae0fa40cb86b5002101c600880dd112601c436e84f300720d342b880bb004d01e6010828500ef015c01340718c520372036c1910cd1016e044805a80d30ba4100406783ae2832032c0bd0b71017e15e871a80b7089c12986da809f147436d404b8006009a024c50f003100f60b08096800700e4085820d0762))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20134 : (runProg 6 (evenMask 217) (s20134,get4 s20134 0) p20134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h36 h40 h48 h70 h76 h84 h86 h88 h94 h98 h104 h106 h112 h116 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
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
  have u20 := (R (R (R (R (R Z5204 u22 22) u48 48) u84 84) u86 86) u112 112)
  have u100 := (R (R (R (R (R Z5378 u22 22) u36 36) u48 48) u86 86) u112 112)
  have u42 := (R (R (R (R (R Z5399 u22 22) u48 48) u86 86) u106 106) u112 112)
  have good : Claims4 f s20134 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6203,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1274,Z7102,Z1274,Z1274⟩,Z2345,Z3602⟩,⟨⟨(R u15 Z308 15),Z6660,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u20 Z1405 20),(R (R Z7246 u94 94) u118 118),(R u20 Z1405 20),(R u20 Z1405 20)⟩,(R u49 Z2718 49),(R (R Z4790 u22 22) u86 86)⟩,⟨⟨(R u12 Z587 12),Z6817,(R u12 Z587 12),(R u12 Z587 12)⟩,⟨(R u100 Z1800 100),(R Z7638 u94 94),(R u100 Z1800 100),(R u100 Z1800 100)⟩,(R u127 Z3045 127),(R (R Z5384 u22 22) u86 86)⟩,⟨⟨(R u20 Z879 20),(R Z6970 u70 70),(R u20 Z879 20),(R u20 Z879 20)⟩,(R u40 Z2040 40),(R u127 Z3253 127),(R (R Z5858 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z6272,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1298,(R Z7127 u94 94),Z1298,Z1298⟩,(R u63 (R u15 Z2420 15) 63),Z3642⟩,⟨⟨Z364,(R (R Z6703 u116 116) u118 118),Z364,Z364⟩,⟨Z1447,(R (R Z7290 u116 116) u118 118),Z1447,Z1447⟩,(R u127 Z2840 127),(R (R Z5077 u22 22) u86 86)⟩,⟨⟨(R u79 Z660 79),(R Z6838 u94 94),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1896 u33 33),(R Z7680 u118 118),(R Z1896 u33 33),(R Z1896 u33 33)⟩,Z3097,(R (R Z5417 u22 22) u86 86)⟩,⟨⟨(R u20 Z973 20),(R (R Z7006 u70 70) u116 116),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u42 Z2140 42),(R u63 Z3273 63),Z6012⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6446,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1324,(R Z7171 u116 116),Z1324,Z1324⟩,Z2541,Z3793⟩,⟨⟨(R u65 Z447 65),Z6732,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1513,(R (R Z7351 u94 94) u118 118),Z1513,Z1513⟩,(R u113 Z2940 113),(R (R Z5183 u48 48) u112 112)⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z6886 u70 70),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R u40 Z1927 40),(R Z7729 u94 94),(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R u63 Z3140 63),(R (R Z5643 u48 48) u112 112)⟩,⟨⟨Z1065,(R (R Z7035 u70 70) u116 116),Z1065,Z1065⟩,Z2214,Z3373,(R Z6080 u70 70)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6580,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1375,Z7222,Z1375,Z1375⟩,(R u49 Z2610 49),Z3861⟩,⟨⟨(R Z510 u106 106),(R Z6761 u116 116),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1629,(R (R Z7441 u94 94) u116 116),Z1629,Z1629⟩,Z2992,(R (R Z5343 u22 22) u86 86)⟩,⟨⟨(R u79 Z751 79),(R (R Z6914 u70 70) u116 116),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R Z7847 u116 116),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118)⟩,Z3209,Z5802⟩,⟨⟨(R u88 Z1216 88),(R Z7057 u94 94),(R u88 Z1216 88),(R u88 Z1216 88)⟩,(R u42 (R u12 Z2246 12) 42),Z3491,Z6136⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6220,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1285 u81 81),(R Z7107 u94 94),(R Z1285 u81 81),(R Z1285 u81 81)⟩,(R u42 Z2355 42),Z3614⟩,⟨⟨(R u79 Z331 79),(R Z6668 u118 118),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u20 (R u12 Z1411 12) 20),(R Z7262 u116 116),(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,(R u113 Z2744 113),(R (R Z4822 u48 48) u112 112)⟩,⟨⟨(R u12 Z591 12),Z6823,(R u12 Z591 12),(R u12 Z591 12)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),(R Z7642 u94 94),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u116 116)⟩,(R u127 Z3056 127),(R (R Z5388 u22 22) u86 86)⟩,⟨⟨(R (R (R Z913 u81 81) u84 84) u86 86),(R Z6977 u70 70),(R (R (R Z913 u81 81) u84 84) u86 86),(R (R (R Z913 u81 81) u84 84) u86 86)⟩,(R u40 (R Z2053 u36 36) 40),(R u127 Z3257 127),(R (R Z5864 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6290,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1302,Z7151,Z1302,Z1302⟩,(R u127 (R u79 Z2447 79) 127),Z3663⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z6710 u118 118),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1492,(R Z7304 u116 116),Z1492,Z1492⟩,(R u127 Z2849 127),(R (R Z5086 u22 22) u86 86)⟩,⟨⟨Z685,Z6873,Z685,Z685⟩,⟨Z1905,(R (R Z7685 u116 116) u118 118),Z1905,Z1905⟩,Z3109,Z5533⟩,⟨⟨(R u20 Z980 20),(R (R Z7014 u70 70) u118 118),(R u20 Z980 20),(R u20 Z980 20)⟩,(R u42 (R u34 Z2145 34) 42),(R u127 Z3295 127),Z6027⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6464,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1334,(R Z7177 u94 94),Z1334,Z1334⟩,(R u49 Z2545 49),Z3810⟩,⟨⟨Z455,Z6742,Z455,Z455⟩,⟨(R Z1526 u22 22),(R Z7389 u116 116),(R Z1526 u22 22),(R Z1526 u22 22)⟩,(R u113 Z2952 113),(R (R Z5318 u22 22) u86 86)⟩,⟨⟨(R u15 Z735 15),(R Z6893 u70 70),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u34 Z1931 34),(R Z7810 u118 118),(R u34 Z1931 34),(R u34 Z1931 34)⟩,(R u127 Z3154 127),(R (R Z5676 u48 48) u112 112)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z7040,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,Z2223,Z3432,(R (R Z6092 u70 70) u116 116)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6595 u118 118),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1382,Z7229,Z1382,Z1382⟩,(R u113 Z2635 113),Z3866⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z6767,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u88 Z1650 88),Z7573,(R u88 Z1650 88),(R u88 Z1650 88)⟩,Z3004,(R (R Z5350 u22 22) u86 86)⟩,⟨⟨(R u79 Z757 79),(R (R Z6921 u70 70) u94 94),(R u79 Z757 79),(R u79 Z757 79)⟩,Z1977,(R (R Z3227 u94 94) u118 118),Z5808⟩,⟨⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z7066 u118 118),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,(R (R (R Z2291 u76 76) u106 106) u112 112),Z3512,Z6156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6228 u118 118),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1289,(R Z7115 u116 116),Z1289,Z1289⟩,Z2384,Z3619⟩,⟨⟨(R u79 Z341 79),(R Z6680 u116 116),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1424,Z7278,Z1424,Z1424⟩,(R Z2777 u22 22),(R (R Z4879 u48 48) u112 112)⟩,⟨⟨(R u79 Z645 79),(R Z6827 u118 118),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z7662,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,(R u127 Z3063 127),(R (R Z5406 u22 22) u86 86)⟩,⟨⟨(R u20 Z922 20),(R Z6981 u70 70),(R u20 Z922 20),(R u20 Z922 20)⟩,Z2121,(R u127 Z3261 127),(R Z5943 u116 116)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6304,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1306,Z7162,Z1306,Z1306⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3716⟩,⟨⟨(R u1 Z420 1),(R Z6714 u70 70),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1496 u94 94),Z7335,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2859,Z5112⟩,⟨⟨Z691,Z6877,Z691,Z691⟩,⟨Z1917,(R Z7708 u94 94),Z1917,Z1917⟩,(R Z3118 u116 116),(R (R Z5562 u48 48) u112 112)⟩,⟨⟨(R u20 Z990 20),(R Z7026 u70 70),(R u20 Z990 20),(R u20 Z990 20)⟩,(R u42 (R u34 Z2150 34) 42),Z3317,(R Z6036 u70 70)⟩⟩,⟨⟨⟨Z139,(R Z6482 u116 116),Z139,Z139⟩,⟨(R Z1339 u94 94),Z7184,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u49 (R u34 Z2549 34) 49),Z3816⟩,⟨⟨(R u42 (R u12 Z475 12) 42),Z6747,(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7395 u116 116) u118 118),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2958 113),(R (R Z5328 u22 22) u86 86)⟩,⟨⟨(R u79 Z743 79),(R (R Z6899 u70 70) u118 118),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 (R u34 Z1936 34) 40),(R Z7837 u116 116),(R u40 (R u34 Z1936 34) 40),(R u40 (R u34 Z1936 34) 40)⟩,Z3188,(R (R Z5721 u48 48) u112 112)⟩,⟨⟨(R u88 Z1156 88),Z7047,(R u88 Z1156 88),(R u88 Z1156 88)⟩,Z2230,Z3451,(R Z6100 u70 70)⟩⟩,⟨⟨⟨(R Z244 u70 70),Z6612,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1390,(R Z7235 u116 116),Z1390,Z1390⟩,(R u20 Z2665 20),Z3879⟩,⟨⟨(R u79 Z555 79),(R Z6776 u116 116),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R Z7586 u94 94) u118 118),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,Z3013,(R (R Z5360 u22 22) u86 86)⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z6927 u70 70),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,Z2019,(R u63 Z3235 63),(R (R Z5824 u48 48) u112 112)⟩,⟨⟨(R u88 (R Z1233 u84 84) 88),(R Z7071 u94 94),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,Z2327,Z3536,(R Z6164 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6248,Z35,Z35⟩,⟨Z1294,(R Z7122 u94 94),Z1294,Z1294⟩,(R (R Z2397 u106 106) u112 112),Z3635⟩,⟨⟨Z349,(R Z6691 u116 116),Z349,Z349⟩,⟨(R Z1442 u84 84),(R Z7284 u116 116),(R Z1442 u84 84),(R Z1442 u84 84)⟩,(R u63 Z2815 63),(R (R Z4899 u48 48) u112 112)⟩,⟨⟨(R u79 Z656 79),(R Z6833 u94 94),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1879,(R Z7675 u116 116),Z1879,Z1879⟩,Z3085,(R (R (R (R Z5413 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R (R (R Z6989 u70 70) u94 94) u116 116),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,(R (R Z2134 u97 97) u106 106),(R u63 Z3266 63),Z5968⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z6344 u118 118),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1317,Z7166,Z1317,Z1317⟩,(R u113 Z2530 113),Z3763⟩,⟨⟨(R u65 Z437 65),(R Z6726 u70 70),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1504,Z7342,Z1504,Z1504⟩,Z2912,(R (R Z5144 u48 48) u112 112)⟩,⟨⟨Z710,(R Z6882 u116 116),Z710,Z710⟩,⟨(R Z1922 u97 97),(R (R Z7724 u94 94) u116 116),(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R Z3123 u116 116),(R (R Z5582 u48 48) u112 112)⟩,⟨⟨(R (R Z1046 u17 17) u22 22),(R Z7030 u70 70),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,(R u42 (R u34 Z2154 34) 42),Z3324,(R Z6056 u70 70)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z6504 u94 94),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1366,Z7190,Z1366,Z1366⟩,(R (R (R Z2593 u98 98) u116 116) u118 118),Z3847⟩,⟨⟨(R Z506 u76 76),(R Z6753 u94 94),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7423 u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u42 Z2981 42),(R (R Z5335 u22 22) u86 86)⟩,⟨⟨(R u79 Z747 79),(R (R Z6906 u70 70) u94 94),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u34 Z1942 34),(R Z7842 u118 118),(R u34 Z1942 34),(R u34 Z1942 34)⟩,Z3195,(R (R Z5747 u48 48) u112 112)⟩,⟨⟨(R u88 Z1162 88),(R Z7051 u118 118),(R u88 Z1162 88),(R u88 Z1162 88)⟩,Z2240,Z3462,Z6112⟩⟩,⟨⟨⟨(R Z271 u22 22),(R Z6624 u118 118),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u20 Z1396 20),(R Z7240 u94 94),(R u20 Z1396 20),(R u20 Z1396 20)⟩,(R u49 Z2705 49),Z3885⟩,⟨⟨(R u12 Z579 12),(R Z6782 u94 94),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u100 Z1796 100),(R Z7631 u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z3017 u106 106),(R (R Z5370 u22 22) u86 86)⟩,⟨⟨(R u79 Z792 79),(R Z6934 u70 70),(R u79 Z792 79),(R u79 Z792 79)⟩,(R Z2027 u104 104),(R u127 Z3249 127),(R (R Z5834 u48 48) u112 112)⟩,⟨⟨(R Z1260 u17 17),(R Z7096 u94 94),(R Z1260 u17 17),(R Z1260 u17 17)⟩,Z2338,Z3560,Z6172⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6204,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1277,(R Z7104 u116 116),Z1277,Z1277⟩,Z2347,Z3603⟩,⟨⟨(R u15 Z309 15),(R Z6663 u116 116),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u12 Z1406 12),(R Z7247 u94 94),(R u12 Z1406 12),(R u12 Z1406 12)⟩,(R u113 Z2738 113),(R (R Z4793 u22 22) u86 86)⟩,⟨⟨(R u12 Z588 12),(R Z6818 u94 94),(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1809,(R Z7639 u94 94),Z1809,Z1809⟩,(R u127 Z3049 127),(R (R Z5385 u22 22) u86 86)⟩,⟨⟨(R (R Z889 u17 17) u22 22),(R (R Z6971 u70 70) u94 94),(R (R Z889 u17 17) u22 22),(R (R Z889 u17 17) u22 22)⟩,(R u40 Z2046 40),(R u127 Z3254 127),(R (R Z5859 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6276,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1299,(R Z7143 u118 118),Z1299,Z1299⟩,(R u63 (R u15 Z2421 15) 63),Z3644⟩,⟨⟨(R u40 Z366 40),(R (R Z6704 u116 116) u118 118),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1452,(R Z7291 u116 116),Z1452,Z1452⟩,(R u127 Z2841 127),(R (R Z5079 u22 22) u86 86)⟩,⟨⟨Z669,Z6862,Z669,Z669⟩,⟨Z1899,Z7681,Z1899,Z1899⟩,Z3100,(R (R Z5499 u48 48) u112 112)⟩,⟨⟨(R u20 Z974 20),(R Z7011 u70 70),(R u20 Z974 20),(R u20 Z974 20)⟩,(R u42 (R u34 Z2141 34) 42),(R u127 Z3291 127),Z6016⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6448,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1328,(R Z7172 u118 118),Z1328,Z1328⟩,(R u49 Z2542 49),Z3794⟩,⟨⟨(R u65 Z449 65),Z6735,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1516,(R Z7352 u94 94),Z1516,Z1516⟩,(R u113 Z2943 113),(R (R Z5187 u48 48) u112 112)⟩,⟨⟨(R u15 Z727 15),(R Z6888 u70 70),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u40 Z1928 40),(R (R (R Z7730 u94 94) u116 116) u118 118),(R u40 Z1928 40),(R u40 Z1928 40)⟩,(R u127 Z3151 127),(R (R Z5647 u48 48) u112 112)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R (R Z7036 u70 70) u118 118),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,Z2217,Z3375,(R Z6083 u70 70)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6584,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1376,(R Z7224 u116 116),Z1376,Z1376⟩,(R u113 Z2632 113),Z3862⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z6762 u118 118),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1630 u24 24),(R Z7443 u94 94),(R Z1630 u24 24),(R Z1630 u24 24)⟩,Z2995,(R (R Z5346 u22 22) u86 86)⟩,⟨⟨(R u79 Z753 79),(R (R Z6915 u70 70) u118 118),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z7848 u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,Z3215,(R (R Z5803 u48 48) u112 112)⟩,⟨⟨(R u88 Z1217 88),Z7062,(R u88 Z1217 88),(R u88 Z1217 88)⟩,(R u12 Z2252 12),Z3493,Z6140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6222 u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1286 u81 81),Z7110,(R Z1286 u81 81),(R Z1286 u81 81)⟩,(R u42 Z2367 42),Z3615⟩,⟨⟨(R u79 Z334 79),Z6672,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u12 Z1413 12),(R Z7263 u118 118),(R u12 Z1413 12),(R u12 Z1413 12)⟩,(R u113 Z2745 113),(R (R Z4834 u48 48) u112 112)⟩,⟨⟨Z618,Z6824,Z618,Z618⟩,⟨(R (R u100 (R Z1866 u98 98) 100) u104 104),Z7655,(R (R u100 (R Z1866 u98 98) 100) u104 104),(R (R u100 (R Z1866 u98 98) 100) u104 104)⟩,(R u127 Z3057 127),(R (R Z5389 u22 22) u86 86)⟩,⟨⟨(R (R Z914 u81 81) u84 84),(R Z6978 u70 70),(R (R Z914 u81 81) u84 84),(R (R Z914 u81 81) u84 84)⟩,(R (R u40 (R Z2056 u36 36) 40) u48 48),(R u127 Z3258 127),(R (R Z5865 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z6292,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1303,Z7158,Z1303,Z1303⟩,(R u49 Z2510 49),Z3689⟩,⟨⟨Z406,(R Z6711 u118 118),Z406,Z406⟩,⟨Z1493,(R Z7321 u94 94),Z1493,Z1493⟩,(R u127 Z2850 127),(R (R Z5087 u22 22) u86 86)⟩,⟨⟨Z688,Z6874,Z688,Z688⟩,⟨Z1906,(R Z7686 u116 116),Z1906,Z1906⟩,Z3110,(R (R Z5538 u48 48) u112 112)⟩,⟨⟨(R u20 Z984 20),(R Z7015 u70 70),(R u20 Z984 20),(R u20 Z984 20)⟩,(R u42 Z2146 42),(R u127 Z3297 127),Z6028⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6472,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1335 u94 94),Z7179,(R Z1335 u94 94),(R Z1335 u94 94)⟩,(R u49 Z2546 49),Z3811⟩,⟨⟨Z459,Z6743,Z459,Z459⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z7390 u118 118),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2953 113),(R (R (R (R Z5323 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R u15 Z737 15),(R Z6895 u70 70),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1933,(R Z7813 u118 118),Z1933,Z1933⟩,(R u127 Z3165 127),(R (R Z5694 u48 48) u112 112)⟩,⟨⟨(R Z1075 u81 81),Z7041,(R Z1075 u81 81),(R Z1075 u81 81)⟩,Z2224,Z3433,(R (R Z6095 u70 70) u118 118)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6596 u118 118),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1387,Z7230,Z1387,Z1387⟩,(R u113 Z2636 113),Z3868⟩,⟨⟨(R u15 Z531 15),(R Z6768 u94 94),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1655 u94 94),Z7577,(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z3006,(R (R Z5351 u22 22) u86 86)⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z6923 u70 70),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,(R u40 Z1978 40),(R (R Z3228 u94 94) u118 118),(R (R Z5811 u48 48) u112 112)⟩,⟨⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z7067,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,Z2295,Z3514,(R Z6159 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6232,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1290,(R Z7116 u118 118),Z1290,Z1290⟩,Z2394,Z3620⟩,⟨⟨(R u79 Z343 79),(R Z6683 u118 118),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1427,Z7279,Z1427,Z1427⟩,(R Z2778 u22 22),(R (R Z4890 u48 48) u112 112)⟩,⟨⟨(R u79 Z646 79),Z6828,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),(R Z7664 u116 116),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u116 116)⟩,Z3068,(R (R (R (R Z5408 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨Z960,(R (R Z6983 u70 70) u94 94),Z960,Z960⟩,(R (R Z2130 u97 97) u106 106),(R u127 Z3263 127),(R Z5955 u70 70)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6308 u94 94),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1307,Z7163,Z1307,Z1307⟩,(R u113 Z2525 113),Z3719⟩,⟨⟨(R u1 Z423 1),(R Z6715 u70 70),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1497 u94 94),Z7338,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u40 Z2871 40),Z5129⟩,⟨⟨Z694,(R Z6878 u116 116),Z694,Z694⟩,⟨(R Z1918 u97 97),(R (R Z7721 u94 94) u118 118),(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R Z3119 u116 116),(R (R Z5573 u48 48) u112 112)⟩,⟨⟨(R (R u20 Z991 20) u24 24),(R Z7027 u70 70),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,(R u42 (R u34 Z2151 34) 42),Z3318,(R Z6038 u70 70)⟩⟩,⟨⟨⟨Z141,(R Z6484 u116 116),Z141,Z141⟩,⟨(R Z1340 u94 94),(R Z7185 u116 116),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u49 Z2550 49),Z3817⟩,⟨⟨(R u42 Z478 42),Z6748,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7396 u116 116),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2961,(R (R Z5329 u22 22) u86 86)⟩,⟨⟨(R u79 Z744 79),(R Z6900 u70 70),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 (R u34 Z1937 34) 40),Z7839,(R u40 (R u34 Z1937 34) 40),(R u40 (R u34 Z1937 34) 40)⟩,Z3190,Z5723⟩,⟨⟨(R u88 Z1158 88),Z7048,(R u88 Z1158 88),(R u88 Z1158 88)⟩,Z2236,Z3452,Z6104⟩⟩,⟨⟨⟨(R Z268 u22 22),Z6616,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1392,(R Z7236 u118 118),Z1392,Z1392⟩,(R Z2668 u36 36),Z3880⟩,⟨⟨(R u79 Z556 79),(R Z6777 u118 118),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z7587 u94 94),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R Z3014 u106 106),(R (R Z5361 u22 22) u86 86)⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z6929 u70 70) u116 116),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,Z2022,(R u63 Z3242 63),(R (R Z5828 u48 48) u112 112)⟩,⟨⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z7079 u116 116),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,Z2328,Z3540,Z6166⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6250 u94 94),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1295,(R Z7123 u94 94),Z1295,Z1295⟩,(R (R Z2400 u106 106) u112 112),Z3637⟩,⟨⟨Z353,(R Z6695 u118 118),Z353,Z353⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z7285 u118 118),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,(R u63 Z2826 63),(R (R Z5074 u22 22) u86 86)⟩,⟨⟨(R u79 Z657 79),(R Z6835 u94 94),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1892 u33 33),(R Z7676 u118 118),(R Z1892 u33 33),(R Z1892 u33 33)⟩,Z3086,(R (R (R (R Z5414 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R (R (R Z6990 u70 70) u94 94) u118 118),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,(R Z2135 u97 97),(R u63 Z3268 63),Z5984⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6348,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1318,(R Z7167 u116 116),Z1318,Z1318⟩,(R u113 Z2531 113),Z3765⟩,⟨⟨(R u65 Z440 65),(R (R Z6728 u70 70) u116 116),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1506,(R Z7344 u94 94),Z1506,Z1506⟩,(R u49 Z2920 49),(R (R Z5161 u48 48) u112 112)⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z6883 u118 118),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1923 u97 97),(R (R Z7725 u94 94) u118 118),(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z3124,Z5606⟩,⟨⟨(R (R Z1048 u17 17) u22 22),(R (R Z7032 u70 70) u118 118),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,(R u42 (R u34 Z2156 34) 42),Z3326,(R Z6067 u70 70)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z6524 u94 94) u116 116),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1369,(R Z7191 u94 94),Z1369,Z1369⟩,Z2594,Z3854⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z6756,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1606,Z7429,Z1606,Z1606⟩,(R u42 Z2982 42),(R (R (R (R Z5336 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R u79 Z748 79),(R Z6908 u70 70),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u34 Z1943 34),(R Z7844 u118 118),(R u34 Z1943 34),(R u34 Z1943 34)⟩,Z3196,(R (R Z5749 u48 48) u112 112)⟩,⟨⟨(R u88 Z1165 88),Z7052,(R u88 Z1165 88),(R u88 Z1165 88)⟩,Z2241,Z3463,(R Z6125 u94 94)⟩⟩,⟨⟨⟨(R Z272 u22 22),Z6628,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1401,(R Z7243 u94 94),Z1401,Z1401⟩,(R u49 Z2706 49),Z4754⟩,⟨⟨(R u12 Z580 12),Z6788,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u100 Z1797 100),(R Z7632 u118 118),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u63 Z3024 63),(R (R Z5371 u22 22) u86 86)⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z6935 u70 70) u94 94),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,(R Z2028 u104 104),(R u127 Z3250 127),Z5836⟩,⟨⟨Z1262,Z7098,Z1262,Z1262⟩,Z2339,Z3572,Z6176⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6212,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1282 u81 81),(R Z7105 u118 118),(R Z1282 u81 81),(R Z1282 u81 81)⟩,Z2348,Z3604⟩,⟨⟨(R u15 Z320 15),(R Z6664 u116 116),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u20 (R u12 Z1408 12) 20),Z7257,(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,(R u113 Z2739 113),(R (R (R (R Z4795 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R u12 Z589 12),Z6820,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R Z1817 u97 97),(R (R Z7640 u94 94) u116 116),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u127 Z3050 127),(R (R (R (R Z5386 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R (R (R Z911 u81 81) u84 84) u86 86),(R Z6973 u70 70),(R (R (R Z911 u81 81) u84 84) u86 86),(R (R (R Z911 u81 81) u84 84) u86 86)⟩,(R (R u40 (R Z2051 u36 36) 40) u48 48),(R u127 Z3255 127),Z5860⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6282 u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1300,(R Z7149 u116 116),Z1300,Z1300⟩,(R u127 (R u79 Z2443 79) 127),Z3645⟩,⟨⟨(R u88 Z385 88),(R Z6707 u116 116),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1490,Z7295,Z1490,Z1490⟩,(R u127 Z2846 127),(R (R (R (R Z5084 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨Z671,Z6869,Z671,Z671⟩,⟨Z1900,(R Z7683 u118 118),Z1900,Z1900⟩,Z3101,Z5523⟩,⟨⟨(R u20 Z978 20),(R Z7012 u70 70),(R u20 Z978 20),(R u20 Z978 20)⟩,(R u42 Z2143 42),(R u127 Z3292 127),(R Z6019 u116 116)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6460,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1329,Z7173,Z1329,Z1329⟩,(R u49 Z2543 49),Z3795⟩,⟨⟨(R u65 Z450 65),Z6736,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1519,(R Z7385 u116 116),Z1519,Z1519⟩,(R u113 Z2946 113),(R (R Z5189 u48 48) u112 112)⟩,⟨⟨(R u15 Z730 15),(R Z6889 u70 70),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u34 Z1929 34),(R (R Z7731 u94 94) u116 116),(R u34 Z1929 34),(R u34 Z1929 34)⟩,(R u127 Z3152 127),Z5654⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z7037,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,Z2218,Z3378,(R Z6088 u70 70)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z6587,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1377,Z7226,Z1377,Z1377⟩,(R u113 Z2633 113),Z3863⟩,⟨⟨Z512,Z6763,Z512,Z512⟩,⟨(R Z1631 u24 24),(R Z7488 u118 118),(R Z1631 u24 24),(R Z1631 u24 24)⟩,Z2998,(R (R (R (R Z5348 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R u79 Z754 79),(R Z6916 u70 70),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R Z7852 u116 116) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,(R (R Z3225 u94 94) u118 118),Z5804⟩,⟨⟨(R u88 Z1218 88),Z7063,(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R u42 (R u12 Z2258 12) 42),Z3495,Z6152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6223 u116 116),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1287 u81 81),Z7112,(R Z1287 u81 81),(R Z1287 u81 81)⟩,Z2382,Z3616⟩,⟨⟨(R u79 Z335 79),Z6675,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u20 (R u12 Z1414 12) 20),Z7267,(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,(R Z2750 u118 118),(R (R Z4855 u48 48) u112 112)⟩,⟨⟨(R u15 Z621 15),Z6825,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R Z7657 u116 116),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u98 98) 100) u104 104) u116 116)⟩,(R u127 Z3061 127),(R (R (R (R Z5393 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R (R Z915 u81 81) u86 86),(R (R Z6979 u70 70) u116 116),(R (R Z915 u81 81) u86 86),(R (R Z915 u81 81) u86 86)⟩,Z2083,(R u127 Z3259 127),Z5866⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z6300,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1304,Z7159,Z1304,Z1304⟩,(R u49 Z2514 49),Z3690⟩,⟨⟨(R u1 Z414 1),(R Z6712 u118 118),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1494 u94 94),Z7331,(R Z1494 u94 94),(R Z1494 u94 94)⟩,(R u127 Z2852 127),Z5106⟩,⟨⟨Z689,(R Z6875 u116 116),Z689,Z689⟩,⟨Z1907,(R Z7687 u118 118),Z1907,Z1907⟩,Z3113,(R (R Z5555 u48 48) u112 112)⟩,⟨⟨(R u20 Z985 20),(R Z7022 u70 70),(R u20 Z985 20),(R u20 Z985 20)⟩,(R u42 (R u34 Z2147 34) 42),(R u127 Z3299 127),(R Z6031 u70 70)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6474,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1336 u94 94),Z7180,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u49 (R u34 Z2547 34) 49),Z3813⟩,⟨⟨(R u12 Z471 12),(R Z6745 u116 116),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z7391,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2955 113),(R (R Z5324 u22 22) u86 86)⟩,⟨⟨(R u15 Z741 15),(R Z6896 u70 70),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1934,(R Z7817 u118 118),Z1934,Z1934⟩,(R u127 Z3166 127),(R (R Z5698 u48 48) u112 112)⟩,⟨⟨Z1129,(R Z7042 u94 94),Z1129,Z1129⟩,Z2225,Z3434,(R (R Z6096 u70 70) u118 118)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6600,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1388,Z7232,Z1388,Z1388⟩,(R Z2645 u116 116),Z3874⟩,⟨⟨(R u79 Z550 79),Z6774,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u36 36),(R Z7583 u94 94),(R (R u34 (R Z1735 u33 33) 34) u36 36),(R (R u34 (R Z1735 u33 33) 34) u36 36)⟩,Z3009,(R (R Z5354 u22 22) u86 86)⟩,⟨⟨(R u15 Z760 15),(R Z6924 u70 70),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2015,(R (R Z3229 u94 94) u118 118),(R (R Z5812 u48 48) u112 112)⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z7069,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,Z2319,Z3517,(R Z6160 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6242,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1292,Z7117,Z1292,Z1292⟩,(R (R Z2395 u106 106) u112 112),Z3632⟩,⟨⟨(R u79 Z344 79),(R Z6684 u118 118),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1433,(R Z7280 u116 116),Z1433,Z1433⟩,(R Z2779 u22 22),(R (R Z4894 u48 48) u112 112)⟩,⟨⟨(R u79 Z647 79),(R Z6830 u94 94),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1871,(R Z7665 u118 118),Z1871,Z1871⟩,Z3071,(R (R Z5410 u22 22) u86 86)⟩,⟨⟨Z961,(R (R Z6984 u70 70) u94 94),Z961,Z961⟩,(R (R Z2131 u97 97) u106 106),Z3264,(R Z5956 u70 70)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z6328,(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z1308,(R Z7164 u116 116),Z1308,Z1308⟩,(R u113 Z2526 113),Z3733⟩,⟨⟨(R u1 Z426 1),(R Z6719 u70 70),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1501,(R Z7340 u116 116),Z1501,Z1501⟩,(R u40 Z2873 40),(R (R Z5134 u48 48) u112 112)⟩,⟨⟨Z695,Z6880,Z695,Z695⟩,⟨(R Z1919 u97 97),(R Z7722 u94 94),(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R Z3121 u116 116),(R (R Z5577 u48 48) u112 112)⟩,⟨⟨(R (R u20 Z995 20) u24 24),(R (R Z7028 u70 70) u116 116),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,(R u42 Z2152 42),Z3320,(R Z6040 u70 70)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z6486 u118 118),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1341,(R Z7186 u118 118),Z1341,Z1341⟩,(R u49 (R u34 Z2551 34) 49),Z3823⟩,⟨⟨Z491,Z6749,Z491,Z491⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7412 u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2965,(R (R Z5331 u22 22) u86 86)⟩,⟨⟨(R u79 Z745 79),(R Z6901 u70 70),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u40 Z1940 40),(R (R Z7840 u116 116) u118 118),(R u40 Z1940 40),(R u40 Z1940 40)⟩,Z3192,(R (R Z5728 u48 48) u112 112)⟩,⟨⟨(R u88 Z1159 88),Z7049,(R u88 Z1159 88),(R u88 Z1159 88)⟩,Z2237,Z3456,Z6106⟩⟩,⟨⟨⟨Z269,(R Z6619 u116 116),Z269,Z269⟩,⟨Z1393,Z7237,Z1393,Z1393⟩,Z2700,Z3881⟩,⟨⟨(R u79 Z557 79),Z6778,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1788 u33 33) u36 36),Z7611,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,(R Z3015 u106 106),(R (R Z5364 u22 22) u86 86)⟩,⟨⟨(R u79 Z786 79),(R (R Z6930 u70 70) u118 118),(R u79 Z786 79),(R u79 Z786 79)⟩,(R Z2024 u104 104),(R u63 Z3247 63),(R (R Z5832 u48 48) u112 112)⟩,⟨⟨(R Z1257 u17 17),(R Z7080 u118 118),(R Z1257 u17 17),(R Z1257 u17 17)⟩,Z2329,Z3553,Z6168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6260,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1296,(R (R Z7125 u94 94) u116 116),Z1296,Z1296⟩,Z2401,Z3639⟩,⟨⟨Z354,(R Z6696 u118 118),Z354,Z354⟩,⟨(R (R Z1445 u76 76) u84 84),Z7286,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u127 Z2834 127),(R (R Z5075 u22 22) u86 86)⟩,⟨⟨(R u79 Z658 79),(R (R Z6836 u94 94) u116 116),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1893 u33 33),Z7677,(R Z1893 u33 33),(R Z1893 u33 33)⟩,Z3094,(R (R Z5415 u22 22) u86 86)⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R (R Z6991 u70 70) u94 94),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,(R u42 (R u34 Z2138 34) 42),(R u63 Z3269 63),Z5996⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6420,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1322,Z7169,Z1322,Z1322⟩,(R u113 Z2534 113),Z3767⟩,⟨⟨(R u65 Z441 65),(R Z6730 u70 70),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1510,(R Z7348 u94 94),Z1510,Z1510⟩,(R u49 Z2921 49),(R (R Z5168 u48 48) u112 112)⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z6884 u70 70),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1924,(R Z7726 u94 94),Z1924,Z1924⟩,(R u63 Z3127 63),(R (R Z5621 u48 48) u112 112)⟩,⟨⟨Z1063,(R Z7033 u70 70),Z1063,Z1063⟩,Z2189,Z3327,(R Z6068 u70 70)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z6526 u94 94) u118 118),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1370,(R Z7199 u116 116),Z1370,Z1370⟩,(R u49 Z2597 49),Z3858⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z6759,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1627 u24 24),(R Z7431 u116 116),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u42 Z2984 42),(R (R Z5339 u22 22) u86 86)⟩,⟨⟨(R u79 Z749 79),(R Z6911 u70 70),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1944,Z7845,Z1944,Z1944⟩,Z3197,(R (R Z5792 u48 48) u112 112)⟩,⟨⟨Z1171,Z7055,Z1171,Z1171⟩,Z2242,Z3465,(R Z6127 u94 94)⟩⟩,⟨⟨⟨(R Z273 u22 22),Z6656,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z7244 u94 94),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,(R u49 Z2707 49),(R (R Z4764 u48 48) u112 112)⟩,⟨⟨(R u12 Z581 12),(R Z6790 u116 116),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u100 Z1798 100),(R Z7635 u94 94),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u63 Z3025 63),(R (R Z5372 u22 22) u86 86)⟩,⟨⟨Z864,(R Z6945 u70 70),Z864,Z864⟩,(R u40 Z2033 40),(R u127 Z3251 127),(R (R Z5853 u48 48) u112 112)⟩,⟨⟨Z1264,Z7099,Z1264,Z1264⟩,Z2340,Z3575,Z6186⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6216,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1283 u81 81),Z7106,(R Z1283 u81 81),(R Z1283 u81 81)⟩,(R u42 Z2354 42),Z3613⟩,⟨⟨(R u79 Z328 79),(R Z6667 u118 118),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u12 Z1410 12),Z7260,(R u12 Z1410 12),(R u12 Z1410 12)⟩,(R u113 Z2743 113),(R (R Z4797 u22 22) u86 86)⟩,⟨⟨(R u12 Z590 12),Z6821,(R u12 Z590 12),(R u12 Z590 12)⟩,⟨(R u100 Z1853 100),(R (R Z7641 u94 94) u118 118),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u127 Z3051 127),(R (R Z5387 u22 22) u86 86)⟩,⟨⟨(R (R (R Z912 u81 81) u84 84) u86 86),(R Z6974 u70 70),(R (R (R Z912 u81 81) u84 84) u86 86),(R (R (R Z912 u81 81) u84 84) u86 86)⟩,(R (R u40 (R Z2052 u36 36) 40) u48 48),(R u127 Z3256 127),(R (R Z5863 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),(R Z6288 u118 118),(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1301,(R Z7150 u118 118),Z1301,Z1301⟩,(R u127 (R u79 Z2446 79) 127),Z3661⟩,⟨⟨(R u88 Z396 88),(R Z6708 u116 116),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1491,(R Z7296 u94 94),Z1491,Z1491⟩,(R u127 Z2847 127),(R (R Z5085 u22 22) u86 86)⟩,⟨⟨Z679,Z6870,Z679,Z679⟩,⟨Z1901,Z7684,Z1901,Z1901⟩,Z3107,(R (R Z5528 u48 48) u112 112)⟩,⟨⟨(R u20 Z979 20),(R (R Z7013 u70 70) u116 116),(R u20 Z979 20),(R u20 Z979 20)⟩,(R u42 (R u34 Z2144 34) 42),(R u127 Z3294 127),(R Z6024 u118 118)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6462,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1330,Z7176,Z1330,Z1330⟩,(R u49 (R u34 Z2544 34) 49),Z3799⟩,⟨⟨(R u65 Z452 65),(R Z6737 u94 94),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1522 u22 22),Z7387,(R Z1522 u22 22),(R Z1522 u22 22)⟩,(R u113 Z2947 113),(R (R Z5313 u22 22) u86 86)⟩,⟨⟨(R u15 Z731 15),(R (R Z6890 u70 70) u94 94),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u34 Z1930 34),(R (R Z7732 u94 94) u118 118),(R u34 Z1930 34),(R u34 Z1930 34)⟩,(R u127 Z3153 127),(R (R Z5659 u48 48) u112 112)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z7038,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,Z2219,Z3380,(R (R Z6091 u70 70) u116 116)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6591 u116 116),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1381,(R Z7227 u94 94),Z1381,Z1381⟩,(R u113 Z2634 113),Z3864⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z6764,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u88 Z1649 88),(R Z7567 u94 94),(R u88 Z1649 88),(R u88 Z1649 88)⟩,Z3002,(R (R Z5349 u22 22) u86 86)⟩,⟨⟨(R u79 Z755 79),(R Z6920 u70 70),(R u79 Z755 79),(R u79 Z755 79)⟩,(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R Z3226 u94 94),(R (R Z5807 u48 48) u112 112)⟩,⟨⟨(R u88 Z1228 88),(R Z7065 u116 116),(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R u100 Z2276 100),Z3496,Z6155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6224 u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1288,Z7113,Z1288,Z1288⟩,Z2383,Z3618⟩,⟨⟨(R u79 Z340 79),(R Z6679 u116 116),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1421,(R Z7269 u116 116),Z1421,Z1421⟩,(R Z2776 u22 22),(R (R Z4872 u48 48) u112 112)⟩,⟨⟨(R u15 Z634 15),(R Z6826 u116 116),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u116 116),(R Z7658 u118 118),(R (R u100 (R Z1868 u98 98) 100) u116 116),(R (R u100 (R Z1868 u98 98) 100) u116 116)⟩,(R u127 Z3062 127),(R (R (R (R Z5404 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨Z917,(R (R Z6980 u70 70) u118 118),Z917,Z917⟩,(R u42 Z2084 42),(R u127 Z3260 127),(R (R Z5869 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6302,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1305,(R Z7160 u116 116),Z1305,Z1305⟩,(R u49 Z2518 49),Z3691⟩,⟨⟨(R u1 Z415 1),(R Z6713 u70 70),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1495 u94 94),(R Z7332 u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2855,(R (R Z5111 u48 48) u112 112)⟩,⟨⟨Z690,(R Z6876 u118 118),Z690,Z690⟩,⟨Z1911,(R (R Z7702 u94 94) u116 116),Z1911,Z1911⟩,Z3116,Z5561⟩,⟨⟨(R u20 Z986 20),(R (R Z7024 u70 70) u116 116),(R u20 Z986 20),(R u20 Z986 20)⟩,(R u42 Z2149 42),(R Z3316 u112 112),(R Z6032 u70 70)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6476,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1337 u94 94),Z7183,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u49 Z2548 49),Z3814⟩,⟨⟨(R u42 (R u12 Z472 12) 42),(R Z6746 u118 118),(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z7392 u116 116),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2956 113),(R (R Z5327 u22 22) u86 86)⟩,⟨⟨(R u79 Z742 79),(R (R Z6898 u70 70) u116 116),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 (R u34 Z1935 34) 40),Z7836,(R u40 (R u34 Z1935 34) 40),(R u40 (R u34 Z1935 34) 40)⟩,Z3177,(R (R Z5704 u48 48) u112 112)⟩,⟨⟨(R Z1154 u24 24),Z7044,(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2229,Z3437,(R Z6099 u70 70)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z6608,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1389,Z7233,Z1389,Z1389⟩,(R u20 Z2656 20),Z3875⟩,⟨⟨(R u79 Z551 79),Z6775,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1765,(R (R Z7585 u94 94) u116 116),Z1765,Z1765⟩,(R Z3012 u106 106),(R (R (R (R Z5359 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R u15 Z761 15),(R Z6926 u70 70),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2016,(R u63 Z3233 63),(R (R Z5813 u48 48) u112 112)⟩,⟨⟨(R u88 (R Z1232 u86 86) 88),Z7070,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,Z2326,Z3521,(R Z6163 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6246,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1293,(R Z7120 u94 94),Z1293,Z1293⟩,(R (R Z2396 u106 106) u112 112),Z3633⟩,⟨⟨(R u79 Z346 79),Z6688,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1441 u76 76) u84 84),Z7282,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,Z2806,(R (R Z4898 u48 48) u112 112)⟩,⟨⟨(R u79 Z648 79),(R Z6831 u94 94),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1874,Z7674,Z1874,Z1874⟩,Z3073,(R (R (R (R Z5412 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R (R Z6987 u70 70) u94 94),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,(R (R Z2133 u97 97) u106 106),(R u63 Z3265 63),Z5964⟩⟩,⟨⟨⟨Z88,Z6336,Z88,Z88⟩,⟨Z1316,(R Z7165 u118 118),Z1316,Z1316⟩,(R u113 Z2527 113),Z3756⟩,⟨⟨(R u65 Z434 65),(R (R Z6720 u70 70) u94 94),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1503,(R Z7341 u118 118),Z1503,Z1503⟩,(R (R (R Z2906 u104 104) u116 116) u118 118),Z5139⟩,⟨⟨Z704,(R (R Z6881 u116 116) u118 118),Z704,Z704⟩,⟨(R Z1920 u97 97),(R Z7723 u94 94),(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R Z3122 u116 116),(R (R Z5581 u48 48) u112 112)⟩,⟨⟨(R (R Z1045 u17 17) u22 22),(R (R Z7029 u70 70) u118 118),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,(R u42 (R u34 Z2153 34) 42),Z3322,(R Z6054 u70 70)⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z6488 u118 118),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨Z1343,Z7187,Z1343,Z1343⟩,(R u113 Z2576 113),Z3830⟩,⟨⟨Z502,Z6752,Z502,Z502⟩,⟨(R u127 (R u79 Z1598 79) 127),Z7422,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u42 Z2977 42),(R (R Z5334 u22 22) u86 86)⟩,⟨⟨(R u79 Z746 79),(R Z6905 u70 70),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u34 Z1941 34),(R Z7841 u116 116),(R u34 Z1941 34),(R u34 Z1941 34)⟩,Z3194,(R (R Z5743 u48 48) u112 112)⟩,⟨⟨(R u88 Z1161 88),(R Z7050 u116 116),(R u88 Z1161 88),(R u88 Z1161 88)⟩,Z2238,Z3458,Z6108⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z6623 u118 118),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1394,(R Z7239 u94 94),Z1394,Z1394⟩,(R u49 Z2701 49),Z3883⟩,⟨⟨(R Z562 u76 76),Z6781,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1789 u33 33) u36 36),Z7622,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,(R Z3016 u106 106),(R (R (R (R Z5369 u22 22) u48 48) u86 86) u112 112)⟩,⟨⟨(R u79 Z787 79),(R Z6931 u70 70),(R u79 Z787 79),(R u79 Z787 79)⟩,(R Z2025 u104 104),(R u127 Z3248 127),(R (R Z5833 u48 48) u112 112)⟩,⟨⟨(R Z1259 u17 17),Z7081,(R Z1259 u17 17),(R Z1259 u17 17)⟩,Z2330,Z3559,Z6170⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6264,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1297,(R (R Z7126 u94 94) u118 118),Z1297,Z1297⟩,(R u63 (R u15 Z2417 15) 63),Z3641⟩,⟨⟨(R u40 Z357 40),Z6700,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z7287 u116 116),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,(R u127 Z2837 127),(R (R Z5076 u22 22) u86 86)⟩,⟨⟨(R u79 Z659 79),(R (R Z6837 u94 94) u118 118),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1894 u33 33),(R Z7679 u116 116),(R Z1894 u33 33),(R Z1894 u33 33)⟩,Z3096,(R (R Z5416 u22 22) u86 86)⟩,⟨⟨(R u20 Z972 20),(R Z7004 u70 70),(R u20 Z972 20),(R u20 Z972 20)⟩,(R u42 Z2139 42),(R u63 Z3271 63),Z6008⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6444 u118 118),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1323,(R (R Z7170 u116 116) u118 118),Z1323,Z1323⟩,(R u113 (R (R Z2540 u81 81) u97 97) 113),Z3771⟩,⟨⟨(R u65 Z446 65),Z6731,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1512,(R (R Z7350 u94 94) u116 116),Z1512,Z1512⟩,(R u49 Z2932 49),(R (R Z5179 u48 48) u112 112)⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z6885 u70 70),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u40 (R u34 Z1925 34) 40),(R (R Z7728 u94 94) u118 118),(R u40 (R u34 Z1925 34) 40),(R u40 (R u34 Z1925 34) 40)⟩,(R u63 Z3128 63),(R (R Z5628 u48 48) u112 112)⟩,⟨⟨Z1064,(R (R (R Z7034 u70 70) u116 116) u118 118),Z1064,Z1064⟩,Z2212,Z3372,(R Z6079 u70 70)⟩⟩,⟨⟨⟨Z194,(R (R Z6528 u94 94) u118 118),Z194,Z194⟩,⟨Z1371,(R Z7216 u94 94),Z1371,Z1371⟩,(R u49 Z2598 49),Z3860⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z6760,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1628 u24 24),(R Z7432 u118 118),(R Z1628 u24 24),(R Z1628 u24 24)⟩,Z2987,(R (R Z5341 u22 22) u86 86)⟩,⟨⟨(R u79 Z750 79),(R Z6912 u70 70),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R Z7846 u116 116) u118 118),(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,Z3200,Z5793⟩,⟨⟨Z1181,Z7056,Z1181,Z1181⟩,(R u42 Z2245 42),Z3488,(R Z6128 u94 94)⟩⟩,⟨⟨⟨Z300,Z6659,Z300,Z300⟩,⟨(R u12 Z1404 12),(R (R Z7245 u94 94) u116 116),(R u12 Z1404 12),(R u12 Z1404 12)⟩,(R u49 Z2713 49),(R (R Z4788 u22 22) u86 86)⟩,⟨⟨(R u12 Z586 12),Z6792,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u100 Z1799 100),(R Z7637 u94 94),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u63 Z3037 63),(R (R Z5382 u22 22) u86 86)⟩,⟨⟨(R u20 Z878 20),(R Z6959 u70 70),(R u20 Z878 20),(R u20 Z878 20)⟩,(R u40 Z2034 40),(R u127 Z3252 127),(R (R Z5857 u48 48) u112 112)⟩,⟨⟨Z1265,Z7101,Z1265,Z1265⟩,Z2344,Z3577,Z6200⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20134 ok20134)
