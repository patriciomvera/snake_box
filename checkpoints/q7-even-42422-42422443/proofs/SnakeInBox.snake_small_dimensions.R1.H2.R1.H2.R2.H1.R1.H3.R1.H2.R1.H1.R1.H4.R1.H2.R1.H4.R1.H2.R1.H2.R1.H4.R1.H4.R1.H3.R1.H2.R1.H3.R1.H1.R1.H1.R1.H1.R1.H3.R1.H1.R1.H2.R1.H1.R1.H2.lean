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
private def s34154 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195187) (lf 801734199140040746) (lf 57349)) (node (lf 1466531) (lf 1135012667535654936) (lf 1466531) (lf 1466531)) (node (lf 1468229559387799623) (lf 1117005965339295822) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1925227) (lf 828737105206640648) (lf 1925227) (lf 1925227))) (node (node (lf 110510650499207) (lf 3260771) (lf 111057922768956) (lf 110510650499207)) (node (lf 1433647) (lf 918829986595848232) (lf 1433647) (lf 1433647)) (node (lf 1802445) (lf 115455096930316) (lf 1802445) (lf 1802445)) (node (lf 68727597867093) (lf 972870983906312204) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7748434236364146507923) (lf 138549404860456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 13423198254) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 1004418177033715754) (lf 119311441748119) (lf 119311441748119)) (node (lf 1121531563521802424) (lf 747678906030800916) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8043618171440365453450) (lf 13422952464) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136352328261812) (lf 12482936890) (lf 136352328261812) (lf 136352328261812)) (node (lf 1135028616763637916) (lf 1099000919121363032) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067569) (lf 801730897652367396) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597575) (lf 3506491) (lf 909820590465564714) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 131948912214040) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119310502125705) (lf 1117024657037197396) (lf 119310502125705) (lf 119310502125705)) (node (lf 8389533805) (lf 972852293551194120) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476885643) (lf 3539313) (lf 972888577434910794) (lf 11476885643)) (node (lf 16174669969) (lf 927841584031383592) (lf 16174669969) (lf 16174669969)) (node (lf 7583948817) (lf 1004403881905946644) (lf 7583948817) (lf 7583948817)) (node (lf 136905641205941) (lf 990893079265738764) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 85771907383428) (lf 1135009371618508858) (lf 85771907383428) (lf 85771907383428)) (node (lf 1499191) (lf 864790090139303988) (lf 1499191) (lf 1499191)) (node (lf 1549304248486510676) (lf 1004411580903374904) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 16846119099) (lf 801722104780570644) (lf 16846119099) (lf 16846119099))) (node (node (lf 87971467575444) (lf 837755296490422296) (lf 87971467575444) (lf 87971467575444)) (node (lf 35738222026805) (lf 12885590080) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892581) (lf 747672307484426248) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 90166933291044) (lf 3293443) (lf 3293443)))) (node (node (node (lf 303109) (lf 3162439) (lf 945853785262669874) (lf 303109)) (node (lf 31338833158153) (lf 1116978477548240924) (lf 31338833158153) (lf 31338833158153)) (node (lf 129206509478091) (lf 14966128703) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911023) (lf 81371108376588) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 3441021) (lf 1098997064119713880) (lf 9731956875)) (node (lf 102816485367955) (lf 1116998268757737512) (lf 102816485367955) (lf 102816485367955)) (node (lf 120410953375891) (lf 1004396186398179364) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130791) (lf 1098987168514752524) (lf 16712130791) (lf 16712130791))) (node (node (lf 13745439023113) (lf 14362632278) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 9150422830154240180278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733373595) (lf 12818677820) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304224719069) (lf 7969939277134040809492) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319067) (lf 136347495235608) (lf 1319067) (lf 1319067)) (node (lf 8389107765) (lf 1135019269706186828) (lf 8389107765) (lf 8389107765)) (node (lf 7852597349) (lf 7748299118475156291592) (lf 7852597349) (lf 7852597349)) (node (lf 3424537) (lf 90167202086948) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 909828286778523704) (lf 11208351879)) (node (lf 1053937981793255562) (lf 13423050780) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6241755211) (lf 74773770788872) (lf 6241755211) (lf 6241755211)) (node (lf 7852679219) (lf 801731996492808204) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662170760) (lf 89620666974236) (lf 87970662170760) (lf 87970662170760)) (node (lf 64325524299827) (lf 1117005965339246632) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133264076821) (lf 1004403883113906214) (lf 51133264076821) (lf 51133264076821)) (node (lf 66527500640313) (lf 134148204068876) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1946378259) (lf 85771570872336) (lf 1946378259) (lf 1946378259)) (node (lf 66524816023605) (lf 1116992771199762486) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605853) (lf 111057922941002) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 6789149506826970382372) (lf 2105591) (lf 2105591))) (node (node (lf 2214830097) (lf 918834384642424856) (lf 2214830097) (lf 2214830097)) (node (lf 11806492703664705568800) (lf 963882476215369804) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449927719) (lf 747672308961034248) (lf 7449927719) (lf 7449927719)) (node (lf 3309861) (lf 9002839861568947552294) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 90119) (lf 3424565) (lf 7969822195638356869162) (lf 90119)) (node (lf 6778331173) (lf 1638424) (lf 6778331173) (lf 6778331173)) (node (lf 118211393167559) (lf 136353267253326) (lf 118211393167559) (lf 118211393167559)) (node (lf 7181262891) (lf 990866690986704904) (lf 7181262891) (lf 7181262891))) (node (node (lf 109960357789828) (lf 3211625) (lf 990910671452045372) (lf 109960357789828)) (node (lf 11142328850567594819598) (lf 819754091852234792) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100949364644899552838074382) (lf 122610311200780) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727329169461) (lf 1098971775351734284) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46731190542357) (lf 12080021539) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573477) (lf 113261375242286) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164807) (lf 1099000916034355242) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615731) (lf 747678909252026388) (lf 8389615731) (lf 8389615731))) (node (node (lf 33537319477269) (lf 9150503874056812068880) (lf 33537319477269) (lf 33537319477269)) (node (lf 67623924949035) (lf 136351925076026) (lf 67623924949035) (lf 67623924949035)) (node (lf 778327) (lf 122610311331932) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 828752495416639524) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335443) (lf 3408193) (lf 1098971775352274986) (lf 1335443)) (node (lf 127005875364007) (lf 14630469656) (lf 127005875364007) (lf 127005875364007)) (node (lf 118760746303624) (lf 138552827412566) (lf 118760746303624) (lf 118760746303624)) (node (lf 1957999) (lf 1098953083654602760) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559947) (lf 3252619) (lf 8117540285406610391122) (lf 15944059559947)) (node (lf 16107552912) (lf 1135007169977434152) (lf 16107552912) (lf 16107552912)) (node (lf 1513271052682756112) (lf 945837291984273428) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 1117027414004498612) (lf 108856349261836) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1237015) (lf 1638563) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 112162266251316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16644776150) (lf 1004421476508172344) (lf 16644776150) (lf 16644776150)) (node (lf 70926889558125) (lf 7969822183543728963604) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 120956816408724) (lf 1080949679992307736) (lf 120956816408724) (lf 120956816408724)) (node (lf 4094124085) (lf 117660629778496) (lf 4094124085) (lf 4094124085)) (node (lf 1876131) (lf 74770817318920) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 891802893421166628) (lf 3211529) (lf 3211529)))) (node (node (node (lf 90169886703749) (lf 3293511) (lf 990889781536456754) (lf 90169886703749)) (node (lf 10920724715757726105608) (lf 98966515908636) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 129207314800843) (lf 122604673400840) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856946281) (lf 801730896981164044) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222795) (lf 3383707) (lf 11745222795) (lf 11745222795)) (node (lf 6863008549520194945170) (lf 1638440) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1089990970752647314) (lf 1004411579561197604) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880247) (lf 111057922768908) (lf 16577880247) (lf 16577880247))) (node (node (lf 31338296188949) (lf 16644333688) (lf 31338296188949) (lf 31338296188949)) (node (lf 35737953558581) (lf 105565330604086) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407790235) (lf 1004418178912763974) (lf 138003407790235) (lf 138003407790235)) (node (lf 140754468946140) (lf 9002956945263654748180) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 1826977) (lf 11677319192) (lf 1826977) (lf 1826977)) (node (lf 516155) (lf 14362935382) (lf 516155) (lf 516155)) (node (lf 893029) (lf 9002677715489687502856) (lf 893029) (lf 893029)) (node (lf 3375389) (lf 765703200144965670) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3211609) (lf 9002956965054864048184) (lf 13356032135)) (node (lf 2885984269) (lf 113260167282716) (lf 2885984269) (lf 2885984269)) (node (lf 761933) (lf 122605478772748) (lf 761933) (lf 761933)) (node (lf 16846332147) (lf 909818389160312844) (lf 16846332147) (lf 16846332147))) (node (node (lf 3422724115) (lf 10940022812) (lf 3422724115) (lf 3422724115)) (node (lf 33538930286629) (lf 138546787287080) (lf 33538930286629) (lf 33538930286629)) (node (lf 7852499029) (lf 1004413778718703654) (lf 7852499029) (lf 7852499029)) (node (lf 113643749955258445145505848) (lf 6567779561946705330196) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6107127827) (lf 9664004112) (lf 6107127827) (lf 6107127827)) (node (lf 35737953443865) (lf 136351656640566) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725718491165) (lf 990907373118521426) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056439) (lf 7969741127546529169444) (lf 2056439) (lf 2056439))) (node (node (lf 4362346513) (lf 1116992771199516696) (lf 4362346513) (lf 4362346513)) (node (lf 1153027620231119008) (lf 1117004865827668044) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781959) (lf 747672312182259720) (lf 16577781959) (lf 16577781959)) (node (lf 3309863) (lf 1098969576328626214) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 909820588183748650) (lf 1106053)) (node (lf 125356406513826) (lf 112155823800344) (lf 125356406513826) (lf 125356406513826)) (node (lf 118210990497927) (lf 1080981565829988436) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250155) (lf 891787500258377736) (lf 16846250155) (lf 16846250155))) (node (node (lf 1006739467) (lf 3244397) (lf 120953259130940) (lf 1006739467)) (node (lf 11745419407) (lf 927840484519739432) (lf 11745419407) (lf 11745419407)) (node (lf 131405532684431) (lf 14966161420) (lf 131405532684431) (lf 131405532684431)) (node (lf 112434528969722038816768052) (lf 909824986230177804) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980732527781374738436) (lf 864791194952532022) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134702591025301) (lf 9150666020136072118318) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 1004418177570586674) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599027) (lf 765693307493105684) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569869) (lf 1134986279256752144) (lf 51131384569869) (lf 51131384569869)) (node (lf 138001260109995) (lf 13423345728) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 14966161512) (lf 1827023) (lf 1827023)) (node (lf 17249018097) (lf 7969822192339821985828) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 945853783786094642) (lf 1409359877)) (node (lf 1035927981061849222) (lf 16912449560) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829174317131) (lf 138553095848026) (lf 58829174317131) (lf 58829174317131)) (node (lf 110620845065368920025317422) (lf 801722100888010764) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5167620109) (lf 3473785) (lf 9003002015344788996178) (lf 5167620109)) (node (lf 1466419) (lf 102260219002920) (lf 1466419) (lf 1466419)) (node (lf 63227757764691) (lf 990873288258060308) (lf 63227757764691) (lf 63227757764691)) (node (lf 8121147507) (lf 120952453562380) (lf 8121147507) (lf 8121147507))) (node (node (lf 5838675991) (lf 1080976071694614604) (lf 5838675991) (lf 5838675991)) (node (lf 101717107859607) (lf 113261777895476) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 122608834625596) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 909808493555843092) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 778273) (lf 100059182333976) (lf 778273) (lf 778273)) (node (lf 68723570860061) (lf 131954281152576) (lf 68723570860061) (lf 68723570860061)) (node (lf 1892515) (lf 990866690986311688) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 8117513238520078680100) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764803079) (lf 3440975) (lf 891813885987225656) (lf 4764803079)) (node (lf 1400875) (lf 102265050841116) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 1004403881100640264) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194665) (lf 909817289648668684) (lf 7584194665) (lf 7584194665))) (node (node (lf 13892968591) (lf 3539327) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 112155823800360) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327403610195) (lf 1004421475165995044) (lf 64327403610195) (lf 64327403610195)) (node (lf 9150697582724241866934) (lf 1098993765584617484) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 48930482233353) (lf 810727101253746704) (lf 48930482233353) (lf 48930482233353)) (node (lf 35737953558569) (lf 13423263798) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029609626) (lf 108858631249990) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 9002983966861419020308) (lf 1056887) (lf 1056887))) (node (node (lf 1826971) (lf 864790088797028376) (lf 1826971) (lf 1826971)) (node (lf 1564859) (lf 16644636792) (lf 1564859) (lf 1564859)) (node (lf 827429) (lf 738665109706276872) (lf 827429) (lf 827429)) (node (lf 3490077) (lf 765703203366191142) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13745036271621) (lf 3490139) (lf 9002983986652628320312) (lf 13745036271621)) (node (lf 7315218445) (lf 1134992876326518812) (lf 7315218445) (lf 7315218445)) (node (lf 7315628109) (lf 122606686879756) (lf 7315628109) (lf 7315628109)) (node (lf 16577880243) (lf 91266713174028) (lf 16577880243) (lf 16577880243))) (node (node (lf 10403094675) (lf 102265520603176) (lf 10403094675) (lf 10403094675)) (node (lf 64325255864357) (lf 16643981352) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 1004423674323501094) (lf 1761367) (lf 1761367)) (node (lf 136905775325369) (lf 7453223277486374420500) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10537361547) (lf 810727103401459728) (lf 10537361547) (lf 10537361547)) (node (lf 94300641436780481642561560) (lf 7527136375461634375738) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 139103053766861) (lf 115455969452114) (lf 139103053766861) (lf 139103053766861)) (node (lf 2023663) (lf 6789167521225479897124) (lf 2023663) (lf 2023663))) (node (node (lf 105563922071696) (lf 102260219002904) (lf 105563922071696) (lf 105563922071696)) (node (lf 178127595274316) (lf 119860458373196) (lf 178127595274316) (lf 178127595274316)) (node (lf 66528037642343) (lf 7969759126551875895304) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457321) (lf 9002956955159259398182) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 93465736609834) (lf 1597573)) (node (lf 1368103) (lf 1117004865827602456) (lf 1368103) (lf 1368103)) (node (lf 7896134315035445444742) (lf 1135026961187029076) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389501035) (lf 945830695786921992) (lf 8389501035) (lf 8389501035))) (node (node (lf 2885804043) (lf 3375473) (lf 134148204068924) (lf 2885804043)) (node (lf 131403384971407) (lf 837769590141796392) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770998018190) (lf 1004393986301149204) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905641320629) (lf 101159096745996) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 83418980840616371656237060) (lf 1135007172595253302) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1098979476296319124) (lf 837768492375031860) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426882133) (lf 97863783145522) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846315739) (lf 801722101559345172) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663780156267462668) (lf 136349106503696) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1126004372998078634) (lf 8855355995265201438784) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942183) (lf 134148204101727) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 891802890870947876) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3227973) (lf 97863783120946) (lf 2483134469)) (node (lf 57727112241189) (lf 864776894657396764) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175328519692063703115) (lf 138555109113976) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16175194287) (lf 909808493555515404) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301739535) (lf 3219847) (lf 990910672257384536) (lf 5301739535)) (node (lf 92487031319405306755432466) (lf 109964048203816) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12470404365078758055954) (lf 81371108990996) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 7986798679) (lf 909835981346619404) (lf 7986798679) (lf 7986798679))) (node (node (lf 12282159239) (lf 117653516222499) (lf 12282159239) (lf 12282159239)) (node (lf 135801968418983) (lf 119858847760436) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357895706) (lf 122610311200828) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 81371108704276) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 188431) (lf 112155286634520) (lf 188431) (lf 188431)) (node (lf 4362575901) (lf 112163608494156) (lf 4362575901) (lf 4362575901)) (node (lf 1990819) (lf 6051198663690790535176) (lf 1990819) (lf 1990819)) (node (lf 3293461) (lf 8117540260117842952228) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597689991) (lf 3293521) (lf 101162318004280) (lf 9597689991)) (node (lf 129205167055019) (lf 105563585773596) (lf 129205167055019) (lf 129205167055019)) (node (lf 1679437) (lf 1004411577682149384) (lf 1679437) (lf 1679437)) (node (lf 1990771) (lf 90166933094412) (lf 1990771) (lf 1990771))) (node (node (lf 1140957193) (lf 107215269134360) (lf 1140957193) (lf 1140957193)) (node (lf 31339638579221) (lf 1135019264605519912) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852433491) (lf 122606553235492) (lf 7852433491) (lf 7852433491)) (node (lf 70926621122665) (lf 120953259130892) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 84628054252200188107210772) (lf 702640709391581200) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 66524279136297) (lf 9150503894947532996662) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605909) (lf 1099000917913403462) (lf 68725718605909) (lf 68725718605909)) (node (lf 974959) (lf 81371109064724) (lf 974959) (lf 974959))) (node (node (lf 1826959) (lf 12080021528) (lf 1826959) (lf 1826959)) (node (lf 11806208975238779568160) (lf 113263388508236) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449944167) (lf 738665112659066888) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 828753594928267302) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740061023700435124228) (lf 3318163) (lf 108858899480636) (lf 9740061023700435124228)) (node (lf 7315365901) (lf 136349911810076) (lf 7315365901) (lf 7315365901)) (node (lf 14765629642) (lf 6375833612) (lf 14765629642) (lf 14765629642)) (node (lf 9224480056519836713138) (lf 93462515236876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 1335336) (lf 14161207443) (lf 14161207443)) (node (lf 64325524299797) (lf 1135043453861691432) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038939215151126) (lf 1099000915765919782) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956054201) (lf 738671709728833556) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14698111123) (lf 100065222246416) (lf 14698111123) (lf 14698111123)) (node (lf 136902151184565) (lf 13423296570) (lf 136902151184565) (lf 136902151184565)) (node (lf 138553297944780) (lf 118754235899992) (lf 138553297944780) (lf 138553297944780)) (node (lf 1958079) (lf 8117333094534983532580) (lf 1958079) (lf 1958079))) (node (node (lf 417827) (lf 109964048203800) (lf 417827) (lf 417827)) (node (lf 1459221260487196676) (lf 9150666036628746534988) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 13282160193960349040680) (lf 801715507442368520) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359023) (lf 990883184466690086) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90117) (lf 3277107) (lf 801734199408476202) (lf 90117)) (node (lf 1351717) (lf 112163608428568) (lf 1351717) (lf 1351717)) (node (lf 1468220762757849094) (lf 117661569302606) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 7449976939) (lf 828737105475076104) (lf 7449976939) (lf 7449976939))) (node (node (lf 110510650499205) (lf 3309923) (lf 115455700910140) (lf 110510650499205)) (node (lf 61026049777679) (lf 927837185984806952) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 122609640030220) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 990885382684229644) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1220629) (lf 11678277678) (lf 1220629) (lf 1220629)) (node (lf 101716973740181) (lf 112161863598126) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 1004421475568648234) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315055288) (lf 7748380189865518874644) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1286173) (lf 7600977371862391160848) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 117660227125306) (lf 1531963) (lf 1531963)) (node (lf 138553297830044) (lf 120953259155548) (lf 138553297830044) (lf 138553297830044)) (node (lf 8658067521) (lf 7969795170742057713700) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1204363) (lf 3522875) (lf 972870984980430890) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 136347495596056) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14497161414) (lf 119861129461846) (lf 14497161414) (lf 14497161414)) (node (lf 7584194637) (lf 990866691792273416) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624369291) (lf 3178869) (lf 990902975944425546) (lf 13624369291)) (node (lf 16174817425) (lf 100061195714600) (lf 16174817425) (lf 16174817425)) (node (lf 7583932433) (lf 122605479100436) (lf 7583932433) (lf 7583932433)) (node (lf 139104664461493) (lf 101162049536012) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 98966516703378) (lf 12886237248) (lf 98966516703378) (lf 98966516703378)) (node (lf 31339772796967) (lf 105565196386356) (lf 31339772796967) (lf 31339772796967)) (node (lf 136903762043081) (lf 1004413779926663224) (lf 136903762043081) (lf 136903762043081)) (node (lf 9298289549712696230074) (lf 9002812830075578630164) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 990879889489084564) (lf 864776894657298456) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362575931) (lf 1080969471202066496) (lf 4362575931) (lf 4362575931)) (node (lf 1925349) (lf 765686706262343688) (lf 1925349) (lf 1925349)) (node (lf 3326211) (lf 90167201726500) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 945853785531105330) (lf 10000343173)) (node (lf 57728185999397) (lf 1134992876326158364) (lf 57728185999397) (lf 57728185999397)) (node (lf 113813212455051) (lf 12818645087) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040714415) (lf 1098959680723648524) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 3506557) (lf 120953527664732) (lf 9731956871)) (node (lf 133603213615283) (lf 1135012667535654952) (lf 133603213615283) (lf 133603213615283)) (node (lf 1089990970954113218) (lf 1004400584444756004) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130775) (lf 972888576092618764) (lf 16712130775) (lf 16712130775))) (node (node (lf 31337759301653) (lf 14362894422) (lf 31337759301653) (lf 31337759301653)) (node (lf 9076653869361651826838) (lf 900825490804703286) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855819) (lf 7248535612) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975708) (lf 8117513229723985657876) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319063) (lf 138546786926616) (lf 1319063) (lf 1319063)) (node (lf 68723570810909) (lf 13826064462) (lf 68723570810909) (lf 68723570810909)) (node (lf 860261) (lf 8117233999950018412552) (lf 860261) (lf 860261)) (node (lf 3473689) (lf 1098968476817358884) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 909828287046959160) (lf 13355835527)) (node (lf 1053944578863022218) (lf 1135017067730141212) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7315497035) (lf 122604674154504) (lf 7315497035) (lf 7315497035)) (node (lf 8255332403) (lf 828753594659684364) (lf 8255332403) (lf 8255332403))) (node (node (lf 1204243) (lf 819744752848519196) (lf 1204243) (lf 1204243)) (node (lf 29140480991253) (lf 1135020364117164072) (lf 29140480991253) (lf 29140480991253)) (node (lf 7852466261) (lf 105014501015590) (lf 7852466261) (lf 7852466261)) (node (lf 113643749955258445950943320) (lf 134148204101644) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1946378251) (lf 9150287701274697891856) (lf 1946378251) (lf 1946378251)) (node (lf 31339638497305) (lf 117659958689846) (lf 31339638497305) (lf 31339638497305)) (node (lf 68725718556749) (lf 122609103372362) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105583) (lf 747687702123823140) (lf 2105583) (lf 2105583))) (node (node (lf 4362346525) (lf 100061195714584) (lf 4362346525) (lf 4362346525)) (node (lf 12953526433) (lf 981896874993287244) (lf 12953526433) (lf 12953526433)) (node (lf 6912794663) (lf 7969741112153366380552) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 972868784883204134) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155655) (lf 3522869) (lf 828755796904312874) (lf 155655)) (node (lf 88255274414891845003001860) (lf 131954818023448) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486189767) (lf 138552290541646) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943819) (lf 74773770502152) (lf 16040943819) (lf 16040943819))) (node (node (lf 109960827576454) (lf 3228009) (lf 118754235842620) (lf 109960827576454)) (node (lf 11745452199) (lf 864790088797028392) (lf 11745452199) (lf 11745452199)) (node (lf 131405532717255) (lf 6980100108) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434676557187077582389332) (lf 828760191729549324) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 46732801155093) (lf 12080930868) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573461) (lf 11677630510) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211661586583) (lf 1004403883919212594) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 9002758786880050085908) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537050976269) (lf 113259361976336) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665754) (lf 138550948364346) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 1098999263142838335) (lf 778319) (lf 778319)) (node (lf 17249050873) (lf 7305739405685070168100) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 7158066364012550996100) (lf 3440961) (lf 828760191998033970) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 1135026961187029016) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 118760746303624) (lf 9150666042126304673878) (lf 118760746303624) (lf 118760746303624)) (node (lf 7584211023) (lf 738671705165299724) (lf 7584211023) (lf 7584211023))) (node (node (lf 1946263563) (lf 3375481) (lf 972892975481421906) (lf 1946263563)) (node (lf 131954281660560) (lf 864793387331960872) (lf 131954281660560) (lf 131954281660560)) (node (lf 184725470281744) (lf 1004418175557320724) (lf 184725470281744) (lf 184725470281744)) (node (lf 1135041812513980596) (lf 111055640952844) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1677910035) (lf 13690830883) (lf 1677910035) (lf 1677910035)) (node (lf 101717107957927) (lf 9298077846437966217268) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354006221000) (lf 122607895380024) (lf 136354006221000) (lf 136354006221000)) (node (lf 70926889558077) (lf 828743702544842772) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 120957017759892) (lf 1116978477548142616) (lf 120957017759892) (lf 120957017759892)) (node (lf 33539064504349) (lf 8855401031261475225664) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925351) (lf 891787497707765768) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 909817291662245924) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3342663) (lf 990889781804892210) (lf 1105927)) (node (lf 10920940896786378440740) (lf 8855247889082935050268) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 120410416439435) (lf 1004392885984198664) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211053) (lf 828752495148040204) (lf 7584211053) (lf 7584211053))) (node (node (lf 13892706443) (lf 3408255) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273753084066) (lf 131954818023464) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8929206034056095482002) (lf 909817291058266148) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781975) (lf 1098989367538040844) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759285257) (lf 16912769148) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772813353) (lf 9150449851752004452406) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675210) (lf 1004421477447696454) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105000128732) (lf 8117540251321749930004) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1269911) (lf 1080959575597105176) (lf 1269911) (lf 1269911)) (node (lf 516151) (lf 1080981571735781462) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 6125057697579801018376) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 7305676356389798494246) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7305658333200028598407) (lf 3391835) (lf 8117540271112959230008) (lf 7305658333200028598407)) (node (lf 7315218469) (lf 10469670940) (lf 7315218469) (lf 7315218469)) (node (lf 893005) (lf 90166329114636) (lf 893005) (lf 893005)) (node (lf 16443662547) (lf 945847186716147724) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570207763) (lf 1080953531236483100) (lf 5570207763) (lf 5570207763)) (node (lf 33538930286613) (lf 14362001448) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241820693) (lf 1004418176765280294) (lf 6241820693) (lf 6241820693)) (node (lf 113643749955257345633878072) (lf 6789140490831622602772) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6107127819) (lf 1134986279256391696) (lf 6107127819) (lf 6107127819)) (node (lf 66524816023593) (lf 9150666024534118629430) (lf 66524816023593) (lf 66524816023593)) (node (lf 12839492372788973043788) (lf 1004423677276291154) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2056431) (lf 8117315080136474017828) (lf 2056431) (lf 2056431))) (node (node (lf 10805813393) (lf 1135007169977434136) (lf 10805813393) (lf 10805813393)) (node (lf 1630403) (lf 1135019264605585484) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 6789167505832317108232) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 891803992932794406) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 972870983906459690) (lf 1138821)) (node (lf 125355399856260) (lf 981896874993221656) (lf 125355399856260) (lf 125355399856260)) (node (lf 127008023109831) (lf 1117010363385823316) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 909801898767892488) (lf 15772246187) (lf 15772246187))) (node (node (lf 1812045835) (lf 3309933) (lf 120953527566396) (lf 1812045835)) (node (lf 16040452263) (lf 98961684070440) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998051014) (lf 134148203995148) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 112434676543674628493180980) (lf 97863514603532) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840616371656237074) (lf 981884785264377910) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 134702322458773) (lf 900819993112264756) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002144061472918) (lf 1004423675128807474) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599019) (lf 765693307761541140) (lf 16980599019) (lf 16980599019))) (node (node (lf 85835946946058649289785356) (lf 117657408552976) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138001260109979) (lf 1117002671636545600) (lf 138001260109979) (lf 138001260109979)) (node (lf 843877) (lf 134148204068959) (lf 843877) (lf 843877)) (node (lf 17249018049) (lf 828752498369429540) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 972875381952970802) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 1135043453861691416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 9150666044325327929434) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194347) (lf 828743699054886924) (lf 16175194347) (lf 16175194347))) (node (node (lf 81000833945388945089052676) (lf 3506553) (lf 115455969525842) (lf 81000833945388945089052676)) (node (lf 32439284441139) (lf 12482723880) (lf 32439284441139) (lf 32439284441139)) (node (lf 63228026216531) (lf 1004423673115541524) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147495) (lf 6979813388) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838921751) (lf 1080976073842098252) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669479) (lf 12080283700) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961290) (lf 122609103093820) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658419804) (lf 945837291111677972) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 221207) (lf 102258474024984) (lf 221207) (lf 221207)) (node (lf 4362575925) (lf 136352327729216) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 74773770108936) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 945846088681275428) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617368583) (lf 3178833) (lf 909828284765143096) (lf 2617368583)) (node (lf 3959808043) (lf 9150422815860589019164) (lf 3959808043) (lf 3959808043)) (node (lf 8634004080183119200394) (lf 74771019038728) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8657969261) (lf 945846087204503564) (lf 8657969261) (lf 8657969261))) (node (node (lf 7600842263877932630150) (lf 109960826740752) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 13690830888) (lf 1482805) (lf 1482805)) (node (lf 48933972369429) (lf 1004423674189283364) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 118754235842572) (lf 2039929) (lf 2039929))) (node (node (lf 48932092846089) (lf 79170474541072) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953558553) (lf 1117002670965456950) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 122608834904134) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056863) (lf 990873288862040084) (lf 1056863) (lf 1056863))) (node (node (lf 1237135) (lf 109963242799128) (lf 1237135) (lf 1237135)) (node (lf 1564855) (lf 16913072252) (lf 1564855) (lf 1564855)) (node (lf 16443547813) (lf 7453223270889304653832) (lf 16443547813) (lf 16443547813)) (node (lf 3522845) (lf 9002776811174164250662) (lf 3522845) (lf 3522845)))) (node (node (node (lf 22541666164741) (lf 3539291) (lf 101162318364728) (lf 22541666164741)) (node (lf 4093943821) (lf 117658213859356) (lf 4093943821) (lf 4093943821)) (node (lf 6241755149) (lf 122607492284428) (lf 6241755149) (lf 6241755149)) (node (lf 16846315731) (lf 1098969576328445964) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013707411) (lf 105564055535656) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864341) (lf 16912449576) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587207) (lf 122606687420454) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956283609) (lf 7748371182666264117268) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12550643867) (lf 98965710602256) (lf 12550643867) (lf 12550643867)) (node (lf 106115288719541) (lf 864793388674187322) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510733389981) (lf 122609640243282) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023647) (lf 765702100633337892) (lf 2023647) (lf 2023647))) (node (node (lf 303139) (lf 12482723864) (lf 303139) (lf 303139)) (node (lf 178126521466884) (lf 131955086458956) (lf 178126521466884) (lf 178126521466884)) (node (lf 66527500754985) (lf 765686710423339016) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522857) (lf 972868785957175334) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1098971775351881770) (lf 1138823)) (node (lf 30239724216359) (lf 13825064984) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 16107044948) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742797) (lf 9002956938666584981512) (lf 7315742797) (lf 7315742797))) (node (node (lf 5033517067) (lf 3408241) (lf 134148204101692) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 864791188308672552) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 1004396185324437524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664576181) (lf 891813885987192844) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516339626131) (lf 864793393975787578) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002839869819446395028) (lf 102266661453876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603545) (lf 122607492759602) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846315707) (lf 7748434233061047418900) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736230924) (lf 138548129792016) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1126004372998078618) (lf 9150503900445091135552) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 843811) (lf 134155384815724) (lf 843811) (lf 843811)) (node (lf 3187075) (lf 909817289648865316) (lf 3187075) (lf 3187075)))) (node (node (node (lf 106501) (lf 3260741) (lf 1098976173398392882) (lf 106501)) (node (lf 31338833174537) (lf 918820090991149084) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175256455500821782538) (lf 9298276037806919712880) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040943823) (lf 945837291111350284) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723147) (lf 3375485) (lf 9003002018643323879512) (lf 5301723147)) (node (lf 102816619602099) (lf 918839882200645672) (lf 102816619602099) (lf 102816619602099)) (node (lf 12470512451469814947858) (lf 122605479493652) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 7986798647) (lf 972886377069330444) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642887) (lf 688163) (lf 14429642887) (lf 14429642887)) (node (lf 135801968320663) (lf 131953475846196) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439179) (lf 6979838012) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852565098911132447113276) (lf 1098959680723976212) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 778263) (lf 113254932480024) (lf 778263) (lf 778263)) (node (lf 8389140541) (lf 13691846732) (lf 8389140541) (lf 8389140541)) (node (lf 8929278100447367282850) (lf 6567707497755597504520) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326229) (lf 972867686445547556) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10134560903) (lf 3162451) (lf 1098979471933276216) (lf 10134560903)) (node (lf 129204361715851) (lf 9150449837458353291292) (lf 129204361715851) (lf 129204361715851)) (node (lf 630859) (lf 1004418174752014344) (lf 630859) (lf 630859)) (node (lf 7986913395) (lf 90167201529868) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035172900632860393480) (lf 1335320) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325255864371) (lf 981897974504865832) (lf 64325255864371) (lf 64325255864371)) (node (lf 5704933397) (lf 1099000915631702052) (lf 5704933397) (lf 5704933397)) (node (lf 66528306077785) (lf 120953527566348) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84628054252196339615170568) (lf 6641530507245635469328) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279136281) (lf 927841584434233398) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398294557) (lf 1004421477716131914) (lf 51133398294557) (lf 51133398294557)) (node (lf 974943) (lf 1098959680724336660) (lf 974943) (lf 974943))) (node (node (lf 8191210140627507527822) (lf 1080962874132037656) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11806492703664705601592) (lf 8855365009061525962828) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7986815079) (lf 738665112927502344) (lf 7986815079) (lf 7986815079)) (node (lf 3522847) (lf 7969822193439333613606) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9740061028098481635332) (lf 3514795) (lf 1098987168514752572) (lf 9740061028098481635332)) (node (lf 1351139265865924644) (lf 138548935098396) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 1679562) (lf 14965768204) (lf 1679562) (lf 1679562)) (node (lf 2007157) (lf 891806189405683724) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 1597480) (lf 12013756563) (lf 12013756563)) (node (lf 64324987297813) (lf 98967723868206) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215052822) (lf 1004403883382341674) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315284696) (lf 738671709997269012) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12550627467) (lf 837748701165731856) (lf 12550627467) (lf 12550627467)) (node (lf 105565532897460) (lf 1135017069743407162) (lf 105565532897460) (lf 105565532897460)) (node (lf 121510666272924) (lf 122610042863704) (lf 121510666272924) (lf 121510666272924)) (node (lf 9445859000902036996286) (lf 765702103586127908) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1351843) (lf 918839882200645656) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 9298276018015710412876) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004648) (lf 801715507710803976) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3408175) (lf 91266713714726) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155653) (lf 3309875) (lf 828755793951522858) (lf 155653)) (node (lf 3557105701) (lf 13422460952) (lf 3557105701) (lf 3557105701)) (node (lf 1468229558850871302) (lf 119860592590926) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 7315742795) (lf 9002839845076273135624) (lf 7315742795) (lf 7315742795))) (node (node (lf 79174032212100) (lf 3342691) (lf 115455969345596) (lf 79174032212100)) (node (lf 11142328850567594852390) (lf 11677319208) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5302214727) (lf 118753631862796) (lf 5302214727) (lf 5302214727)) (node (lf 66528305913909) (lf 93465468026892) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 15944596496403) (lf 837768497676632116) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702591025331) (lf 8855355985369596788782) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441649815) (lf 122606955855914) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410180837560) (lf 7969741118750436147220) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 15944730714125) (lf 918813494458548240) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064487979) (lf 119859250413626) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 122610311299164) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 801730900873592868) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1335435) (lf 3350935) (lf 972870985248866346) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 138546787287064) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118760746303624) (lf 131955757547606) (lf 118760746303624) (lf 118760746303624)) (node (lf 8389501005) (lf 990866692060708872) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624500363) (lf 3277173) (lf 111057923014730) (lf 13624500363)) (node (lf 12886327440) (lf 12214255656) (lf 12886327440) (lf 12886327440)) (node (lf 184725470298188) (lf 1004411578487455764) (lf 184725470298188) (lf 184725470298188)) (node (lf 1135043461982863588) (lf 101162317971468) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 98966046916740) (lf 1116999922857476160) (lf 98966046916740) (lf 98966046916740)) (node (lf 65424633258023) (lf 13423247412) (lf 65424633258023) (lf 65424633258023)) (node (lf 136354006221000) (lf 1004418177973239864) (lf 136354006221000) (lf 136354006221000)) (node (lf 2072701) (lf 828743699323617300) (lf 2072701) (lf 2072701))) (node (node (lf 990879889489084564) (lf 918820090991050776) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35738222026781) (lf 1116998268757901376) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 801715503818178568) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 1098968476816998436) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 3227975) (lf 9002956961756329164850) (lf 11074084997)) (node (lf 57727112224777) (lf 9150368772665060474908) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314784459) (lf 12818677855) (lf 129207314784459) (lf 129207314784459)) (node (lf 8855513644349823500462) (lf 747687700647411724) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745239183) (lf 3539325) (lf 1098999263142969436) (lf 11745239183)) (node (lf 102816619585683) (lf 112163608428584) (lf 102816619585683) (lf 102816619585683)) (node (lf 981902380672499858) (lf 1004403882979688484) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130743) (lf 990902974870536204) (lf 16712130743) (lf 16712130743))) (node (node (lf 48929945346057) (lf 14631067738) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653868811560468630) (lf 7527136373262611120182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 14966161468) (lf 120410684874907) (lf 120410684874907)) (node (lf 140754468946164) (lf 945837292588253204) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1319055) (lf 810743593928343576) (lf 1319055) (lf 1319055)) (node (lf 8389107741) (lf 117661166649428) (lf 8389107741) (lf 8389107741)) (node (lf 7047258149) (lf 666607518621007880) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 1098968476817391652) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 7969939296925250109496) (lf 11208417415)) (node (lf 8633913991695749628042) (lf 918820091528314908) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5167996941) (lf 1099000913752653832) (lf 5167996941) (lf 5167996941)) (node (lf 7718199347) (lf 91263491948556) (lf 7718199347) (lf 7718199347))) (node (node (lf 1543675923) (lf 837759151358033948) (lf 1543675923) (lf 1543675923)) (node (lf 64324987412517) (lf 688168) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385237) (lf 122606687060006) (lf 5973385237) (lf 5973385237)) (node (lf 113643749955258445950812216) (lf 6125057704176870785044) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3959660571) (lf 918813493921382416) (lf 3959660571) (lf 3959660571)) (node (lf 66524279119913) (lf 119858981978166) (lf 66524279119913) (lf 66524279119913)) (node (lf 51132995575837) (lf 1099000918181838922) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105567) (lf 7305658340891777351716) (lf 2105567) (lf 2105567))) (node (node (lf 2214797329) (lf 12214255640) (lf 2214797329) (lf 2214797329)) (node (lf 17248559289) (lf 13690896460) (lf 17248559289) (lf 17248559289)) (node (lf 16040911047) (lf 8117315064743311228936) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 91266444918822) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 828755797172748330) (lf 155659)) (node (lf 125906229436549) (lf 136352864600088) (lf 125906229436549) (lf 125906229436549)) (node (lf 113812943986823) (lf 9150666037728258162766) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943787) (lf 74774038937608) (lf 16040943787) (lf 16040943787))) (node (node (lf 109960827576452) (lf 3309929) (lf 118754504278076) (lf 109960827576452)) (node (lf 11745452175) (lf 109963242799144) (lf 11745452175) (lf 11745452175)) (node (lf 113813078204559) (lf 14966128652) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676557187077582389300) (lf 97860561813516) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 46732801187861) (lf 1135006073083625524) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973625493) (lf 1116988373153251374) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 122607492366386) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615675) (lf 6789167512429386874900) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237020685) (lf 9664364560) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550600218) (lf 9298276008120105762874) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 1099000919389798492) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 7453313358275015016484) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1089541) (lf 3473729) (lf 7969822200036403380274) (lf 1089541)) (node (lf 1035927981531652258) (lf 16107044888) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14497161352) (lf 131956025983066) (lf 14497161352) (lf 14497161352)) (node (lf 7584210991) (lf 747678904554258444) (lf 7584210991) (lf 7584210991))) (node (node (lf 1946296333) (lf 3424633) (lf 9002984000946279481426) (lf 1946296333)) (node (lf 131954281660560) (lf 918836583665713192) (lf 131954281660560) (lf 131954281660560)) (node (lf 1728595) (lf 972858889748545556) (lf 1728595) (lf 1728595)) (node (lf 1135043461982748852) (lf 115454224334860) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1677910023) (lf 13691543628) (lf 1677910023) (lf 1677910023)) (node (lf 101717107957911) (lf 927840484922605620) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354006221000) (lf 122607895412792) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329366109) (lf 9002839851673342902292) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270363) (lf 1134992876326060056) (lf 270363) (lf 270363)) (node (lf 4094124061) (lf 119859653066816) (lf 4094124061) (lf 4094124061)) (node (lf 1990887) (lf 909801896485683208) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 909817291930681380) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3162443) (lf 97863783481394) (lf 1006706695)) (node (lf 10920940896786378440712) (lf 9150404801462079504412) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 129206509461643) (lf 1004393985495842824) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211049) (lf 90163980304396) (lf 7584211049) (lf 7584211049))) (node (node (lf 11745222791) (lf 3441023) (lf 11745222791) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 136352864600104) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133264076883) (lf 1004413778584485924) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577781943) (lf 115455700910092) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945329673) (lf 1135039058432458864) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772813337) (lf 9298023804341949300790) (lf 31339772813337) (lf 31339772813337)) (node (lf 8191345281055680184474) (lf 990900776048754758) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140754468896988) (lf 972858890352525332) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1269903) (lf 819754091852234776) (lf 1269903) (lf 1269903)) (node (lf 516143) (lf 14631370842) (lf 516143) (lf 516143)) (node (lf 958565) (lf 6272631650169745866760) (lf 958565) (lf 958565)) (node (lf 3440925) (lf 7969759143044550311974) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122313) (lf 3440987) (lf 972878681561825336) (lf 1122313)) (node (lf 4093992973) (lf 1080949679992766492) (lf 4093992973) (lf 4093992973)) (node (lf 630797) (lf 122606552645644) (lf 630797) (lf 630797)) (node (lf 16443662515) (lf 972868784883023884) (lf 16443662515) (lf 16443662515))) (node (node (lf 5570453523) (lf 1134996726765027356) (lf 5570453523) (lf 5570453523)) (node (lf 64325524332597) (lf 14630469672) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327672045589) (lf 972868785353195558) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905775554777) (lf 738671706776043540) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 6107389979) (lf 95667175669776) (lf 6107389979) (lf 6107389979)) (node (lf 66524816023577) (lf 9298276005921082507318) (lf 66524816023577) (lf 66524816023577)) (node (lf 105181121517887267174711324) (lf 115455701016658) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2056415) (lf 747687705076613156) (lf 2056415) (lf 2056415))) (node (node (lf 12953329821) (lf 864793387331960856) (lf 12953329821) (lf 12953329821)) (node (lf 1663171) (lf 8043744298613848326220) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 765686707470549000) (lf 15503777959) (lf 15503777959)) (node (lf 3375401) (lf 909818391442309158) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 990885382684377130) (lf 1204357)) (node (lf 1026919682161262724) (lf 13690830872) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 118211393151111) (lf 14630469716) (lf 118211393151111) (lf 118211393151111)) (node (lf 1126030764498567338) (lf 7969939270536971042824) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 2885787659) (lf 3211631) (lf 1098999263142838332) (lf 2885787659)) (node (lf 16040452239) (lf 12080021544) (lf 16040452239) (lf 16040452239)) (node (lf 999912930287337614) (lf 134155384815628) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 112434676557187076642734132) (lf 97863783038988) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 83418980840614172431630340) (lf 12215148598) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 828761849185206420) (lf 819754093865517108) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798001593970114710) (lf 97863514710066) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 9002776801278559600660) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736280084) (lf 119856431841296) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001260044443) (lf 1135017070146060352) (lf 138001260044443) (lf 138001260044443)) (node (lf 942181) (lf 134155384815720) (lf 942181) (lf 942181)) (node (lf 17248952513) (lf 828752498637864996) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 73733) (lf 3178821) (lf 990889780730888242) (lf 73733)) (node (lf 31338833174565) (lf 810733698323644444) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829979639883) (lf 136355548954736) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194343) (lf 81367887151116) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 3539321) (lf 1098993765584797778) (lf 1171471)) (node (lf 92487031319406406334308386) (lf 1116994970222805032) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 50033618214931) (lf 81370840555540) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147479) (lf 7248248844) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 13825761358) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669463) (lf 1080962874132299828) (lf 135802102669463) (lf 135802102669463)) (node (lf 104575551798932480008470554) (lf 122609640030268) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672658419772) (lf 972858889278554132) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 221199) (lf 105557411561496) (lf 221199) (lf 221199)) (node (lf 35738221977629) (lf 138551351017536) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925315) (lf 74774038544392) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 945846088949710884) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764852231) (lf 3211601) (lf 972878680487854136) (lf 4764852231)) (node (lf 7181033515) (lf 900825489059872796) (lf 7181033515) (lf 7181033515)) (node (lf 8634058123378647646346) (lf 74773166522376) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13577380161132323242088) (lf 972867685371379724) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1187857) (lf 10939924496) (lf 1187857) (lf 1187857)) (node (lf 33538930286643) (lf 1080976068271767592) (lf 33538930286643) (lf 33538930286643)) (node (lf 6241820755) (lf 90166933577764) (lf 6241820755) (lf 6241820755)) (node (lf 66528440393833) (lf 118754504278028) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84626873552489231146975240) (lf 9663873040) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524816023607) (lf 112162400469046) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 108858899685446) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 990873289130475540) (lf 1007735) (lf 1007735))) (node (node (lf 1826967) (lf 918833285130780696) (lf 1826967) (lf 1826967)) (node (lf 1564847) (lf 1135039060915486832) (lf 1564847) (lf 1564847)) (node (lf 16376438948) (lf 7969732104954111623176) (lf 16376438948) (lf 16376438948)) (node (lf 3408159) (lf 801731997163995174) (lf 3408159) (lf 3408159)))) (node (node (node (lf 22541666230281) (lf 3244381) (lf 1098979471933669432) (lf 22541666230281)) (node (lf 7315365925) (lf 119857237147676) (lf 7315365925) (lf 7315365925)) (node (lf 7315496973) (lf 105015708942348) (lf 7315496973) (lf 7315496973)) (node (lf 16846315699) (lf 801734195516096524) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161191059) (lf 107215269134376) (lf 14161191059) (lf 14161191059)) (node (lf 33538661720085) (lf 1117024657037197352) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151174) (lf 105014501408806) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956283577) (lf 7969732111551181389844) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698127515) (lf 900819990696345616) (lf 14698127515) (lf 14698127515)) (node (lf 136901614297269) (lf 105565599039546) (lf 136901614297269) (lf 136901614297269)) (node (lf 139103053766813) (lf 1099000918718709842) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023615) (lf 7305676355290286866468) (lf 2023615) (lf 2023615))) (node (node (lf 319523) (lf 1080966172666970136) (lf 319523) (lf 319523)) (node (lf 178127595208708) (lf 136353133035596) (lf 178127595208708) (lf 178127595208708)) (node (lf 66528037642281) (lf 765686710691774472) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391789) (lf 972868786225610790) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 891806191687614506) (lf 1204359)) (node (lf 56628540137479) (lf 1080977167783411736) (lf 56628540137479) (lf 56628540137479)) (node (lf 8486466154191170060422) (lf 16643981396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194661) (lf 8117540244724680163336) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476787339) (lf 3457393) (lf 108858899759174) (lf 11476787339)) (node (lf 12953444497) (lf 109963377033256) (lf 12953444497) (lf 12953444497)) (node (lf 7583948877) (lf 1004400583371014164) (lf 7583948877) (lf 7583948877)) (node (lf 139104933028069) (lf 909828284765110284) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 99516339626117) (lf 12483584058) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098977826827436180) (lf 900825490670485556) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882073) (lf 1099000916571226162) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846250203) (lf 7969795161945964691476) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506572230805) (lf 85764591550488) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126004372998013082) (lf 9298077853035035983936) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942187) (lf 666607512983797768) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 972867685371576356) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3293509) (lf 891810590002561074) (lf 2483200005)) (node (lf 57728185999399) (lf 927827290380107804) (lf 57728185999399) (lf 57728185999399)) (node (lf 12175328513094859710474) (lf 105013293342740) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16040943791) (lf 990873288056143884) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301723143) (lf 3391869) (lf 118754504409176) (lf 5301723143)) (node (lf 100617462112403) (lf 105558753935400) (lf 100617462112403) (lf 100617462112403)) (node (lf 12470512453668838203410) (lf 1099000914557960212) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 7986667575) (lf 108858631045132) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 1335380) (lf 14429905047) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 136351522422836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439131) (lf 14966128700) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792886373586534460) (lf 891794097328144404) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 516111) (lf 5637472280) (lf 516111) (lf 516111)) (node (lf 68723839311901) (lf 1080976074177642572) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 6789068426640514777096) (lf 1876069) (lf 1876069)) (node (lf 3375385) (lf 972867686713983012) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208302727) (lf 3277139) (lf 891813888269008952) (lf 11208302727)) (node (lf 837765199679471754) (lf 9298023790048298139676) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7315497035) (lf 1004421473286946824) (lf 7315497035) (lf 7315497035)) (node (lf 8255348851) (lf 1098968476816801804) (lf 8255348851) (lf 8255348851))) (node (node (lf 9731956873) (lf 136352529055768) (lf 9731956873) (lf 9731956873)) (node (lf 33538661834789) (lf 13825065000) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327135158293) (lf 1004396186532397094) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077753) (lf 1098999263142838284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84628054252200188107210760) (lf 900805697044971536) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35737953542185) (lf 113261912113206) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718605901) (lf 111057654505546) (lf 68725718605901) (lf 68725718605901)) (node (lf 115457138689183988937637950) (lf 1098959680724369428) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1318945) (lf 864791188308672536) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268288241696) (lf 9150512914241415659596) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 6272640657369000624136) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 828753597881057318) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740061028098951421958) (lf 3162467) (lf 972888576092618812) (lf 9740061028098951421958)) (node (lf 1351139265865924620) (lf 9150666010240467468316) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 14765629642) (lf 108858027065356) (lf 14765629642) (lf 14765629642)) (node (lf 68727597867123) (lf 909820588183601164) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161240211) (lf 131952334995496) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 9150404811357684154414) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 122606955495466) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315284664) (lf 9002749779680795328532) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14698111115) (lf 105562780467216) (lf 14698111115) (lf 14698111115)) (node (lf 136351858475188) (lf 112162668904506) (lf 136351858475188) (lf 136351858475188)) (node (lf 138553297944732) (lf 118754504335448) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105473) (lf 765702103854563364) (lf 2105473) (lf 2105473))) (node (node (lf 1368227) (lf 12885426200) (lf 1368227) (lf 1368227)) (node (lf 56630687948871) (lf 963883575726997582) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282196226605860044840) (lf 828737102253850632) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3457327) (lf 1098969576329019430) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 286725) (lf 3326259) (lf 7453313361573549899818) (lf 286725)) (node (lf 2751766533) (lf 117661166649368) (lf 2751766533) (lf 2751766533)) (node (lf 1468229559387742214) (lf 131955220676686) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7315742763) (lf 972852292208787464) (lf 7315742763) (lf 7315742763))) (node (node (lf 900799099506311300) (lf 3178857) (lf 1098993765584617532) (lf 900799099506311300)) (node (lf 11142328850567594852366) (lf 1116988373152940072) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5302181903) (lf 122610042732556) (lf 5302181903) (lf 5302181903)) (node (lf 68727329300565) (lf 93465736462348) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 29139004497941) (lf 107214463991860) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 9150503890549486485550) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 122606955888682) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056315) (lf 747678908983590932) (lf 2056315) (lf 2056315))) (node (node (lf 18143888187405) (lf 112159850332176) (lf 18143888187405) (lf 18143888187405)) (node (lf 32439015923739) (lf 131953878499386) (lf 32439015923739) (lf 32439015923739)) (node (lf 778331) (lf 120953527591004) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 9002812838871671652388) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597579) (lf 3375425) (lf 93465736970282) (lf 1597579)) (node (lf 100617059360903) (lf 14362001432) (lf 100617059360903) (lf 100617059360903)) (node (lf 13490503816) (lf 136353804124246) (lf 13490503816) (lf 13490503816)) (node (lf 110016824881924623630630988) (lf 74774039298056) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 909820593553129611) (lf 3309941) (lf 1098989367538319434) (lf 909820593553129611)) (node (lf 16107700398) (lf 1116992771199516712) (lf 16107700398) (lf 16107700398)) (node (lf 184723188580368) (lf 1004413777510744084) (lf 184723188580368) (lf 184723188580368)) (node (lf 1135043461982863540) (lf 1098979471933243404) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 98966516703364) (lf 1135012670153392192) (lf 98966516703364) (lf 98966516703364)) (node (lf 93696104730989123407855638) (lf 918833285667848244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564376776) (lf 972882535221231672) (lf 14564376776) (lf 14564376776)) (node (lf 68727732084845) (lf 7748461254658811691028) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 120957017759898) (lf 10469212184) (lf 120957017759898) (lf 120957017759898)) (node (lf 68723839311931) (lf 1135012667535818816) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 828737101985054728) (lf 1876163) (lf 1876163)) (node (lf 3178761) (lf 891802893152731172) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3260743) (lf 972875383295377458) (lf 11074183301)) (node (lf 57728185999369) (lf 7527082315773431414812) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410282221707) (lf 74773166129160) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974385) (lf 765702099425329164) (lf 1974385) (lf 1974385))) (node (node (lf 13892722831) (lf 3359103) (lf 134148204101736) (lf 13892722831)) (node (lf 133603213631667) (lf 13422460968) (lf 133603213631667) (lf 133603213631667)) (node (lf 1089988771729391762) (lf 122606552842276) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880279) (lf 111057654333452) (lf 16577880279) (lf 16577880279))) (node (node (lf 18143619751945) (lf 16107462768) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515577) (lf 864791189650931766) (lf 1515577) (lf 1515577)) (node (lf 138003407855771) (lf 134155384815676) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975708) (lf 945837292856688660) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1564833) (lf 837765192095219736) (lf 1564833) (lf 1564833)) (node (lf 532543) (lf 1638484) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 666607518889443336) (lf 7852630117) (lf 7852630117)) (node (lf 3522841) (lf 6789167522324991524902) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355901063) (lf 3539287) (lf 8117513249515194957880) (lf 13355901063)) (node (lf 4093992997) (lf 112160655638556) (lf 4093992997) (lf 4093992997)) (node (lf 59928551710733) (lf 81370235961356) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577896691) (lf 891803990382395404) (lf 16577896691) (lf 16577896691))) (node (node (lf 1812111379) (lf 864780749122306076) (lf 1812111379) (lf 1812111379)) (node (lf 64324987412501) (lf 136347495596072) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610133) (lf 1004411579695415334) (lf 64327403610133) (lf 64327403610133)) (node (lf 113643491687329514818043960) (lf 6272631656766815633428) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6107144219) (lf 79170474672144) (lf 6107144219) (lf 6107144219)) (node (lf 66524279119897) (lf 131953610063926) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718556701) (lf 1004421478253002834) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105535) (lf 7453232293481722200100) (lf 2105535) (lf 2105535))) (node (node (lf 4362346521) (lf 1080963973643681816) (lf 4362346521) (lf 4362346521)) (node (lf 17248559265) (lf 1080976068271833164) (lf 17248559265) (lf 17248559265)) (node (lf 16040911015) (lf 747672311913824264) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 91266713354278) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 9518673074317735018500) (lf 3424567) (lf 891806189405831210) (lf 9518673074317735018500)) (node (lf 98967120789636) (lf 138551887888408) (lf 98967120789636) (lf 98967120789636)) (node (lf 127008023060679) (lf 14362001492) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250187) (lf 1098953083654209544) (lf 16846250187) (lf 16846250187))) (node (node (lf 1138699) (lf 3342697) (lf 1098997064119550012) (lf 1138699)) (node (lf 16040452267) (lf 918833285130780712) (lf 16040452267) (lf 16040452267)) (node (lf 131405532717199) (lf 7248535564) (lf 131405532717199) (lf 131405532717199)) (node (lf 112434676557187077582258228) (lf 891810587452260364) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 83417800140907063963435012) (lf 837769597188259894) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702591025317) (lf 119858445107246) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 1004411580500721714) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255135803) (lf 765693304540315668) (lf 8255135803) (lf 8255135803))) (node (node (lf 51131384569877) (lf 1116971880478834704) (lf 51131384569877) (lf 51131384569877)) (node (lf 102816351084699) (lf 918844288031883328) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 7248609375) (lf 1827031) (lf 1827031)) (node (lf 17249050817) (lf 7748461263454904713252) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 872488965) (lf 3506497) (lf 9002839868166017318962) (lf 872488965)) (node (lf 1035923583015338118) (lf 16643981336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 136354072559706) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 765693303332175884) (lf 7449731119) (lf 7449731119))) (node (node (lf 5167521805) (lf 3449251) (lf 990907373722501202) (lf 5167521805)) (node (lf 16107700368) (lf 927843783054671912) (lf 16107700368) (lf 16107700368)) (node (lf 50033618231379) (lf 1004421474092253204) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023543) (lf 118753161871372) (lf 2023543) (lf 2023543))) (node (node (lf 3691192343) (lf 13691805772) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669491) (lf 8043708256622689763380) (lf 135802102669491) (lf 135802102669491)) (node (lf 16644776136) (lf 1099000916973879352) (lf 16644776136) (lf 16644776136)) (node (lf 68727329366077) (lf 891794094777925652) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270359) (lf 98959536488472) (lf 270359) (lf 270359)) (node (lf 8389107771) (lf 8855419045659984740416) (lf 8389107771) (lf 8389107771)) (node (lf 1892547) (lf 972852292208394248) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 7969939285930133831716) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617319431) (lf 3195211) (lf 1098976173398786098) (lf 2617319431)) (node (lf 10920940896786378424328) (lf 900822190524940316) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8634058124478226456770) (lf 1004400582565707784) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 70926084186217) (lf 891802890870751244) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13892706439) (lf 3506559) (lf 13892706439) (lf 13892706439)) (node (lf 8929061900174174208146) (lf 927853678659469352) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5973385299) (lf 1004418176631062564) (lf 5973385299) (lf 5973385299)) (node (lf 16577650871) (lf 115455969345548) (lf 16577650871) (lf 16577650871))) (node (node (lf 48932092846101) (lf 702640708586242064) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524279136309) (lf 918844287360794678) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675162) (lf 1004423676470984774) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 972858890620960788) (lf 1056891) (lf 1056891))) (node (node (lf 1564827) (lf 837768490630152216) (lf 1564827) (lf 1564827)) (node (lf 1581247) (lf 16107765872) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 6789140484234552836104) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 765703203097755686) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13745036271623) (lf 3473755) (lf 972878681830260792) (lf 13745036271623)) (node (lf 7315365931) (lf 1116978477548601372) (lf 7315365931) (lf 7315365931)) (node (lf 7315496973) (lf 105014500835340) (lf 7315496973) (lf 7315496973)) (node (lf 16577880275) (lf 91266444738572) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 100066497314856) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 16107044904) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852433429) (lf 1004421475300212774) (lf 7852433429) (lf 7852433429)) (node (lf 136905775554745) (lf 7305649324896429572116) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537361555) (lf 7527082309176361648144) (lf 10537361555) (lf 10537361555)) (node (lf 66524279021593) (lf 900825491073138746) (lf 66524279021593) (lf 66524279021593)) (node (lf 12839492372788570325020) (lf 122609640210514) (lf 12839492372788570325020) (lf 12839492372788570325020)) (node (lf 2056383) (lf 747687705345048612) (lf 2056383) (lf 2056383))) (node (node (lf 12953329809) (lf 109963645501464) (lf 12953329809) (lf 12953329809)) (node (lf 1728707) (lf 117661435084876) (lf 1728707) (lf 1728707)) (node (lf 1108016365720617126) (lf 7305676339897124077576) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424553) (lf 945847188192903206) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1335429) (lf 3211577) (lf 93465468174378) (lf 1335429)) (node (lf 1026919682161262724) (lf 1080976068271767576) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466157489772093634) (lf 1117012562409111636) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584194667) (lf 8117513223126915891208) (lf 7584194667) (lf 7584194667))) (node (node (lf 5033271307) (lf 3285391) (lf 7248609340) (lf 5033271307)) (node (lf 96218744414351) (lf 1135006070465789992) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978770998050958) (lf 1004392886789505044) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104933028083) (lf 1098976173398310924) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83418980840616371454885892) (lf 1080963977066709046) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1098979476296319140) (lf 100067638165556) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777753) (lf 122607492726834) (lf 1777753) (lf 1777753)) (node (lf 16980598971) (lf 6789203541226405904404) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127663781805736280076) (lf 131951059927056) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 855786745484361882) (lf 112163071557696) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 876647) (lf 134153237332076) (lf 876647) (lf 876647)) (node (lf 1157563659344281792) (lf 9002839860469435924516) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 97863514685490) (lf 1409392645)) (node (lf 22542605918217) (lf 837755296490520604) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081278475) (lf 138554572243056) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194319) (lf 891794094777597964) (lf 16175194319) (lf 16175194319))) (node (node (lf 3154255887) (lf 3187075) (lf 1098993765584830546) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 1135009369000722472) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12470512453668972429395) (lf 122605479460884) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 8121147447) (lf 134148203708428) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 13826023502) (lf 14429642899) (lf 14429642899)) (node (lf 100617327796375) (lf 117659824472116) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 122610042732604) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 81370840268820) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778267) (lf 13422100504) (lf 778267) (lf 778267)) (node (lf 68723839311925) (lf 927853686846767180) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925283) (lf 1098953083653816328) (lf 1925283) (lf 1925283)) (node (lf 3277077) (lf 9002956954059747770404) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3244369) (lf 101162049568824) (lf 4765048839)) (node (lf 102816082649227) (lf 864776895999770652) (lf 102816082649227) (lf 102816082649227)) (node (lf 8634058124478159274122) (lf 122604673794056) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17181843694) (lf 990882084149297164) (lf 17181843694) (lf 17181843694))) (node (node (lf 1140973577) (lf 13086556184) (lf 1140973577) (lf 1140973577)) (node (lf 31339638579237) (lf 1117004865827602472) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995624981) (lf 122606553202724) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528440295481) (lf 1098997064119549964) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 84628054144109948558278664) (lf 1116971880478343184) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 31339772715033) (lf 8855355989767643299894) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398294605) (lf 122608834936902) (lf 51133398294605) (lf 51133398294605)) (node (lf 1007711) (lf 9003001981259928535060) (lf 1007711) (lf 1007711))) (node (node (lf 1564815) (lf 98961684070424) (lf 1564815) (lf 1564815)) (node (lf 1581121) (lf 927853679062138956) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 8117306057544056471560) (lf 1892455) (lf 1892455)) (node (lf 3440927) (lf 801732000385220646) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9739988966106397196292) (lf 3277149) (lf 108858631045180) (lf 9739988966106397196292)) (node (lf 7315169293) (lf 131951865233436) (lf 7315169293) (lf 7315169293)) (node (lf 14765629642) (lf 122607894986764) (lf 14765629642) (lf 14765629642)) (node (lf 16309182643) (lf 828755793682972684) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 119857706909736) (lf 12013723795) (lf 12013723795)) (node (lf 64325524299813) (lf 1135039055815114792) (lf 64325524299813) (lf 64325524299813)) (node (lf 103366625961301253300994070) (lf 122606687453222) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136905641107641) (lf 8117306064141126238228) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12550627475) (lf 819734302656217104) (lf 12550627475) (lf 12550627475)) (node (lf 136902151184567) (lf 9150449853951027707962) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103053652125) (lf 990910671653404760) (lf 139103053652125) (lf 139103053652125)) (node (lf 1958111) (lf 7969759141945038684196) (lf 1958111) (lf 1958111))) (node (node (lf 352291) (lf 1116994970222805016) (lf 352291) (lf 352291)) (node (lf 178127595274244) (lf 138552156323916) (lf 178127595274244) (lf 178127595274244)) (node (lf 13282196226605860044900) (lf 801715504489578504) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457325) (lf 9002983976757023670310) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 891806191956049962) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 688152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466157489704943750) (lf 16912449620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930637) (lf 972852293282758664) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624270987) (lf 3482023) (lf 1098987168515063878) (lf 13624270987)) (node (lf 16174817455) (lf 918834384642424872) (lf 16174817455) (lf 16174817455)) (node (lf 5302231057) (lf 828743701672427540) (lf 5302231057) (lf 5302231057)) (node (lf 139104933028021) (lf 972878680487821324) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 810733704834072708) (lf 1080966176089964602) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1098979476296204436) (lf 7527136372163099492404) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526426865689) (lf 122607895019576) (lf 66526426865689) (lf 66526426865689)) (node (lf 16846250171) (lf 801722104512135188) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682645) (lf 810733698323546136) (lf 121506840682645) (lf 121506840682645)) (node (lf 9224227823600260169882) (lf 113262583201856) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13060808272824844976162) (lf 738665108095467528) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3285391) (lf 990882084149493796) (lf 3285391) (lf 3285391)))) (node (node (node (lf 172037) (lf 3342661) (lf 909824988512075826) (lf 172037)) (node (lf 57727112241161) (lf 10469310492) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410416455883) (lf 122608834625599) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911055) (lf 81370839941132) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 3416479) (lf 1098997064119681112) (lf 5301985295)) (node (lf 133602945179827) (lf 12885426216) (lf 133602945179827) (lf 133602945179827)) (node (lf 133605361377491) (lf 1004393987374891044) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 108858899480588) (lf 16712130803) (lf 16712130803))) (node (node (lf 963870385950048390) (lf 1597524) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 138550545711156) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003542139083) (lf 7248273468) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245789) (lf 909808495837659156) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86441664369572614215221262) (lf 327704) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 4094074909) (lf 1117004871196672076) (lf 4094074909) (lf 4094074909)) (node (lf 7315726437) (lf 666607515668217864) (lf 7315726437) (lf 7315726437)) (node (lf 3408153) (lf 990882084955062308) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355786375) (lf 3293523) (lf 891813888537444408) (lf 13355786375)) (node (lf 1053944579064422562) (lf 918844285615964188) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5167996941) (lf 1004423672310235144) (lf 5167996941) (lf 5167996941)) (node (lf 7852679251) (lf 765703198936973324) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715081) (lf 85764591607836) (lf 10805715081) (lf 10805715081)) (node (lf 33538661834773) (lf 1080977167783411752) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241853525) (lf 1004400584578973734) (lf 6241853525) (lf 6241853525)) (node (lf 66528305946681) (lf 7248609292) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 84628054252200188107194376) (lf 702640712344371216) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35737953542169) (lf 12214501430) (lf 35737953542169) (lf 35737953542169)) (node (lf 51133398229021) (lf 122609103339594) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105595) (lf 6272640672762163413028) (lf 2105595) (lf 2105595))) (node (node (lf 2214830105) (lf 109963377033240) (lf 2214830105) (lf 2214830105)) (node (lf 11806492703664705601568) (lf 9298086866831360507980) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 6789149491433807593480) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 828753598149492774) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740061028098951421956) (lf 3195235) (lf 111057654333500) (lf 9740061028098951421956)) (node (lf 1351139265865875468) (lf 9298275991627431346204) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 14765629642) (lf 122608834625548) (lf 14765629642) (lf 14765629642)) (node (lf 68727597867109) (lf 945849385739436044) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161436819) (lf 136352529055784) (lf 14161436819) (lf 14161436819)) (node (lf 93091568025198314593222676) (lf 918844286823923758) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415315) (lf 1004411579963850794) (lf 135804250415315) (lf 135804250415315)) (node (lf 9445854497302812229816) (lf 6567788569145960087572) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698373275) (lf 918844284810657808) (lf 14698373275) (lf 14698373275)) (node (lf 136352328261814) (lf 9298077849736501100602) (lf 136352328261814) (lf 136352328261814)) (node (lf 1135028616763637916) (lf 122610042896472) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067577) (lf 6789203550022498926628) (lf 8658067577) (lf 8658067577))) (node (node (lf 1400995) (lf 1116998268757737496) (lf 1400995) (lf 1400995)) (node (lf 47834057990151) (lf 13825114190) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860028456) (lf 7969822176946659196936) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3162419) (lf 801734196187250730) (lf 3162419) (lf 3162419)))))))
set_option maxRecDepth 524288 in
private def p34154 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14f40ed47d58faa06fa7fbcf051e1613947fb51dd807e0fda8edd1a3022d1fbe45787eea3b3204c432c87b10c9203e457880ea3af05cc0d051d5831636d210ac22b045a00442d08214a3a71a448e8c3f7239f20f445351bf81d246ba7f8d1bf1fe14736146809d04c11fb63fc87eca39706840ba85788f731ee445351c980ba01a421451c780d217b420f51c584021c5c38882d0819b0334064802a8b4f00642d38212804316bc010822ea38723d432b51c189c613642778f40a31f47048c789b706a62a728c7c369231d47064fc8b4306ae2ae2263c3ef098d3c1627184ef1e0946fe26c84ef1e0546f60fd8045232e168410951bb83c60e940b281949c1305f406081da8fa720cc3e94dc582da1c3c25785369b871c5c1cc4bab84b20e6254dc51915d5277628f8519144d23d631a86330b7522b645788ac91b3236447a89b506aa26c247ac36d06b62a6a46cc36f06b20dac4ee48d791b2235c1b688f491b30dbc1b588d897472eac5d14baf9c1636cc0c58dc497572eac2578bae832338246e1818f032236726e1cdc3031636c2704cdbf1b52063470451b980ba46de0218084a36b118c23a8ecaa3671ffc41a51b19eae136c85851af807e04548d1d16907ed131e33b84c696972d2c8d14e1d9c3a296c1d18a529fe33c2c26d8ff0a35b32f426d8d74a3573cec26d9086898f03fc263498f95ce288c03a898e924b27fc1d189f691ff1e348978fb10b75237647f892506d2237229ac167095e14d28d4c3ed0c2616ea8d3ca2f15e201d44cc439b87a20e6a8d2c04500ba02125a5cb4b06d20d4c5534b4b95820d5c5a551a393d227041a889fea197432c2578c26a34303d4264519f9f62465a8cec0430242466e00e8084a333163c294519780ba08c28cac58d0b1e130a7d8c5eb0bce1dea15bc1f9056d38761d683b916ed385e1f780f5098d385638b839a89c3138470b84d31c39138627084d71c293bde7d88ef309aa3bda7d8c4eb09b63ec2897c78d225d464e3c783e8a3230fbc263518f93be0d444fc518d8bba01442fd807b231722343d5c8790f5546260218088a30f0d0c09c8088a30b02dc144439d87a20e728c1c3d10e2e0e728c0c173034d45fe30980a504c545f60fa804f044945ee2e185faa2f3190431e85baa2ef25fc0568a5e9d8b14745e84957935602b44ab44619d8a11842318eda88c3118476251758b860fda762cec908e23b128b9c7690ebe1c0a8b8c03b22df17241fc483d90f220f23dcc8790f7145b61b78690a2d711cc0c69107225645a641f87bb904a1eea8b3c47108e636d28b2c5ab0b5a1c8a872c5ed21c9458e0868194a2c31dbc3b5876904520d140e9829aa2bf1e3c3a4515d8c5a0f3405b8286a2b722f445f889aa2b31e0c1ee514d83f60c4c8a6515788d617241fa5155a2721e2c3bd515387d616442c7841ea2a3053427381148fff22dc3ff514f8c42188c5fb514d808e08528a5c0c701c1452607f84ca864f0f2c1935147806a0fd403b91458f5220da8a1c03507e945061f5806301a2107a89fc17502e2114289ec58f21d600ac0b781da8ff323243fc513b838e075c07047cb917e1f2a89cc7130e2216ea89bc60b0c8908be0fe822ea1cb07f487251358e2a15d43a444978b22034424b51338796086c316828903720ca2898c3d10e3e44be319877aa25b16341e887210ef506ae33385bb0d821aa20d4c1a9038206aa895c2e709de44a60748116a24f0da41ab8b44a24b171410551238bc6015c2035121814216c42d785ab04ca05dc015511f80f244763ee87a991721ea22c0c1830a621c942c047058e2e1dea380c7050ec21c023a1c7150e85218643088c90f79446e2368e9ea2331e6c41a511784de415288ac4ef07ed444e74f906f04f24152888c839112322a4448510f8c8e0aa2886c5a90b460982884cf91221241ba3cfc79f114a1a4a885c6cf027a0d02426c84d116e20d2884c2771d3d441e2e6803f09de0fe2882c4dd01d6045a881c6cf027a1442880c7df0f6f225c3db50ff82621ad4093c15d0dd2048e3e2887b1165023609380150245022e04680110115000e22e8002a1fb0fb487e411f81de047a87ec613014a114a87ccf3b061e3c92077c0f101de076a3f2c5fb0e9b43e43f244978c86125a24dc5910c86126a3a5c74b0ebe1d3287ac0670055437e100830b21bd000e00190f48fd7164424b47a58f4a1faa87dc7e9109321e44244841916e21323cdc79b1081001e00380010bbe088287cc8b7110d210e421884e90bb1e7c42e50f7800222262ee84048f3b1e7444448038f3e200a421c79d108543d6302843c841f07ec186820e8fcf22e43f350f383f6083a878c7850dc9084e0fd8212a1df22dc3f2421783f6085a876c5df0bf51ec644f87b0a1d704dc09d802aa1d304e409a802aa1cf1c540ba854ea1cb01a411841bd837a06d4386838d0e72438e40c88c911750f7e1e383de8d5b02b406d46a78d5a16943534b7387522dca870c4df09aa419286fc0f30cda0b3286ec1c30396069a86dc17102ea115286cc46508ea418a86bc7670eca06740cf81daa1ab07140e681a6a1a713a426a9068a1a3434475a84732125434623a84711d61433e3b3875f02e60e6a866c49d1785432e61785191845432626784df1e8536e68648db9005e00cc7154db9a19236e401c8d9ca19300c401b803d1b3d) (ReplayFast.packedGroup 6 0x431a948c6db0dc241d2947c51d0a3e303a762ca091d8a2f22946d17f03fe154c050817904c616d4015528b8c421cf2944c13d0a29428e230846508ea428a943c0fd01f2076a850d0a108ca3b52942c1a7230205c4131528380860482940c999093e302293fc3d102e6076a93ec1730739491e130863b248d49ee61a89990942302293cc64301a2126293ad275133149de0b98e14a4eb30d42518bf4a4e719b4354516382ce156c8b1481382661af40df8813064d49c60278222a4df1c2c39c526d90361efa932d2650329498e53c856917e9202e40588c4902b04f4289475d864e20543ae41bd84a606f28aec25322ba498c1c6526b82f2076a934c1cd0fd5499e3e98196a4cb1f44410526390361fea901c1650e1a480c0cb52618f821e8a92fc7d30e6d49760e68550a4b71ebc41f52598bf6495e3ce8836a4ab1e345d55253835243540d380e1008602040b7525181de0492927c04321fe00aa926d08f09de3cd2925d0ff010949263e0882b07c1491e30987eaa3e71c548f952459c1a3f9c11b8fa2a487010c09252418b4616cc354523f8ba6084291ed0f30422004c886523b8e26098a91cc409084548de2578532a46b0f7c0cb87d1105d48ce90583f6a42f059490b416f82de05c401552178762485a918c12f02b948be0ba81a6a45b19ac70b522b83b60cdc14d522982e6460a913c7610ed21d22912c6c70ef5488e338877a850f18bc143522183da460290fc5fb243b1e743ee51fb877a47ea90dc25122b948660b292178e1a0e3290ac78324270f7c39c9211914a20a2907c17523e54836105920b8fc620fa904d18502b9481e8748342a40b1c842a952038e721f4e3e988c4a4033a0413b9024a3ff017411751fd826205728fdc78307bd47e62f6841ca3ef0734070453982ce15843858538a3eb209446151f3887e15428f8c443014d47be21f8496836b22643fc8819036a0a1a0dec70d0e7206f445d87f9050d47b62048494a3d704240ca47c78f8e21ca8f4c1e30f120f7a8f3c6390cad47963d9882e84ff0f7c13f87f71059467e0228216914320c445051878f3220d28c2c7c5105d06d60da838ca2e3059c38584af0a6d45ae3178288a2b3217441d51518e1614da897c8a511291f6641e87d8a257120423d843f0af944960988158a1ff016402d81da910b06fc44250cb8c6e1262704c5cd23a5371644b859e975718dc32b4b4b8812144a47fc04521e5237607f8677059d23660fe88fe91af0f4c8c348d193ba432a467c1fd233d233628e90fe8a6b161c29a48cb80624542356c1e10d5923262c68e08918f161c6e248bf87aa2eaa45ec47522e122e601a9174916f1c4c89748af91ae2372454c3cd2309227e46c8b4a90f70f1c8ac4879807e45aa438c1f3224920ce01f912a87c30f1c1f04287879a0a1a194c3cb0651088e0fa8222844307d4110421f83ea087a112c1f504490a261e68288850b0f34142420b83e6082a15cc1f905710ad60fc82b487bb0f1c1ee43db878e0f6a1ecc3c707b114e62c385388a67161c29947d790661f5a418c8331061208e4198822902b20cc40a480b9066202a3f9c8330fe51f1e41987c6837f21ec0df47d190f61f42412c87b10e11ece43d87b28f8b21ec3e2400f904a003a3f1c8250fc51ebe41287ae8f5b20943d64807904a201a3d0c8790f41216643c885890bf21e442f489d913e22723fec89f0ff91fde44f87f68fe3227c3f84809915e2022431c8af10c5229645f88bc90d722fc435481b917e206a3fac8bf0fe9220646488809033232440c480d9192203244bc897114921de44b887690eb22a443a48579152215a318c8b90c6121a645c886890ab22e442a48179172205a43ec8b710f91e6645b879890b722dc42d475d91a21d7244ac8cb0eb92216467875c910723343ae4881918e1d72318c8950c61167e440859e90ff21fc2cf487d90fa167a3edc8850b3d1f66441859e837f1f640df47d78fb606fa3d1c7d7037d003e3d1800e8f431e8400747998f32003a8f1c48108a90e2e1e4838a871b0f241c645378b0e14da27ac58909e913e62c484f889ef162427b44fb8b1213ea244c58b0911432627290c8a39b07fc8e64dc387a2370a8c9c3cf2325465e0fe9196a35307fc8d44e1587a238528d0c3ef234144fe1f6913ea29319dc8a450e78aea439a107c047041d0a6e1ea829a842307ec108425d83fe0972130c1ff04c1097e0ff825e8a9716342a5445787da115a228c3ed08a1113e1f6844e892b164424a44938b22124a24cc59109310cfe1e9833e86870f4c1a1434587a60d12261c3ef09850e7e1e8839e87330f441cc439787a20e5a118c1fd046108b60fe822c846707f4119426383fe098a164c20105910b3610082cc89970fbc26544c587de1312115c1fd045510761f5841c8a2b163c28a45138b1e144a288c58f0a210cf61e9833c86830f4c1a042d184020b42165c20105950b3e10082ce84cb07fc132441f87d6107a20dc3eb0835105e1f5841688330fac20c445387da114a22ac3ed08a913261f784c88a1b163c286450f8b1e143a1f4c3cf07d1154e2c685528a9f16342a7454d8b1a15322a8c58d0aa1436e1f690daa38f0fac8e3519587de46528bfc1ff22fd45362e9914ca207163c881510b87a6442a3e0c8af0f81064e0f080ad0d5a06d40c951e19cc63f7c1388fc6a3bf)) (q (ReplayFast.packedGroup 6 0x21f404784370c02115c6af443587ee20d4029938d1ade1ddc0ec858f0b1a16446bd8c15181e2ffc49d84b309e6354c8e38d850bae21f421a8d5f191a341414d82551615198e32f87b92209014e9ce8052817b163c2c684c5232a00742d6915280a736545098053017a4e8469540bd817a35ec1fcc7650ee60d1c9c840bd80a6010466b803f196e36542e687650ee6145c37d83f11076225c9d08d2b0dbe4ebc3488b3d0cc20c1c68b4053817a163c02986d323324a3c6bd40539b2a014c32f85cd07f220ec44b868b1b221cbc69e4053a74e36542e683f91076225c41a87ff107e02f4620858f0b0a16346b783ef2292345c9cc86610f761734173883301d21a4c34881df02ce198c15c82b70ac214dc1d8812f10da21cc40788230fae4a4c0299218919b0dbc46653bda29a32da9ddc5a304c54ee602f9152942713bc26c8a13196d4ede3cf883aa76b11941fc53af85da34f29d3c58d18294e669c48cb6822b045441f4d858b1e16446bd9343274d32362c68591145702943098456944b19b416748d18e4a15f205ed399017a28946b740bd991a16348ca858f098a4e2465b866b1b2a131c68b82e701c6361405e87250afa060c4688459006e043c3db883b220d28969d784af143d284e9c48d6e817b02f4468cd8527321db43b2858d0af24e745098a11095e35bc8ca866b0e8902f64688cb72736287a05dc0bb017a1e62468d3990b1a4e246b788d1145612bc51248d1a71235bc4688d850aee023434f93b491a3163c2c685291af6234450f53b58eda1d943a25211a4221cd29d9c58f0b1a4e0a9d8c01b08ad4eb60798124a757004c22b47b98f721a4a6c2c76d0eca4eac3a38d85275a4ebe2c68a28a75736142c693ab13b24ea49d789a71452158451853af8b1e1a7c34d91950a5235bc6bd84cd143d4eb65188559143d4eae6c293a905a632340468cb7031a269a9d4c1c903a2069a9d3c4f31aa50a1e05f8286a74b453466b53a388424dfa9d0c041007e335c1078cb6a73f45a4088486990d220da9cecc8d08ea36429cdc4ef09b636549c68d6e87b71e241ed53998b1e289a9cbd2110e6d4e56267938919054e4e28e8b36a713163c2c69388a7231bf48cc538f89de136c64a8c83271b19ac8ca538b834215ea9c4c0f509894e1e2c7936323a54e1637b8528a7070fbc8a453818da6466263fcc7f238e31c29bfc05f08314df6390817f0739484e3c1870b2425198e331870d057147e603491f8a6f71e4438147058f1a1c129bcd2570bf14dde2e193758dc208f42fd5373a50e46428fbc1c123ed4bb69768998a6e30e0c131536f80ae08823aec6b70eb94db61348df4a6d716cc131485f90be20129b4c7910df64d9e3b88656a6cb0be40c59104a6c71b4c294536184c216ac117535f8c2611529aec2751d6d4d6e0098260a6b315e40ba8582a6af15e42c1935582ea154a9a9c52f0d86149a233c0970c0a119a9a8c5dd00a21012974c5dd25d14d3e1958230a69b1c5c3a2534b8bbe49c2233c467087904563dd8114a6931da43b093478d461d129a2c0a3014a0e72944c6cf25114d0e20b841f00be10b2939c30b24e54d0615c8833267f0ec4349523583c648d299ec6e9115a207299dc23922f54ce60a6807aa66f1bdc3535335906222d23edc2b9100e1f6a999c78707c14cc629d845080a707d404c8053001d4cbe07a8120a65b168c2d986a48f4b1e9441f532b914e20f42359106a653052c8d7532787ee456425d53258dba1a423e3c7c702b94c8e26d83f6a6430f541e782aca5d30144974531f8bba19442fc531d80f2462c2fc52e9890a1012421c14f0229000e2428003108643da637cc6f258644ec974531b8bba17e298cc84308794c5e3359190a62b03ac08a520b8416482c1fa5313a28a0fda988c247006a20fc41b87ad0f3a01ec1ad917aa61f174c1898216a61b0044109530b901e1e8a984c12302b14c1e44b8690a60b14ec26151bf89de46fa97fc04125fe082a981c05100f54c06008801d02494bfe3ee879d25ad4bf6919820aa5f701440a5807aa5f30f441ea92f78c260294132521da43a17e297ac60710f94bc69788beea5e7182421e52f197ea147450a52df8b820b9c96f52ef90ba211a90fc5c5243e21c2976c51d13254b7e33092dea5d72f0c24f8980a5d30f541e782a4a5cf017c04452e58da614ba200c5dd08014b8e27e92e180be107296fc6db09ce1a4296ec0ff0cee0b4296dc5d3042533d612f825d19c7168c009821298df31bc671827919e945b68b68114a5b319b416551d9a3b24a82203c5dd00a2101a96bc5dd22f54b5627e8e16a5a7199407684baa5a303d409252cf802a085a966c6610d214b2e549835116414b2633591a0a58f0114962c5d3042d4b0e1e983d525830174115529d8a3a4a7295fc3c90e1a220295ec80d104d4aee5e79223978612844c046758cea488a95cc70d0e714ade0e58552a56b027c23d52b383d6069a958c0330482173c178807b223a082a957c04f006a01ec956d14507e543d60ed928721e94aae0bf87210a9d4aa606080c300554a9e35691e5a3ca0f82952c1650e1a0e2a951c6cd06894a8635e813306514a7e1e2825324314a7609886b509f14a6e2e883f6a4070ec49015299a1d200ac15e8340a52f380c0a68f2aa52b15842ad8c1ea5270d6c09786b706514a4694890730dbe) (q (ReplayFast.packedGroup 6 0x329426885170bba177c3b28773241a348438181530dc2288a906cca50a2e17742ef87650ee648340a6934f19ae1bec36d89c0a69f329490685df0bba0534336934f020607240e88c7f0342062c4ce534f8bbe17740a182d30bae163c2c893bd2653339c19582cd003a4d3a652c1430bba177c9948cd7194a30ac6af82f7278132962ee85df2652335c652814305a6175c17d82e71abe05249c3801121e54e1e8a9934f19cd05262c7859102914ca62ee85df1a2e4e74652c5dd0bbe050c0ea858f0ee616446908ca519ae4ca46158cbb1abe0b5c94a91c70686437c66f53298bba177c690814b0bba177c6528cd7271a166c26d8a1ea52b050c2ee8c2b1abe48ce1748d30994b050c17882f3194948362ee85df165932de11883750a51198e0c787310cc5176e122820a828717742ef8cb70286139e27784db0bb6335a0a1c1430bba177c2738d17241a335c37b91991a2d343e190832b1a1e03a415b520d996e00fc2ee85df09ce345c2c98599270d352601f83f7106a1ffc07482b7252646ba65bc5dd0bbe139c68b81430b2616646158cbb1abe4e249ce80410b36335c26c91d307ee17cc9064ca59856357a273cca50bba177c2738cd70db6145c3b987650df613445114ca58ee6145c3b284e70df613441fe4c9999ce313602e934e89cf17742ef84e70bb74e342cd44e789a217742ef859309ce32dc2ed8b2c987f20e444886268bb7164c2cc80eb007e46bc1fb83fd106a20fc42d87bb097a045c599869f2529139e2c68b2d01d600fc8d783f707fa20fc3dd811703062ccc34f857c89a317742ef84d1187e335a268c5dd0bbe134427385db0b3530fe2ee85df271a166c2698b2c828717742ef8143165b1a2c63f45dba71232ea0a4cd0f238e337a0a1c1430bba177c68b8d21029e1dcc3b287030dc228ba0a1c5df0bba34842c98c4d2766050c62c81490b3603ac26d93288b37163c2c88ceb238e35220a4cca51975050e62693b30bbe177469085930b3234f46a48ca5193200fc26d814319ae1b748e94143989a4ecc2ee8d3d1a92329464c84db007e177c690859324664ecc2ee8d3d1a92136c01f80eb187e145c2ed85930b32166c2c283f7235e20d441f81490286216c3dd84bd0976045c27d816710ce1f5c05d8b2d0612357c121820a965b164459653c78ba60c248cf4c4d8bbe17746908ca51932313467381d50ee60d042eb91970bbe17746908ca5193231640a58247189a1d943b991990dfa26f42ee938d09b63522626c5df0b26175c2c7858d0b22471c8a98d3d19be313400e80e9029646bc26d84c519d531662c7859118b2471c6264ca58bbe177469081031856357c12191990da63294020859304161f743ce86510bfd4f163b2858f0ee64f0e37e8528a78334c49dfc58f0b224ef68e38ce49a43163c2c88d21238e33829d7c39b04c531fe2c7859118fd4e9e18193aca74b43bc3d353a38472091462653a180824bf26afc58f0b22357a9cec6f723314e4e9c982d705d234329c9cd1f05ba342a619c7ad10952cbe0798c7288674e4c4ec44318b1a16442198431165d30ae3458c69041e31dc64880530eca1dcc8a686fd0ca2453464a80530dba1ddc3b286572712320c2c7858d186630ac2578c20a5eb07dc2df92f4a7371cbc69c539181e60c1c16785a5042d341e0ac8d01a30a0f7265dc68b18d1326e0238212924b008c00981208d1732ec3458925191a09c464d468b9976341c492868b1a0135ee2b08c149a0332341388cc08d17014c4928cbb27221a2c9c48c8d273635ec2678d009af732348a68d090b7e00ec02386db1af6474a9cdc27119754e469c48c8d27211a2e9c48c8d0d164e469c882711a014e46646865f229a09c4684468b991a09c468193810b7e1a2c9c85399a4ae45ea345d3891a02136445e883b112e1a2c3978cfca7234534684533fa4ae0fd265dcd0700a632ec66c933f0b824e4299fc03b00a6341c65d933f19b14e468a68d9aa67f4e246b9914d1b36197c26c930f05a60c348e986dd1a594c3e02390f2994b163c2c885df0bba3292683c925191a09dc1348d06a43312141ff4d9587564cfa509ca13106d3646021919b024923460c188d09b0b177c027823f0441329e2e183f4994b355c8e38cf6924b329c9c480530eda1d940e481d10ee632946b98d4504e63364023930f041e366c69686fd07d20bb436e8b3d060e0e6c8cc89251afe13441fe4ca584f232946994d7b85a643ca6b7c47b17e5357e2ef85dd1ab732fc8e38cc8994f32ec6538ca580a611943bb87650cae11ec3288bf29933163c2c885df0bba32648e38ca49ab3356436e86db1a5135666c086e11a5d354e36d91991ab5353e2428bd89a7b163c2c893a29a5701d40594d178b1e164467791c71a95341602e808899af163c2c88cf9238e356265bc58f0b22177c2ee8c6399e2471c6a74c41999e09cc69a4aa38f5e02ca509c79d0bed24ee33680f306160b3a411d0df1a3512d6456888287fb30742c7928e80a734f40298cd704ea3642029c05307fa4e6c9de43fd80a612d41fe803f00824e9465b44b58b92364221bc30f042110d655e835315450ff621a8bc707ee0ff441a43ff80ae178c20243fd80a6163c29486f71a564e346b7858d0b2230546078bff127612d425983fd1aa6471c2108cf318c608ec57243fd8b1a16441ff83fd0f32) (ReplayFast.packedGroup 6 0x198c59685c3086200fc07583f7107e1eec3f1859f198e31b45adc2eb0fbd2cb63458c6d162b31ec13a8c90940b00d40a185c308624c4c97d490781d6199416c91af06ae0ada401d39d0cc6170c63b868b006e10c407583f7107e1eec4018cc50ba6347c0c5811705a60842401c80318ed20162d5825e900709cc68f47df8316045a331d38d1906198c692938d086e3102331c68b006e050c2e1843107ee20fc3f187ad0f761f7c1218247199e198c62d47df806e4bec62d859f199e198e96393c705a634d4688818b2251167e177820a8b37166c66182f51a19166e17182df198d134641b879d263d12ce2cd84d119de10c433185c3100a33e44018659120e46bc16984b30da61aa42e98cbf05de4e7467044b38cc6170c2188143120e46bc401880519f2167c1fb88370f3a1f7c67584d119de163c2c692d7140a304c2598c16940b07543b986f719c20d0c1a589e2920f1f7c67588030cca337c4028cf90862050c2cf85c307ee20dc3ce84d119de07543b98a0523321b4c37b92d719c20d0c1218357197e0c2458a4803900a33e4218859f0b860fdc41f87bb106a216c3ef8ceb0cc6134467781d50eca07243b9858d097a241c08b81831006466467886f70afa33841a1869f07d24b2c58a49078862167c2e183f70cc620fc3dd8a05120e0442502c80519f210c40a1859f0b860fdc41b879d09a233bc8cc86d30dee4b5c1b18ce0920f0efc67248038862200c2af8be4900b10c42cf85c307ee20ec44b87df19d61344677865f19ce0be467248038aaa31c467b847f191a09c466e47df88621344677814303aa163c3b9858d0b220fbc2569149068a4e348ca84c5278a16cc011834708ae33a42428bfd16b61af409991d909f11346268859b8d1631c2268c59f0b8613440a1858f08620fdc41d88970b3633ac2798bc48b37163c2c6859a8cc7163c2c680eb01d233ac9c18cde8b3f00fc0208c2b197d166e1f79149271a337c96f8cf889a3050c28b83fb084510c626884310b360bd49c684db1a69166e218938d09a217140a1858f09ca136c6b3939d1a4a090c9b192fe89cf127456e443189a200f42e2820303e6040c025858f0b1a164427791ad19f20fbc8a484c5232a34740718023003a16b432c85b305c6115c6b28431056e0c841184431900a200c41e859f07ea0c7421844d189a2139c2778cda89cf040c2c7858d09ce13bc27291ad19f236042629195002a00742d685a5196e085a273c4ef09ca4f146c044d189b6050c9c68ccf0b8600fc27285d31ace10dc2f98d2509a2316a21bc5d3086d13468cc824702961b4c8c644298ba617ca1fec03125f50c6e3a2857c8287170c0a1414985f2198a0a1c4d10fbe30ac27383fd09a21f7c615814318b2052468b8429029a28120a4c14318b222e441b879d09a21f7c61580310eca163c3b985290da631fc66b86fd06360b4c18091d30cc2052218dc31b05f24f0218dd1d3120e0c6a1fec4d10fbe30ac2cd8cd707fa050c62c88b9106e1e74596919918ff050c62c804b0da61bdc8bd82471a412cb662c8d17029a10b450243fd817a0ff22cdc0bd0b3613443ef8c2b09ba02f42cd814318b213443ef8c2b006231fc45c883f0f764d949e047df8b1e16446ad44d1965a139c26887de99cf4e0434847df8286316412280330b8a4bf2268c4d11a2e0bec1778cd7273a3482268c14318b2053412289be8287050c698814309a2168463f82730be633221fec4db0b35050e2c78591238e050c3288cf6828716442c791c70fbe32fc69e8d1707fa32ec27285c3007e0fdc41b879d028613442d0804b0bee1b84690830f233d1f7e2c8858f238e31fc1398ce487fb040c596414389a216bc3b2877319ae0c6c0a18d3d1a2e1bec36d84e307fa288a18dc58f0b1a197c330859b229205220a1cb2d19fe332466b85c10eca1dcc081803d05f6050c69086fd0dba090c59e820b06361f7c9d98897194a166a0a1cce700ba335c67f8cc91abe1ffc17d8d0f028608aa6afc5c1106a2cb401e911499ff13442d085f3808a084a268d3b909a205249d985f30b36348467f8cc918564f1c66b82f30dba197c2e1803f09b6474a67fc4d1029217cc69093b924662cb426881490be6348412185c52766166c01e820b0fc220f4991484381d6134c4214ca589ba1a42626c4db276913469dc8ce700ba07543b982b109a20d0411846018ffe07e443e82b90c024dc2268d3b919ce465c8ff8b2d09a2332464c8cd705ce326466b85c11899326618792c6989b339c3308d0f100a20f401f911489a3339c0a1cc7f051609a467f404b8bae177c2ee8143009631649dc84d11856357c6269387029131362eb85df0bba012c62c93b909a217cc94a8d208be74ee464c44d18bbe17740258c5902860b4c2eb8ce709a2357c8cf92c70b4a335c17982e71a424ca40a444d185c60bbc0a48c4d1a41012e0a182d30b26175c0368ca50a2e134490682450be6357c6158031029a0fdc41f87ad0096454c2148a04809730ac01887650ee60044025821700ee174c06a86fb131d48360a182d30bba177c2eb920d02924d3c673915300224ef417382e319ae4b146af53bd8bbe17749a78ce7241a05240a18c2b1abe0b749df534f8bbe17749068149194a050c2c78591238e4d3c6af938785ba34c29a7c5910b1e471c28b806d1856053421489b6a41b)))) (q (q (ReplayFast.packedGroup 6 0x77c52c545597622e7c24e8b96a8a715a42b08bf08b6b17249a745af8b5e16d2119c7790ed61ddc3b18232a8a3182c229544f8022004c069544d8c1a0982a25c0a103b508ce7d88232a893136c45c5447934e04344ec544583960d02013c63304be09840508026a887147c5d050e3a1c64ae2a20c01b083550d628f9434a87f183412f54358212077c3b5876306b650d2a1ec771027a505494483eb22f207f41008344a82b18f4320877107de50548bc81fd068950ee9a18422a8730afc09c54378b5a16cc32253d9820e0ed41eec1df27b20f72a1ad4310cf61d12a19c10903ce0ef42b3887b27b320ac41787c10fa24f62a18c12f0d6e4c22a17c35f167904e61a0833f027208baa16c39924a7494c1cd542b82f60982013c6330ed60e6c1ce82010586098401388f48b6b16d4322542982e60aec1cd542783fa080419f53d9a7b20562a12c76b0ec61d128b8c58922e21c2c435c86b1129454e2b39153076205949324c598c7e3162a11c2c3073550863bf86810dc9507e2678f46a83b1de43bb80ef0241341e1af81e71a0d506e18787449a0f041c1da8d06a8331444286813b0835505e1f783eb0a19505610083ef0cee16ea3a8c2bf068105b6387816d0a6d1bae87585128dcf1bac3a886e6a8270e9c38686810e6d2ba6342868315d1500e28994030a19504604e8260a81f2fec3428b2a8fa7154c0e58514832b1f4c0ca540d8d122cf2a05c6830d022a4a897d12f24dd4fbe05893eea6134c243724b099606127c584475d825e1d7259ac2bb221529b609e8344826704cc27c4a4b966a29b45254b35820e042459a4a6d821629b2a04c7630ee20de437e540786ee1bf2619c051080e30cc03c484990924d1aa02c4af09f12186430815c824704bc1ad812326c9500e09b84c8a8030aec70a53ff857638549fec1cb06894fee0978326a7f31ad427d53f7825e05626e2cdc50d254fd68e38426a7e7203c19453f1884e148c8e353ef820e06629b9c05126e64c6a9f6c0ef027d4fae1c781daa7d31adc1ad86e8a7cf10243225261a4c20562680c1e7020e0ed4680815aa7cb03ec0ed41238246057286cd0d91d4a4f8e2318e9ca7c305fc0bb84c8a7bf057409186e4a7bb04f41a153db8082082a9b7c8ad0dc500e601980391b694d1e2f1936ea4cf21ac41441afa50e13220d6c16724ce49ba0cdc10702a906660cc81ad0335057e3b58763268d056e0af81af02b54f660d9819482c7058c3d053d7a2f6495c1f853d58aaa12029e9c0650461237646e8344a7a3016c28a53cf88d611b472d4bc18c42188c5e053bda77a30d29e6c17f073d4f2e034822ea7931bdc1c053c78c42188c56c53c1809e4d3a9dfc5df1b0a1d342fc52bd8f0e079c95e53bd945a147c60d53b584c24e96009801b0111221635b812f11094e5637b85d4a70f017402d8344a6ef20ac40482fe90931fa44249122a57b4a4c95e83dca6e7462c03c53718dba43029b2c6b70dd14d3e01a934ea6c71f64883534f80f245168a29142a69705cc1cd5329907a343a993d0a708ca3b8a992c0f705994c8e01a804f1b0a4c7e9d28078a62707ac0d04af795aa189457b52ff807e13bc3308e08a5fb0a046c252fb80be106a003c5df0bf2221c44690ef107a001c1fa52d78cc203a415c52cba6f20fd2953cd0f0f4a3612952cac3078a28e294ac30107354a2e0748802a4d7006c130525381420982919c1c10735483e9c69372a41b07a495348138b12204a26bc5c12649052626b8148989b00fc62651fb8f024a2a467d2c3119d31c64ee8c708bb717142ed459f807a167a8f9c5c323b91c161e88704a3b3177c9bb51d38b7e4c7a8b8c55b22e108560fd82148a6b156c29a4d5f8ba2357a8cac3b923d1462611f934aa2a70ec4952514983c647ea894c57123e522fe2b9920e8e3f1c7c45f50e7820630aa7c1c0c7219533ce2c690e6896712cc6794d5f80820fd26adc173073d34c600b801911e9343e2e1914299ff14ec22a4cf983d6494a67bc44301961252677c05f0842462240ac6cf102933ae33683050d510c9e35b832699d31dc43b5867911e9339e033841899cb182c22b4ce18ae6132266fc5e5083518be03181da891302fc317848899bb337478e82dd1de9337617a82df1f05335e0f580c303b508862ef8220997f19d41674cb78b22031c0ed4c8383ce056263fc1fd07d617b489c4c7383c607a40f3894e984f162461343a187420e945244c71945e146c61342fd85660bf262cc63b0b75310633686a4982f028c2a0845498271e2c37d4bcb8b1a49aa5e2c1eb22952d6e0f683e8965b11742428bda940b35946468d089007198415b466385f60b9c66144d18cc6200c3458c8709a2200c65d938918561a2c2e1814318e6320c63693950cca03b42798041264d13460a183fb0cc6200c6158cbb0966437c195938908461dcc3b287030b8628146688d7f1a52010412184d122ad281650286e117a128163bb87650cae163c6928d2d09e619445e548038862198c0a183fb08462f1a3efc68b1891198e2e186631006281412187df198e31b43458037031610c407582eb23b5241e8b481168fbf091c2e18c2b086200fc07583f7106a20fc3ff87bb120e2d6c96393c705a634343ef8c72940b200c33185c3165a30ac2e98431007e03ac50283f7107e1eec2f98b5b98ae2d6c6244b2d9006) (ReplayFast.packedGroup 6 0x37a2a8cc24704763feaa87d50f2a2f07ec2d38fcd2a024f9aa8ac76b0ec60c243a2550f9f9a5404a879513851e0a9aa88d5131f2a54446ed5513aa26544411a8de8aa27380c11b8fdeaa1f3f34a4d950f29f95446120823b1edd53f6a7e8f94aa1f1dc4a809503a91e37caa7ecea504d24032900c2772401535e70f8de304723752a65c2772995534672d826d1ef9506e3b58763283552d63b587632969533e13882791ee5531e1388fbea96b1834a1f94b52855530ea4d8fdc9f9b1dc4a6b94d91f9937366e694d0a40308dca634f77a4023dda6e6c27104ee3732a42d0251daa09a47de4fcda9ae52143b1949b23ee0b4c06a876b02be1d1434d8305061e540c70a829d287e3f34a7e94ea9f9b057c3b587630e8a0c3c16994c31f9a533c9de550d88de117476154d78ed61d8ca6b950b8d3e1d1227bc13109ed535e3b5876329ae057c3a2869b060a0c441879503053a07bc070914b0a5216c4a8554fda9fa37727eecfdd1ff63f0411b8e269fbb3f746ed82391bd13f761228fdcaa1747dca448049084e4aa427e8100a96737f47ec823f20ad524ea4994b2aa132afc1dc8a3e9be752246f952f3a91e14ba711c09b25e5379613982671cbd375e6f28dd70472388aa83c13d0a51541672c82371cdd540ea4d94890ee20a9c8bc81fb040223e41a2837f1b9554060f79192a63f013c98f4ddd9bba367c1368dcca9fb5354a7e826d1f7d3776a7f82691bb953fe6d082391b653efe72c823f1c893dae7df823f1ed553f6a6a8209298209141348e6ea9af0fac213549b8bce535c14981ef054d37666ec837e9f8717347e151af93722b5c1b68aba9ecf3eac11f8f669fbb3dbc11f8fc09f273cb426c8f269edb03ac26d91ae9bcf0c7ca4d83169bbf0c7c6ecc32b0639372e7b68ddf1bb2372c11e8dce9bbf377c12182351bcd377e6ef8e009edb3e4c123823b04823db27c9cfdd1ec208fc7c94fdd848a08dc7ee54fb88b611ac70954f98b92170c7e04fb389b63ecaa7bc5e7045d53d6020921ea9e7179c149822e9bbf08e46ef54f1806a3822991c23f2645477e27784db20d1386e3bc8777250e13248ef91909b83386c6e084d91b91386e27784db1c353ede26d8fb6a98308dca6054ef88d616d26f9c343113d37766f982391bb953b632f8692a9d753ac7058dd104723782a75d4eb1f4208fc7b154eb846e09147f254e9909a10f22e5c2370b954cd62fa9334a9cf048418e54e5a8ea444aa71cbc90a362822a70c69f0a5d4f9e9f382a691b31de43b587770ee2008446c54df8ed61d8c3a294dd82be1a6c47a4b8f971e0da450154db9fb641b411f8dfea19b43345dd54d98d3e304aa6bc293054e08b41b99192a9ab535411f82451ebd53567bd82371f9d534e638893ca9a3368c1358d9ea99f533c13b82710ca23deaa67d4cd04d6532c6d154cd8ca23962a65c5cb298f09ac72f54c3a6da530ca6394cb298b53147be54cb8b8a53261349026a98f396c2e28edea6db36d49b68ddaa9870b4ca6194c71efa53047e854c784d253161368fa2a987396c73894c1809e447a7e6d48505a610aca6085e51f9a07fc161c60d04be0b0c2dd520184d648027e6cdf11f9a3dde72a82711eed3f362e58fcc9be336bc1388df08b97013c2e54fcd9f9a09a473654c1a17a3fd47de8e21009e171488f528fa51e3072a45c7630ee2522a2e5c5cb223f00cc88f820aa97f122c89b5479840251e2a0cccdf2832007426454bd8cbe52ee01f84ef1c1152d61828744a8ef19dca3b54b3a96a29629f3c76b0ec61d140af93e6a9071a8c2ea4a55a96629541d68b6ea8af520ca2b54b78ed61d8c3a2815f296d52e63b587630e9152de34d8c58a96b0eb45ba54b387720e8c52754b1a0e652be13b8f92a8630d6ca1854aba9562fd2a56c81f0ffa0a1aa21cbb3288627f2a55ca152953147c5f254a79d6609dc7d054a59d6a40641348fa2a3bf1de43bb9103027a477a99ac787266a0f82a51d287098950663b885e528325162866d0cd179d52860f388da835f1de43bb81ae9e8713647a15475a8ea2822a4fc78907c14a3e9478a1ea93b079c0ab549b81e60482142c25305095266a1582c304023162161c2c32855204619488110509525e2bb91f72565525618881a8a9270ee41d18a50a9231e2432a548f8ec61dc4a46c69f0df9522e34f86fe93bb4a3c4ee8a1ea857370ca158e14a913070c0e980e0a90f109ca34842c89eb1ad427a548587d61092a41c1e703c6269a5c5cb8b074e0ef45284b8b97160e9453d4195832a1ce22dbc5b705a14f9e34d9178a14717949f3446188c211cc8515335a66a1b9aa40c057044547ae2b391eaa1c7438c90b547f8d360c7260cc7bb111d19163c3864490231ff4408455f8abe159460c547d895e3d02a3dc49f180d058e0b187e8a8f316dc015547781fe1322a22c2bb288a0e6a035c41500d551d65e8851f178d1f4e3b587710fa519163bf8bb48b6f1de43bb80f727c916c62d885b70c8916be1f585aea8e72964a38cb7507622ed2931d263187141f6757846520f951be28e8c24a8db13f4213546b8bca107aa34c4090a51519e33682cc8b5f0fb42d79465818e1252596d053165a4142a31c7871761518624e8a68a8bf0194119545d902a3b12a2dc023059d51662f28416a05f0b7c817502ba0b63c94173902a8dd7505c375545793fa)) (q (ReplayFast.packedGroup 6 0xe9c51b522ba6b24c4c2c14aab94722b0c1d88aaa97172e2ca39513d97a62e441de8a60a1eb1744a7c4fcd8f0a518a3a8c6c90ea13dc61ad93fa8bb700cc2ed4b9b8d9e4f725a2c5ed279522be1f590f48fb707e43ed402787aa48aa010c05f27a1006601080270032540445793a5090211ec2b88b4319c922be0108027274a0064457948b2a022d0ca2888cf0b5e53925a1c6430c6e0a9a499cfcd168624cc5cd4b4386a20dac5ac493386b22d121aac35512660d641b58b4292672d4c1a88b92926317d45e748af804e006497948939126090c11e8f6891273eec11a8ff28b970da41b58a22858711bc9f1402780420064a4795010586227c0408771004e5454a79833e804f0064010948f2a020b0c44f88af004e02043b894830b964f748859103027a53dc15f94148b971dc4a138423290617949a1864328723162161c02101064acc00c85b70042009c040872505a653cc2e5842329060fac2f2889303fe0a3c1614893926216fc32888930c4e181c7b8913d1f8d224e449883d1265172e7ca8fdf241608e4839402780420064a4780812a021dc4a798027113e22bca13833f057e5454a4185cb11ea0a9a8d7c5af119f11ac46745afa35e4f9c2d78b9aa7cf0dac1b789fa804f008404180272567057c10949319d4609c480545b788d611b475240278042020406f94f301ba0064a4780830ee2509434d8027090211ec2bb8529283a0fb49ee85b70629009ea12869b29060064a8089310c72009c947d4cf29f924ce1fa8d5f0076392a498c2a72a264a3c86c893312614a3e32183ed251e5142499d4fd0ca224ca7b5c1752565172e3b8889f115e509c19f82bf22f116c611c88488b5f0da450c45a7802a007404440198042006431c95310546506ca5a85af284a1a7c2d394cf28c206ba2d7c0190c720084a9882a30ee2509434f85ca835f533ca524019a84a06bc010869f283616bc00c829d296a51d446c40198d3e0c143b8837f270e022400b801927cd16bea1281af29c1169e34f869b0d460dfc09e943d2a623daa0d7c5b10c8652d42d7863f0c76506ca4194250d361a7c2dd81af08461024a6988d8835f16c431f86430b5e18ec34d85bb0d3e5264a5a80212a62031c2d3941b0842519415381ef0ee214a40d7851503964c4ca6794a529a223841d688f0a93742f47de82391fe95186a688df311b1386e24e89348b631d8c2d88021283652e43b5877129b21d1434d946101ba037c21185e52686386c1bf829d296a533a70dce1b22055186a0d87710b625364a4d82d329920dfc14e94b50846179489b847b119e34c4a689460a993008404083731ed604f4a9c513d8472482a499c93304e209dc7bd4933a99a09ac7424931926624c48bc48fb9f82532476f48cf88da116c76445b18042020c04085a70ef21dc447d81eb284a1a7c29488cf0b960a742d785b101ba4c4c0b8913c919f1a7c3b587770ec654a446748fb8ed61d8ca8588faa51f00948bc48fb8042506c169876b0ec623eca9894b5054e0dcc3a28305251e1164a9694cfa99e09e413782751c8d533ea678e4d04d639e2a67c277299d54b6a30954329a354b4a685543a4165342a30cfa32a9a482a947cdc31a624a3c235954f17e650d632894a6a51f5534947954f2a86518424e878514362ffca1a8b5caa9f2df41d68a66aa9b3f9c7d18239212d23ee3b58763053a0dfc47d8744aa97005c00f8088aa9308e485a5547aa76482c7ce554580be337a947cb89075a29e2638cc71251d550e53b83ad170d55063f887c2aa7f102440a553da38213942678f48aa77422c7f182391f3954e6a358422aa6f0574a9ad18507b154ce2f2848b25f554c602e94f690eb21d441c5521814615140c041af8ef21ddc28081af0a8a076aa3ccead09b23ada2dbc76b28f24d142db520b8ba2010490551abaa4246aaa97ce4504da3d7aa96c27304ce379411c8e84a16b42d426d8f5aaa5728ec1d68aacaa5323eca7b552589b213bca92952784723d127dbd5251f6e3bf2a92c4d909de3bcaa90c4d909de3ccaa8fce731cba08e4770548580ae08927bbc5cd007e13bc8e886949a632bbc273c4e715a523ee351869b287a14a246ccf772909169e3b5876306221d12010c5a7004252243b586390ec623642f3815f0e8a1a6c69888fb0426372a46cc7710c721d441a1815f11b148061b58a2e8043169c151876b0ec60084a85837e9ff348047ee40218b4e18e415194891ed607f401094de9ed70dd4a8f48fb91f623e4a6f4dd79bae3dac12282371ff1179e2f3822ca9ab2d241ab89fc8b970c142e5435595722b341aa8a9ca9972ae4566836d136d531e15d8dc2a987146c5754df398e22b922e5c37f14da14a22d3c5cb2836169a2e5cdf30b96526c6e54df38ed61d8ca8585cb2a02544ca4d82d30ee2530c6e680d51be6532a2e5c5cb0d3e50922e5c5cb2a42530c14e94b52a4948066e69201298e5352a92c52f28ea3ddaa61d4c30b962b22a91c2731d0d5486a4d94892a3f1dac3b1877106fe1d141828344aa3b36cc11e8da0aa2f0da41a889e4aa1f26e455d8353153d172ea8b85ca8b4f54042d3550382120f722d3c5a703f64f9a7e6cad715760d5454f45cbaa1e3f34a8080d50ee2526ca89950305a6172c6e782771b4d172ea8e85cb1f8e09c473154cba99654767b882711c95546ea8c8e27047a) (q (ReplayFast.packedGroup 6 0x132427781570f8a22cc5d68523185e1a1409393e916720d1c3a88b64975b161c5e641c799020fb42908c930b16161c2c281c3038a071c4a28c05175a33fc24c85032ace104c60a84ef09b232a40cf8d8e824f1d6c0d881bb0ea6049a6c7c57d22aa14ba67fc771091614525d6cc810b16161c60281c509fa12646498bad0a462f325d6c76b0ec6161c60a8c2f0d022e163a28c3082b332042c58587180a321427e815903ae1de424c415999023214a3b850117c6155428b84011926161c2c281b10376076c04f8cff182a13bc5e68523145230bc3408c310aee385453a8b85175a05646aac34706b6442c5b24bad8eb6161c3a987bf0f8a1f2c45991bb0dd22eb41a39192990b32042008c9318fa555a640cc93080214ec63e8c9308023204aa88be4990314ec2c5843f18fa2ffa014c01700520482623d2ef22452f8e5f184450892311c235858b17b12f8e5f18c478802363a5f1cc81188e2f8a640c58b0b0e11046024c7d89b235b2623c5870c462fc25f1c60b0b16161c6168c050cae1e3422085788803324c2008be297fb161c2c48c2290d313f429d8cff0b66130a429c28b168910062e0846b094a21a442988550f3620dc200910707e2455c8a18c4697c7324c2e08be308b221a46be8bfd09d213bc26c8d87197235c463e84fd1aaa10043cd883507ea00ec6474c7d81ea131429d847a97fb170422c88691afa16241f888350f36216c20084b71aaa55546b84bed8812303a42bc1090329129e253884590ae21125f1cc930b82161c2c48c8f08da00ec4348c4322b20fd46be8d611ae220d45f1879b1b0e100429d8d5509fa2fb25f1c5c110d2161c2aa84e907e2556c5fe84bf17c5310e01d8c43109a0fd2623c03b09b232046c98c7d188e16b4642842125c54eb618393acaacf162c2c3858918461024602556589fa149aab1c04525cd135e17984d6aac32154427555f8b1616246018c272a9b18dc9e8c7910cad4b563c886c30df535de00e81209ad3161c2b98bcc9a9b011402f8421011132c621093d08ad7004c0424521992616942de856b2a9a148401f8cb108d213a443483f1106a2ff442d84b6996316942de8d87196211ac252886910a621546bb879b106e10041f88d4d09b24b546b445218b4a16f48ac852117fa0fd48ab955d88d2361a5fec835106e1e6c42a8401094a361c6b88d5508d213a46be84fd0986162c2c4955b08ee10fc5fe44a58b1611ac32884a48a43162427186db0a420fdaaadc58917c155362b58c930b4a16f42c5954d08da00ec434915907ea20d441b879b108221542008c43094a19446b88d551ac235f429d84fd098555362b5954d1925555627e8c0e90d3162427186db07e214864348520aa9b16942de858b191e11ac32884a510a621543cd88370802441c1f884e309b2364a621c58b0b0e55322b5cc930ad6310a6c9cc8118ce31f496a8c84988716f46308c431b0611a4274955501b2322a621c5bd006a45646b685a50876468465a84ef2aad10ee2c585870a76357422d9143106a210421d8097191515ae64985a50b7a16146c98d8f18861754022856b09d213bc26c8d83196a35b48d0932f0a7a067c925456b88d60fc441a883b1082216c43b8439096e15ac6ae8d6d1b0614ecaab555980be108aaabc587182915ae2c3856aaaa7100c6a8515989b245626c9c0d50b7a162caa995511b260fd28acc3f722b212de2c385890cbe12daaaac58b094e53641f855538076322aaa8c46d1915553e2d381208ad71cb42b544398b16161c30284388803162c2c484008b3f090c2cf554d812e10ea25cc03f09b60fcc8ac84b89b33011404444b98b0e162407584b89b2753642534a038b16280a649cc93007611b42c58d9922ae20dc42a84a50ca2364a332c665056d550e0178078a623177c0278835262243bc9385539a33e16848ff552d89422cc2975d2eb17754bdea1f92f70fd51fce3f988b4aa531a5c34e8c58aa2b0f4c362877a919b079403a88cca6bf02949af550b80d2542aa89c6c30df9542e2f6841aa9fb1b2c28954f98cea0b2a932c16524ca485aa06c681281919be339866f0ef52fae5f58b270d062fa2501cd5f29b212924bfca0312fe01d456254e18956536642b88388ccf19a4333877aa9a7174c355485f8cc203b4401885f0975534638585590e6553360f494c987760f7a8b5c11b023a0332694c39b02021c8438d84c2817f02fc8b54d279a52349c0ed54b5843622a2a4cc6c10d7e16eaa47c79306f22d6a838d06509b241c2a45c6c328e710245a581d30931518e09886b50f0e0f8441587c110c622b4641929d09ba1b929fcc1310a3a4fe28c2d185293d518638a87110ed2148c609869d2806103c89c543d881249e2a1cc1eb01c121d634b8c128adb1e3432b407f8a16019c20e407d80fe000403e44ed89da441c43a856c8f73173441986610f7134061af8d00a83b17a43bd4ae995d22cf4573868915f1506e0fe829aa82b45fc14d53fb80c610629f3c1e907bd47d68fa88c6a72f4e5c1ef5101807a082c880810e96e719ac2614b1996e60ecc1d18b1896e72dcc5904087810e016402f8498a7c73f049eecf7b04de3e829e8c05f010d4cd61b59334835b07841e280ad03594f2e307844ea6871dac3af865691bb04f440a9103168a2372979c6d306f904662688052822704640028112a567) (ReplayFast.packedGroup 6 0x6c40dd87530cae109c93a806d0e3a22ac2518b55109e2852455c979109e255238ecb67109e28b22a5c6570a132eec4c084a3179d123e3b485090465075e0eb81d30b0a1dec247848d081210545dd448f8a2a150c2494439887e11ea1f7c1c703a60734000867b0eae06dc0d887530ee21dac31f863b0922123c289851507de19ac21c8523082a2eec4948a09117e44a42dd8a6117a61a8436383c3164910e60e3848f08f61dc40e381d30922144c24780c70a2e18dc000875b036206ec3a99275082a0fae5dd867b0a9628520e3c0010cf61d6c0d881bb0ea6071c28b84390e3a0fac2918409092a10fc50a8bf50a97109c03693df06de2b4a1f5c71d08720fac45587ea87d7071c29784390ed6071c38e893f09fa122c2a5935507d6000423d892d2a52160a49fc495115710fc5dd45b9838606822d4c5a90b721a9242ec96909462bba260c44b07da43ac01584c119fd213e1ad93de8fa7161423487d30ef614fc2358d868e3b11ac38e47d388d6311238ec46d191d1b1e2b3925f23d51a1e328846b140510e60e38517000219ec3ad8587036206ec3a98bad0a46102421c8c2f145251dc213806d1aaa4f7a30ac63f08261262290c19d024110e628b8523081228a4617927921964a245878c2d16ca0d6c37288ab0ff220348998aec838f00042c381c70d8e10e433586870d0910e63b894172806122c000861518b2174c20a84390a411b1e0e3858709321a1e2048bcc8c2b161c4a245219afa13942678cb9234235c20e3c1c70fd6126421f8409097f10042358bba880335f426784df1ae214ec6c341c78802071c252843f0a76122c2118bbb096f11acaae41c7800210043358771282e18ec31f81c70b75129600085d3082a12dc21cc4a5087235746658651140512964208835109e21542528d5f19a912de20a85bd1ac2310c647441588d6116c6b044018ee212dc34241c7a47224a2093c7630ec251ca000c0010802324c20a8615038e16245f681270c2a00042c486c6824f185409380010a4216241f784bf0c2a071c2c48bec897f303c25f893d0d0d1b1e3428c0e82f305e4015461599261004000858b17fe10562718d78838f162c5e181270002148464985850ea610541f781c7097e24a45e38c590d0e142420987190b76112424b87eb160207340eb80c70aa21dec4c086c7179e128c5dd8d6922522f4c3408bd10f262e4489e93e7104e18543fc921a8d8f161445b879117a61a045e8468798b2124c24c844903a653f42dd44158b1210542008c9318fa303a20ac12700021a1420a8771096f1dac24592b70a211056093868703a61fac225813700021a1420a83eb0802324c6b68c7d096e217441d8c93125217341fb802d00551a1e000868508260fac09385210a221da436382330fd6112449485ba846707342468552824f00042c585870b12049c6118c0504661a16287850d03a61dc424c4233aace2f32093c587179a161c60a85870b163014ab39279161e00042c48c23102a2d942908c93024e2fc41198c2d0946265406384990ee2144ca2f8aed0436138c6764233aace162c2c38c050b12308c31b90cb0926522c0e9809f08aa30bc5a5860f0d021d845c241278b0e162c602956724f22c3c2c48c23102a2d944a283ef19ee049c0e990eb02761264119842500862bb410d8f04824f53f45a587710d8e124c22085ba8003162c2c385890002049c6118c05092e1a1427e849328ca18dc15446858fa6100463e8c928877074c28a412780021004649893f0e3a049c3428493092a1dac0e68552824f24fc000843b0926000449f843b1b1e51941f785210c6e049c2b88687097e31644a388d5094624b2343c5890d0e309221dc71d0fa61004649842118c21734274843b1b051a1e2c494651b1e264c2b884a317dd049e38e893f0fa600042008521192616244a48c290d021a243438c27166e2de4654812696f318dc24b946528120ab24a4c3ef097e148c62c89490d02252a38ec93f00021c745bc83ef0a42071c494915896f3162424984fd17911c7649f80010e3a152c2008bd30ae235445dd471d8a4e00048dd8521127e1c741f58b79125232125bcc001127e46ec38e850307d632043e9852103621dac9aa892914c22de462c867914120ac40849152a3771484000893f07de149c27e84bf092624a462c4d8f892612543b5925c8a97152c2a6876b24d124fe2c585891806324c3e9893f18161a046048523178532060bf9204927f162c6498401190215c46c78bd88fa714840008d93178e162c2c38bff127a305449f8409190a1f4c8acc4bf18b1364e2c48c0e9b1f00042008d519916117c6ae4ca98802324c210868508763182642c4930fd613f420981cd0e32154a38ec7d309251c6638c871d0b75056631b87ea8003056400084011926360c23484e917c905660ac843f000210046498c819b06162c2748bfe97c70dbc56e4403818e12620acc0010802324c2c38c15024f13a46c140018802324c09381590a761a142c585891aa235b42e684d922b212dc00092ef08051a162108c611ada00d42e69158824f049c0e3c589179105665fe812799022f8c0e381590146115422c8c930b9a10042c585870b1228a4093806d228647dc5e68835132a559c3cd806f2aa5049e2c38c811452071c0ac81cb0a2e100464981b103761d4c64280fd182a))))) (q (q (q (ReplayFast.packedGroup 6 0x42aa0ebc4e5283d071e0f381e912a906ee2ef8323047a17ec44390ef0ffe088c00582b68347075c66980531856068c62f804511fe0b4c6c482130b7e174c25b803f194e08cc6c6883b038e225c9cd86928347322406c81c900da076407081d103ae334c87381a3185600c420a81bb00a6163c2c884b70b86343c9a78835047e33c48e3842711a625740558798896f11b464444a583ee02543cc423383ae334c1198d8d06264e3465984db1ad510ee00d856a846713bc26c8233196510562c78591009e0144631440188b653a46af43eb848a014a119d3891ad5075e69c8273191106ee07580e90375071e330865f0377344c9d98d6a836f03ac26e81b18cbe12f20cac1951e46136478d419589de136c822417d8d861432000c2330b12162c0e38c0302fa148c36183eb14d2000433d8757036e06c43a98bff032a21d434c8c0b16621c7450d41958b16071c5ff82330b12300c0be85230d8610ec20783eb14d2065449b8935000219ec3ab8585036e06c43a985bb143604240dd8c3d196a075c60588b7180e194465c41bb94362ffc534867b011a1a7c1888c0b0e061b1c3c983bd173d05f62c581c704660fac53481950002105450d858b17fe30242c48c030cf61d6c0d881bb0ea60424252851f068e10046568b5d24e6442a0bcc17d02f110ee0e3858b08762f0a252c1090a3e4c2220ac5890b16300c33d875b036206ec3a984148877071c2c583eb14d2162460180010cf61d6c0d881bb0ea6108c20ac5170a462ffc6048a1b02122f8c984440186ae2b721f5c5890b16071c6018bc307d6103c25243eb887610542c581c70b0e30141f5857317b22ffc0ca8937126a000438c85bb0cd64d5423584008877071c2c58415178610ec21644a58b16071c20a8423178510ee036858b038e00042c38c0507d615d40ca85b30d4a1aaca478b9f0ae62f646058bff0aaa19ec3ab81b103761d4c235873311821f0450d8add06d205742728154882b162c0e38bc30a2e162c0e38587180a0fac2b98bd90aea302c2aa81950b12300c000867b0eb61d5c3a985231812310450d846b0e66230445686e5068e0d6c8858b5c87d7071c2c583ea87df0c241cd41958b16071c0ca83eb896e12045ec41958002174c0e3858b0b0e301433d875703621d4c2aa83eb08da2f642b9857114d206546058b9f077a4e5a0cac0010ba6071c1f5858b0b0e30140ca8c0b0ae211b45ec4195838e162c00085d3094a0fac53483ef180e161c602853b0aaa1d5c0db81b10ea60f1431080b1032a12e46b843ef854602b44c543eb991e322c3438c6a8467071c2c58bc2838f08cc0e383eb024e0fbc20a843f177611ac2008bc6882b08cc0e383eb024e105423d8bba87d716240e3800107de08cc21c8bef096e1d046148415181e1894200423387de071c3b1875f00021bcc1f5843f092608cc27e852887d7071c2c4873717de10ec27e80010de62fd428b875b036206ec3a983ea887700040e387610ec61bcc21d47378002071c37983ef0ec61d8425b84150a7610ee2978529081210ea342d10b28ee440a1f7c68500021d6c2c381b103761d4c2c48c23179a10241f74685838e2ff43b180010b0e30bc379948b179908ce24982330fd510ee21d84988983041c59941c7838e24f439b86851756306c3e9843f17ca128c4c68bc7018e102421384990102020c26047d3882a11ec5f24737838e555a342c1c71b25187e1bb8b5a88fb102434241c7838e162439b8c290b0e308c23e86d31756309421c8bef0c3e1052247c17f1902131c247461f8c3e14a420047378b0e16240e38c230e6e15c45f788cf0b12071c2c38c2300021cdc2b88bef0aea29cc3e985d329062cdc086808d11551f4e2c38589038e308c000847d0da61cdc2a0857117de15d45398715109e22ac939839b17061f4c59b83ab08d6350a3e9c5870b12308c22489411286000434d94b70fa616ea427c5870b12071c61187370aea213c53947d38b0e162461187d30bd2195c24c8c25018e128c4c948ab997211bc63347378b0e162439b8c22909f042451347378e2a1d222a5c17f091f1c841cd447d838e162451381c7184e161c2c48c230002123c539847d166e042c39b8c2919e648b461e854a8e6f16240e38001184e11f459b83c1038e1624aaf8c250c42350a23ec589091e29cc2c38c230cf61d5c0d887530d3e523c6148ba9109e11f4462883110f60da4575447d8e6e15542b18bef087e11f2427c589077630a2247c5890cf61d5c0db81b10ea6123c59b869f03ae30a2247c589091e2ea41e78109030619ec3ab81b703621d4c169808d0a9630a438ec3c30d8d152e2c489411286161c61185850e2a54a4a8a877b16c61bbc1a68c9e891f04240c185891282250c2c38c230eae16140db81b10ea6123c61487152a521a7c59b808d06be30f464f86ef0ef5123e33d81d7878a1b1a0e3c1c703a6075c2478587185e2f3425fc6c30a462d2a247c1d70b0e123c28f8a28891f161c0e381d7179a10240638995000219ec3ad8587036206ec3a98a29097e2d941ad848e897f19ec944947722160d1c247d3df00ea2bb21f7c67b0846109c28b806d14524f7c1b78aec83af10e40e383ef03ae123c249854b09fe12fc0e383ef0872075c2a584ff091e108a2a5c3ef038e10e40eb848f0d861b3c06386850a2e152c000867b0eb6) (ReplayFast.packedGroup 6 0xa7445088e50ae63daa49ecfdf20e6248e11c8f94914307ec0ff94a487b7524445083da9237240c14e892312060314343876b053a4f6c48d8d5b27aa24f26adc20103fe356a49ec90327b60a7448d893d128a24743878c851296528490a493d92064e7c1d1891c9237240c4728923123623a44a381e31206031434391e9105e1f444a292131296006448591631279246e4a2891b11d14f6e0fd81ff299d246e2ad893c91cb4e7c47288e7075a246a472c3a3077223929e5c1e9293d4e8649383af12354e7e10081ff072e0e640e6876b0d0d005e00f801701094e6e5e194ff1b3d4e6606886430d0d4e5e0fe93711cca4dd611c8eb2a6e307f40ff82691f924d8e11c9016a6ab041c0adc07502b5468619f833d0ec2497a1cfc781234105fe0bf839e8e9f07ec0ff81ae8e7b18f414d473b8e7a1d3c39d533b86e62d6a0dac2530c5a06d432a515b8ed21d848ad839a948f04240858a46a64f190ca28530b89fa47e27b4c23f048a3da28e1c3ed0f22470a984c28b054d4bde37686f30ef5165e2cb8c3ea23344641fa4a9b95362b92977c4eb09b6419a971c5df26754ade3b887630df51b0636085eea38300fc075939f07ed3d468e08c271ea130c611f8ff08aa7156c2b38c30873f08040ff8721073d15362a9854d0e2a160a093c12717554a4e2978814a4d70a8c1bf4c7398e60f628c2d1f70341320e0f39185190524be2e683f682671af409943ed87da233c23d892ea4d31e2ca46525f83860fa26e6cdcd26d9205e40b87dca4bb07ac8c051518d8a0d0a8a2c035228906ce25784f90366454233fc67f0cfa4d8a85dd0bb1ca146d68da932690d71ad443588c6a4b7079ca4f524d8f0e0db4a814de59bca54ba099c4af02651f662e191f30bba1f6291cc3bf27dd48c61b1836f167948b63ca8b5aa0d3138c2679068a44b07443bd521b84ee3e72902c311024920062e893da8ccb1b1419f43238646199440087e7237521362428ced109a119a8f5c173072d2f3615d833f067a1da45e651df9cda09e47f151d1a2320fda8a2d14500f546ee2f194809ea33d4426d90aca3471da43a24c278a2e54f20dec3af0379308e6138c229f7f0ccc1184bc397863efa8d0c6212571456e0e083e8a2b308147d15153901e4a4a899c1ed232523363c285f5119942ee13a8eaaa15f42bc26d8f52a15342a426c90ba8937034424d5129857612f2339c673098542ae29192d4a143159c53349ad94fe0dbc4d64b3586ea2cd27c3c71509913ba677482f718453ba67c38efd05c23ba27c3c2df05f23e1a2a1c77b0a863102832c3b121c54116a6c84a89f870aec1c04faf8146115a7c9c5e90d864b827b8c6372a893ca61b38a8a9e470cdc9f54f05949626a408689da9b270c441c04d8f8ebe19e26c6c78b0e05362629d857c9b0f1a842ea4d8399aa1b6c4a04d7d94da03fc8814d799f5e136c77a4137826e32d26b8c66b099135b63b887630e051136065844c9ad71a5c34e85ba9ad34dc485e4a038f26280a6b0d24d09ca138c79d4d5d87aa032405181da9aab1b0c367837c9aa31e3c9a64d399a723d3c2718f5c9a73139427790c09a27098412e8cff8c220e6a67bc0a508f533c62f486c3083d33b6236803b07e93356236846b1dbd334e20f85ab08ad332e8e8869299731b141a24cb58d8614425cfc49f173d32ce24f8adc961300fc1fa496d961225b2656c6610571001e2e18006995300ec64fc5c30bbe4b2a226c44d0fd5324e2e893a0991f00fc23984eb120f241c1fa48618a3a04c443093f899171e4496a8bab083d322631b946a82b3031c0ac4c858aee1202640d15b0ca906ee33082db037531f68d1811294db1b3c5364c6ba732343a633c53b28ed318e204840298c3177c9ba45898b12471a62fd18b0bf53116307853f08a9310e052861304c1310633784c8987b14fc9e54c2f8cd630b629d84c8984f0b9417b82fb1e31308e61182e305ea40ea611cf3b05ba3c8a574c2d315d1162e05c858b105620bc3e087b3037e05540c280da981704bc9858f709813097406592f690070d4c918421d8ffe07d433080e910fa1e6410e8802980f16cc2644c058b1e48925fec67505a12fb6148822e834b07ac0d24beb879604bc3eb4be3945a285424e8a1a979b072c1cd46c98d920d0c1a282bf07011fee3fa87fa97870914a82471b8e36508a5d6c71722bd2ea63c98b8583de0fa24a4c25d04be008c4a44b7fa6ce1bf25bcc5a10b5a1aaa5b2c22d045616ac9354b638f262d6a5aed09b04e2406a30fc7930c3d2d2e2bb874a961f097404e944a96030dcc5cd42b58cc20e1415a4a0386ee1b143814995a3be3e4a4a4c5ab0b660b3c09c4943a8162a5a4a0c46d08d63b8a49fc93f167a0dbc547493f86c60d9c56b493797d65034a074929a8ee4a22469c303070109362fa824c918b056c0f392488ccb03b433248bf9dbe1b7477148ab8ee254c41a148759cd61364739484fa7da076a3e9ce5b04ce3a1a3adc46d00760fd492d80b28b5316a418b42b788d60ada3abc2791c951d4e1dd83a316fd1cde2e485c30b9a431a399c5c31f851c7683284db1e511b96a8690a08d8f188c3128c3a8d0f07fca0d4589a20643922c2c815168a2e6a2b5c3d3026a4f9425ec6c5068112e615e833c896f05bc0d044158bbe17e215bc46d08d23b6a119c0ef2485088e0eb8f4f09b6)) (q (ReplayFast.packedGroup 6 0xbc41748d46a37f04648df8347194146fe1a3877303aa08641a1876526721bf48cc83470ee6075410c834326721d948df86ff26c7163c6385339868e437c9c98cc305aa331a8dfcd8105e233426f2c2e7237d0ff6123803100f60ff46f24d2f9a5e4ce465e5307a20e20d43ff80e9260d4ce60a58c64a60f198494585cd220e493c41d835b260d328699c936319420ba4651536385de0bd468f5339998a325c1758cc6a62b333c98a8c96a6230d345a44ab995720d8c1ae89f8957326dc1af8ab8a45f07640ea81c903a248ba647c18d191d4af6181832b06f94aa619082cc98fb00fc63e4cab807e045c8b483f28cc713cc89142e58b1a163c17293830cc632aa937c65f0cc249bc66752998c0a181c6668c8d198135ce33091389a37163c2c68d1b270635ca937d3b319851ee617387b8a4bf315c0a68d36a49f441c01f8114a45f349c62e814b195d48960a6814f18a145e68bc8bfea40f08649d1823f1895154e3b685530eca15543a44d7b80a604644758d0e8aa7481c2a98d7b183d154e2c68553244a156453d52258b1a154c53a4d7ba40e29ac2c68d7aa427176c029520f8026008c09252078aaa4ea2902c4a117fd379602781428cc735d417d8cce85cb198c65e8c9705ca3272331c6631a3a0b8c66d492d809e01440a143db86d617d41ed48c19bca24b20d9c8c3104a230443181b2a2b70dcc8ad944506821d7c92f51e98f26497c25e47438d3e1e2c3a151798942306a8b6c6a10d3216ea8b5c9bf15e2147c57251638546227a8aac0f30616049225dc0eb09b612ea665c5d10082136466551398b9a13a4238872d276e45ba894d37d05a1443e536841ea1d7094ca56929ea1d315cc0ba81a48c5f019c31741ad8ac206b27c0cfa505ce3e027cfc0cf00553dae33593e11c293d7e25089689d631c543a245ff8ee21d8c37e45fda59e28922c9c5ff0b2617f270dc031267135ae2f2941c87db0fb46b5471987da1c620bcc3ed02f112de1f684b682df0fb40b74ddd87da51826adc3ed293133e61f6916a99d30fb49034cb987da54a2640c3ed29b931661f694de929b0fb462c494b87da33a24a3c3ed19f125161f692a8926b0fb494c492787da45e2490c3ed249d23d61f688f4923f0fb48aa41ab87da06aa48ec3ed2271246e1f690e892330fb4875402b87da00aa2ddc3ed0b7510ce2198b3c922f0bcc44b87b722d9244e21f88d4922335b49e8490f840207f41ba8664921733b401d9186920339144808f6e920b17248a3490184e23d7a3edc0e90cc21f6a47ecfd104d239c247cc1e72a6d23de42a84a88e9f1d3c23d48f38d86148c9bd48f19cc608e475141cf839e4892477c20103fa32e21cfc3af073d21362e4884c91db010c90242b585c20ad2475c23b262123a6291948a91cf0dd489447338ba21cca2cfc5c50b3d12e609a84b8889b18ec22640cd87da0a0400b80cc910b0f2c44248e386be4f62470c7832825236e335920e90270f2c409481186a64af23a7c4810ae6115a192c5c90c4d00a600b80291022094c3a7402983f607fca6780290402370c00b83251239235606387ea902308040ff80291b862472192c25306491d3e46d88f88b53086c09786b710210c960fd81ff2a463df2014c74f002e07ec0ff802904a63dcc73c937111f105fe7cf82691d6100a648e80290b5208040ff839707321c1c0b9817f0e9e07eca678783064a20a445288e90e7215844a240298052246c488874f0052005c0fd81fd11e6086c9cb8f628e9f16a4014820103fe0eec1e293a123d6239a2d4c029040207fc49385a907460ee449091eb11d916a600b81fb03fe24043a7821b1232246c49082530b511d3e0fd81fd03fe24b21efd3751c990c96a5083de805300a446a801703f607f40ff83250c421d3c478821b11c10c961928029002e07ec0fe81ff1202248410d82531f923f4413a8f5e864b00a446a801703f607f40ff83251202086c4968017005223541928901043607fc0fd81fd1bc90c9610081ff07321c1c8f5817f0642005c31681fb03fa1e043108325120a23867b782671fa10c9600b83cd040207f46a18fe72072086c19288f711c222042b088bb24dd00a600b88d50c5a08040fd81fd03fe00a40bf91eb1236244c47188ef123215841e287810c423f9c7d18239121d00a6014890b0e9d236e0fd81fd03fe3f242d4d3631ee500a610081fb0e9e236c01483730b51235646a82a3002e07ec0ff88fd129a23ac10d89171236247c1d781ae923708040fe81ff07320e5c3b493fc91d708040fd81fd03fe246c48f91eb11d60f14496cfc91ec609ac7f3491b802e07f40ff8253075e3f2248ac2532031243e640926e921b07b4917490b92320ebc4874905802e23c41e2821b11c523c610081ff078a0ebc47891eb11c123564a588d5040207fc1e283af123a47ac47448d591f223540fd8905128e1e5448588e9015a4e5c726490b802e08040fd81fd03fe47ac48e82531f923dcc10d8205122a4cec4854905802e0a048874029a91e00a2481ca6d0a5100a610081fb06f200a418a48db91b624141d7890c91b70f041d48920914308f41218f6e802f23e448188a1054223540fe81ff002e07ec46d80751bba53aa00bc8a112060a8400b48e58f065332450c8a1125a251c48193991c352286450894711aa240c9cc84a11269228648d890327b6) (q (ReplayFast.packedGroup 6 0x33b49c78c92839313642e191f3107e20ec3dd8897034713bc01f80370aa6068c2c6910511a253b205ed28117e900f601e83eb017900f601e81d503920fe20eac03d017a090401b81d508b2482a0eac773007a0d1c3b281c90dfe02f412080370aa6068c2c7858d18e215e42bd8d810306173c0ea831b195e4ac4005910083ab1c9401b93891ace197c66541c9807a0724081868b1af607462358c908393154c0d1803d017a090401b81c903a216349058459271502f605e8c4b007a07540a581d900a5075605e8c97017a040c68f403d817a0b946368c4b007a075401b84b30da61bdc3458cdb24de13bca7844b3a33200f2212c0d908da451a172c3eb006600f401b805300960914172919887d731241398c5685cb1b4c90f41d9806e170c7b68ccf271a4ecc66d859b198500f601e81d918ba02f466880370ba210941fd8d172982036464341d9817a334462e8053006e1644025892d048a176c2e2911f0fba03543ce92230bf100f601e82e518ca4d8c05e8c4b006e1b4c02981d9009653d2172c7650b1e1dcc33d82e483b302f40299207023100f60ea9363096607643b28773007a32ec18886fa807b00f40a680bd0eca1dcc02986fb09a2481c4de403d83b202f401e8cdb271a0c4466784d3197500f60ec803d06220faa01ec7650ee632ec0a6803d0df512ce3b287730cf61bea1f5c4e509c632f426793891ae9076636980bd006e1d943b980530df6012c268938d240e0fac667925f029a134c0ec43eb8066487a0ecc03713ad07560e481d50bfa314405e8cc503b207441f592251a4e040c02984b327890fae01b83eb0f521f7490943eb80661e8469083eb260500f601b8053023200f42ed45fd8d1631da2cdc5cd1bc90c6e0a9922e817b166c18d858f0bfa198c873852918e232bc9178d8118ba00c402985c11ab2091c8c68a231a96137405e8d668cc7166c18d87650ee61bf22fec59b06361d942c787732786166c18d81d903aa1d942c781c903a21dcc37f8c711a4d166e029831b1856439c259c4d100964e342c7803f0b86166c6288c5b096608f426d88230a51166e2e1803f0096163c496823f0bfa166c29486d322f622343d5883d00f622e40a584db1a49166e0ec81d5039207446938d6711d65122259c03f006e314462d8c5d23b23064421431b886e072487381d10342154c0d1876d0eca163418d43fd8b5a1aa2172c6fb18e100f688e87a0806f0ff42cd84b30fbe198c01b82f519761a2c59788ec806f12cc08c80530cc608e42e283fd273a00dc172858f1a6a46fc69b803d09a60fdc41b879d15364b8a411c6d324b20fda331c03707fa12cc3ef859b1986497c172811900a633642df8ccf273a3344269804b0cc600fc1fb93b9106e16843ce8ceb0da619442fb4663999e332466c86630b9200fc8e847df806e208c62b8c4b05ea1f7a411c82309660ff446f8c4d0d164e746434c4d89660ff42c782f5270a34da46fc4b3006e0ff42c7938519a1208e02984b3023208fc01b882324be040c2fe85bf19b1208e02984b3023208fc025859b0b8a17f408191bf11be17ec44390ef23120c8413a882291bf08fc2c78a9a8bfb014c496804b0b1e32ec70d89dd18bd12ce01b84b319b6351c17a868b192912ce25985fc8f4300cc027823700f517f601b8cc705f646fa259c03705ee0be468f42e5895a4e349c482e4806f166c2598037271a4ecc68e403789660ff42cd80371a3a344464c8c4f00a604643b981d504320d1411f804b07fa439c2cd8c9d05a6170c26d88b9106e1e7497985fa806f1db40e887a1073a12cc46f8c2b006e313402990e70bfa35d46848c65235a03ac0fb8095125a461c45c4c4d85a623fa46fc76d03a21e841ce84b3192a17f616985d30bf91e863d084b321ce0b4c0e481d10342014c615923f04a20b4c5028c9511be23fc63248df8316439c4968037012e35d407591ad0b86119445c8835107e47043cc87af1a56237a3d0d0e71a6a328c0758c4d18f63234699809707fa439c65184b31a8e326462b80310cda0b4c0298119009624b411f81f50f421fa49388321258931362598d470ba60b4c3b681d1073a17f2259cc2b05f231ec2c6858f21ce342c9c18c2b05f234d426e865f00a6170402584b319fa07dc626887d106a22f46a24c4d8c0e3512259c58d0b1e439c685938318560be46468d33012e00dc69a80530b820b4c62684b311fe315a259c053125a20d42c6858f07fa439c685938318560be469a80eb05a61e640fa84b306560a2c10a4d0b8b36343417c8c9c9943008c13143fd99421dcc3b286fd07fa163c0ec81d50392074463885291a4d32861fe859b1a1607543b9811904320d0c86f8ca107fa166c685866d05a61dcc0ea811904320d0c962c2cd002a4b122cdc59b05be0b7492fcc2b1a3f1a2c636459b85620ff43b681d1237e0b9c68f859b0736351c9c68c991a6a315c01880530232012c11f804f273a34dc92f84d300f61e9c8779271056627c28dfc68b18f534be008822e87fb46fc169805321ce30ac1799339023210c48f9883f0f5a23fc1a38d2f07fa319299cd1bf18560b6417990e700a60b4c2c7858d267234749c191ad11fe4dc46325339a37e30ac16c82eb05a64ce29b8c8eb11714ce610c83471a1a174c3b981d5068619b4967d2cf059946fe8df933919b60bb46635339a37e) (ReplayFast.packedGroup 6 0x416c82b86db20a906ee36e85c1037532466f08fd51e0232447f44cbf997e3f22663c4270a0a10b2662d0fd119d330e6468cc18ed249a265fcf0f202e177c6364cbd89de19843ec4cbb82963832657c01b2899329e2d08230994717ac7df4c9d82a6052c7a74c958a02325203dc07b212d325e6f6814b1e1d32562a6857a992726545f24c91806a1dca646c69f190f1e2c3a24c7b82ee050a63bc5c908d641148a14ba78ed21d7c37e4a5794ae0eec1dc8a7094af2e9c1e28a5698db00fc6244c699bb20e02632d2a507720eec5214c5f9c2e394a422c845095131768228d0e98b704fc0a142fba0b60bec79248f7906e121447b4c57a1ca109a628cd5b03a1313e25985ba989b3e6c2428f989897141420c4c498b864b2a620c5df1857170c9bc8cec9847013c2ef931c92bf0bcc7d2495ba23248624a9c5c308b6121487b83f492a305bc0a1494f92a6256c4a8810d129d256e084810b12b5254e4a98971020e257a60cc9190a292ff6051814297ab03dc09f4bc19232143a597c401059924864908b2f1d7e09a480f4b2f84d609dc73d4b158c1e115a2a3c547039d0e561ca8262961f0e541324a9b84ea288e1398ed4940b05e422380a6925b0b8c177902c9243393c7d482711ee9247e0bd88df82ee00aa468c135020122de4a280e0850b18b414248af98463e04776488980ea07941b492092795021e2018086909f0aec8ad4841a35211ea411c6810ace1cea400c0cd05351f861458c4280cb019403081428fab073489f90db0c7612623d0c5c1222912ae64c909b0f420c0481c8661061a3ce407482d3008a366404280d50426425c2de94bb007e13bc3b9859b0bea1b641fb81df106a20ec41b87ff112e215415c86930faa480c23484aa8f4301b43d090968fab326484d80451a7e350c47f8213041e425c18085bd1e7211b4676903910f220ec02a889720f24b7c210908c8f4338343ea8fa304721e847f347d591fe383239cc46d00ab173401d866101d213bc883859b05ce1dcc41a883b03be38240c287ff112e4a2c15c8693025e1c343bf873921c6229425280550fa912ee32f84ba80f73ce4706824720f2014403d87a70f5a1e6c41f888f1112383468785c3093a4c6a03dc051048e01ea3efc5c121d901ee0a5803100f51e8602e8d410f420cc40d7828b26c2004c04e80a1010a1f7606f81428f8f0e3c0a147a984723f9a3d0c05d04560a2c0d7477b8b9a47723bbc2e725151dce277883322d224ba08fc043023d1db63b684d509d23d223b6cf431ead1d9638b87468e0b02840a146e78d8a501a0f1c5f506de1b9a0cdc1e306be066a37fc1ed23ad1a2e5e08bbd0c4a2f5233fc45308a2183c2a746758d86148c381462f8d9e04f446e8d7d005625140bd8142806f00dc317466f806e492a333c0371ad5198e01b92f68bfb00dca7c45fb806e35722a1c0370a85176e01b8c408baf00dc7914591806e213a2c7c03724a1163601b8b0e8ad700dc5fe4233806e08ca2a9c0370ad5135e01b94a289a700dc65f44d1806e19ba259c0370ccd10f601b9514886300dc66b4405806e1c12200c0370ce90fe601b88ae87d700dc93f431b806e4a1a172c0371241009e01b802683b700dc87f41d9806e22da0eac0371f61074601b891e839300dc898411f806e047a077c03701dd068e01b877a828700dc0ed4119937e530c5724053892e491a025c0370c5e106a01bc0370d1600dc6348b1521ce31b201ec59d0d2500de0ea803f00a6170c0e88ca7107e20ec3dd8897028610bc6468119047a08e401e84ef0096068c01b403d807a07240ec82711b3634b464c8cd883b300f46368c77193232520e4c03d140a33ec64c8cc08233050c21781190392366c64a8271140907260298431028632340ec804b039200de01b86db1afe340c1388c8683b300fc02981d1194e20ec44b86dd09ae197c01b404b8a2e07649c08037807e014c0e88ca7106e1e742e1804b006e17dca5d86510cc2346a0ecc143085e00fc02981d1194e20ec44b883f0f7620d442d85c3007a01b401b831a828700fc02981d1194e20dc3ce85c30096050c6b186510bee1b4c172811903b10c6e075865f220a06c4a768f6d0976077c29c81310f8d0b9602985c3009600fc0e88ca7106e1e740a18d630ca217dc36981d5007a08f411c8d23199a32640eccd531ac9050e3bb87650cae00fc02981d1194e20e444888370f3a20fc3dd85c300960754081803d006e163c172831b0bee07640a181f50472336466492990c4e34f433f8cd119b61394a37938d26290766172831b0eee1d940ec431b807e014c0e88ca7106e1e7441a879b0096075401b86510bea33649718143023212146cd8405297600242ce840085cb00fc02981d1194e20d4420879b0096075401b82e50ca217d418d9219090a04642028d9b001252ec2ce843c86371d94029803d0ee6050c6ab823d1a7a34b464c86fb08f62fd2172c7770eca195c0e88d6e83b3195c0e88591090a11ec5ed41d188da07420eac03f03aa014c2e18ced271e0fda0eac1d9106e1e740ea80530096170c2fc865119b2014c01e80450ca2084c2e98d9a83b320dc3ce82e503b2163c029804b22f6474c36986db0a5235fa172c5cd007a34f49dc85d700a617e42fd86510db635fa0ecc5cd106e1e74029804b0bf219446ab41d5806e20043f0883d0ba2)))) (q (q (ReplayFast.packedGroup 6 0x18142ef8e371d523a3c01f8773075a1f6a7d5c5f30b4623fc138827920a2403c1808f05a4a633d271cd0f508d6393c6a7d4e119d91f8e06f864705420a8c7c187670f1a1e443b0875f0ba21f8c6218e391a9e10a447f85f30b423a442ee8c6d1d96083c1808399197b3c140fb860704de3adc71a8cbd1d193c167448e751c5e39e401f8f050ee53b2e73b8ec784de3a62636d1ff008a23fc0fd8347113e04e446b83070576020425b8b8b1cca11ac11e8c6c9d2340147594e398542310c323827104f2353c2f985a10b7a47fc80b80ab8bba23fc214827904e200ec6768c2b106e1e742fb8e391f023f2480d820f060207d402b8f0f01563ffa71cc6dd047a3f4a709d1ff1886114c04788ff08de09e413885af1f023f24107830103ea015c7878fff01d2242a6a7c2a119a3310ca674c4d8a5223625cec5a10b5a1a923f1c0d508f6233c3f1888f085223fc2f985a10b4647fc62680031d9616bc74e820f060238e47558e91007e1dcc39783b91739000e00188452359313613c827111fe21342d790110ebe33d413080a1252a414a447c0d5111e39440019186911f09e406a803b189a41123f1c5f90be616848ff87e31cde211476347e384f2213483f45f99cb221347d545d181aa080c10385f9084e1744490909d18861f8a2e8c5d10082109c10188f70fc6310c8d8936c8fc711ec4678e13048a2b122fcc20701be03742fc8ebf04e641e22fcc0410ba2080c06a88f70bba33446a78fed189217e444787e304160b4c57486a712813fb612182391d4a46347384d4f8406310c134846d199e090c11c928f231a3f42668c0d50406174447b847b119e33448a38ec899a309a45dd8081010616bc56982391a9e40847f6906323fe08ac1988cd091ef23ec76f8cd5188633b447b90a4840f035413b8207084e474475e8dab048a2b228e8c04104ee09ac2e882032382310c6e691b11d09470623d91bf919e2eea8d8c24526e5081e13b826b0406037c06e820718862484742804108d61774624824304724a3c72f918da3fe017411583310b56050c05184531cfb115c2a08480840f037c06e827704d6035423d88cf2362081c8c68e7ca36309dc13a8ea8840f09dc06a91991776020404185af15a6081c11c91ad23fe08ac89081430662461c74e51ada30e39a28cccec7231b01048c3c485208945a6051817908ad407675e82712039384e8808e12a08b11ac8229156a2b7174411b93c09c47121425495611c45384e70891471c2537a66f48e11108a384a52dc36f06d2296a5c9c91b06fd211690c8485108918261b783691725026e22d86090136121498c9218a28f12148228d5ea26314bc809511f8afa478a88cc60f0e45445e5c581ae9f7b2e3c5624deb8c22097a6d6cda104e23c3c7e48fff203607d402785c9015703a43b980ab121536866f682711b51015643c805498ef37ac70182711b4d2e5646c8ec50b0a35043678381168a0d1415d81af06062e524add16306fe4a3a104c207041209dc4ad82371cce31dc734495b9b5a36844ad8daa98ef121463b4467890a119cab084a8944742345118fbca22b48044fe51019b6a117c70950ff84e63a9287bc27504ee3a62876ce4b1f163e344268f94a1cf028401550e3848e09049f1508984ba33642c64c4b806e312c0a1502d8d9e04f48165055a02609c4757502d86860c045365009a012426a806c27904de40146d1823f1cbd402679c859b2071401613c826f1d09106620b84191f7f16849864fb19fce383411f90969f033e0413c826d20193e0682c827120093dd610890f30b46004c2294ce3889e338c2284f57a012445c8374f498a5e23622c2c8d90b0a3b124dacec51a82542c5364361935e26d41b089c09bab375413b8dae9e873eec1238dd4978753ac7ee827504f22f0c6cf4f23827a1b3c15d834496e31d4c5b883af17393c161dc9470972b4c4c52a4b6f84be09742d5944087470e8c5ca83af16dd3b5e3c6874487470eec1d18b7a8e9b4c6c3a691ba9da312cc200831c94bb0ecc1df83c114b938ee277924e9bcb0d6c1b38b169bb302841314d9b95661c345794d898f0a1ba26c0cf51143d35fe39093cc9af704f40a14cd9803633626bac037083d35be26891908fd7110c3f54d6b96461a0c5d94a4b94963c145104d698a0614a26b3ced30dba3b5a373c7930dcd3596032822a8cff19fc2304d6386ea45b437e4d5da1e6084400993ba9aa7354c2134d598b5a46426abd2b71ada45b41bd4d53885a148ca354d4b8d8a0dd49344d478f1610f2653d0f3042200446534d4586a62aa26a0c51728b934f60ea82309a6f0ccc0d14d3583e20dfc19881429a6713bc862476d89d61db2696c76d09de46c2695cb23262227f2602cc050d9616ea2f7c40f0bdd349e1f685fe993b32746e3814f1c4134969488d689a4711ec2b98a2a9a4314ec5154d1f820224646384d1d89b613bc7684d1b8636464268bce4309b238ea688ce9f0db63a8a232c4651e7d118e72084631c71343693c8a2a9a17160c6c4847a9a13199c20d4d03a5da255267ec2630b660b4267dc60f0345336e37786f503453366011813e99af1bc437c81a299a344840a14cc99992334484c86df2115334636e86e1211d333e01d8c4898db3acc6368e34999b432484484eb1e69332e01a85c326e501ee03d905892bb02c4057895c9993) (ReplayFast.packedGroup 6 0x36b2258c77101aa0d0c8c78c771f8e12a60178c2284ab310c8e04209884e08244908c43289a11ec467801b158a53dc5e1420981aa533c2138c43289a11ec467801b158a2edca7b84850412353a110cf6f108a3eb2055cde91dbd000e00182a106aa195ca9887790ed61dc47c182a30c8e088484e8ebf1fd611b401d85df0b860fd4624883704721e747d485f711fe1b4c055422180060a841aa865701be18d4319876b0ee20a8c3238221085223fc00c82551d820d1c37e8c2a84ab23fc00c84292a621dac06a8c4308f6233c7478e7b068e17fa110c00305420d5432b95310c663e0c32390f5095223ec2ee86270da617dc443888d0f3643bc41e8ced12a6396c7388e871d9207cc0208d5f2536015c11c912308b20adc110844f04aa14ec43e84b11d9d189e254800311f643d415083550cae1de43b587711f060a8c323862710a91d36676846d29c1189ea98801907021774947889f0642189c72d8e7104861d32313c46d199e090c62644a9a1ea000c150864701aa310c46788f70bba189c36985f7111a20f442c84a9090a357c7d6462781aa191c15083550cae1de40018c43119e11eca98876b0ee23e0c15185af172a0e04055c01910a9000e00182a106aa195c06f86330ed60a8c05581fb085223fc02280190fb617fc10783011e0a0e647d582079c6e3aa2055c00305420d5432b95310c8e43d44908c43119e02ac36982071c9e3e9c7b285df0745081e13b8ebd1cce04e602085df1ecd02ae15083550cae000c7c182a30c8e1de406a82071c71000e09c86d30c4e0a841aa86572a62037c3b582a30c8e000c44781fb085223fc2f980450bfe16f410783010155223e87a85d108d617742fb8887111a1e6c41e8ced1abe455c1f88e451c8e00fc89192f51c5613c4258865918bd000e15083550cae18cc09c953101ba037c31a87790ee2191c06a81ff1886513423d88cf01422eec0a184230a4633646b188ff00050e8e2fb925719d9000e1d1888f000642ea447d1991cb117469ee826b04ee3a1209cc2a105463e0c1aa86570ed6189ca9880df0c6a18cc32385d103f610a447f85f3008a16f409c820f06023c14055c3991f5617e40558271197902ae0558e788bf33a4422ec271202d04e62f985bd0ee254c406e80df0bf21174447813908b233542ee8e1318d9223e44782711d8d223e73b80ab201504e602288ff03f6227c09c82bb060e3eac44782711d221774636488f997e405c11e8fc888bb035423d88cf0b5e223c138845d1d39223e803884d1ced17e647f84292a621de43b58c43289a33d423d88cf003602842d781431776108c7828bcd060e2f542808c928ba3191c15082a31f060d5432b87790c4e17442fc8cd1111d189e15083550cae18cc00c86351f060a8c32380d50c4e3d22445c32106f5189e36988ff0e4a54c487a8e6908d63f4c9ee85dd0bee2234445883d112233b431386071c8d3f4e3b581ff1ef70fb43a24e6984d609dc7348c431d0a397c23580410bba3d9e11c8c489cd311ec8cc88cf15a6000c11c8e689e931de400c88ff2a620e04103846b189b3d24621928f113e2e6c6388c4c9e9311ec2d790ec8bf339642fc827118863dea72ac5c51ca9388e01a8c2288bb11747114ccb847e332a72ac0332361317646b8c5c9bd342947fd845f1089374e8808de8984708fc6114d4f9ece374a62ed4c51cb5235e2e2803923610e8e1d188d68fa706bc3e9826d04e63df2551ce5515363aba1efc3df1cc9235e13b82791f311f8e68288d6874709dc13c8f9b08de119a1aac2a105463e0c3b0875f0ece1e343c886470ba21f8c42a842718ba01ec75f91c118863f4a03dc42723ee522406a807b041e47046219313073a295475a90191c1a425c79c81f7012a014401785c319da11b44858425107e04160828aa280f7109c03d83551d4a41cc2db85c31a9d01ee1a083431a5e0aec18383a300f5317621380d51f82396c7d48ddb08da332c62e8247090a3e547d6837f1a82310c7a4485581be21542f985a10b4647fc7478c4318563b047f6cebf1fa7407c13690789d83011447f842903f6000475c820f06020e647d58ec11d693eae5c583a3010212da760cd3f1e72426c81c873990f21ce275ccf811d4930ae8ff804511fe07ec1a3889f027233a415d8307003612dc5c590971d6a41e47f385dd047a30aa747c8ff0852035423d88cf0b5e39ec75f909f20be00ec10783011e7a41e481e818b0ee539ee47f8b9506023c141cc8b71210221147f34b95a0c621147ef48558ba2035487a8e5b1f5233b4236883710aa12a42428fad188653123f1c2a105461d843af878d0f22191c3f18e8f18862e5473d8c97a3ee3a3c62184272912035464b8eb91d96083c989839d14aa368471a805108d624140a6852f1d5d3ae61a3835506860d0469782bb0746368475982471995325e6218427291203541388279192e3e041078da11e1e01442378905029a44c264bc27904e20d1c1aa8343068211bc69783071b42325c02889049a5f084487985a11a5d2e5615082a30f221f8c8fb8e8f1886109ca44895b0a5e2e52747c42723811f8e32382a105463e0c3b3878d0f221d7c2e880d50fc638e43edc7db188639ee71b8e7b04de3aa271bc27104f2403a3edc5f30b4247fc2de88ff05a610a423d88cf0b5e3eac74d8eb91d7a3b04733820f0602)) (q (ReplayFast.packedGroup 6 0x2742161c8f11c950a8e31c9530854315f4240422187a2050a104d099206e4bfc79b42079c1e36fc97f8df682b300a47bd4105806e354c02540ed8ece1de432b407b8b8a308a001c00300f61e445d5865701da01ec3c886570c6a18cc5d586d3020a0fe41508003168a0a8c32380d5040e082422f86fd02b247dca448779002210c4879830100320e5c5c58eb5212e3ec46208fe684133f7447d8dcd0b2622343d58209009e23f47b74209aa8601e40198e5a840f513400d81599aa6337a076c6350c660a845a282a301be017c7b8946b0106108485580290ef245b43178d5680f704141fc82a100062d14151807b03f603b40ac820f24d60e04180830f205a0d140e581d32912019c09a9313072e17cc0228c890056168432b841f0f1a47c45c585831d6a426c79c903910f2424a0acc0ed00f607ec08283f90542000c5a282a31d72227c5cd8343067e072c0e181d32912019c09a842911fe17cc0228d99191200ac18382bb0b4212dc2108657083e34943c691f11c3a160c931909281db01ec08283f90542000c5a282a3188633d4110847b119e52242d781f706fe380c7ef9073047e2b4a03dc1050fa60a8c03d838105a60dfc08280ed29120562076c2a11886081c0828003168a03b4210847b119e4bc4a4d8ad2840f0a8c03d838105a60dfc082813d0fa6056615182a100062d141fc81f707a60354103825f01be07ac0ec8b8b1f46425c7f38e0d0b8a530203dc10507f20a840018b4502b22e6c1a1948900f623ec9478209084223644508df2841314b42c2407b854204141518c4308f6233c2d7807b1f29056608282a10546256c8b18c431f2a436403dd0730542000c5a28fdf0bbe191c03d410587f20a840018b45054608241618105291244ec8fb81590da61e445d586570ed618cc31a845f0dfa1bec10784b1083e004400e8431042643cc2d282d30032189c1ce9191171612a2258c20f0ed61b4c8fb913b2912148c27e841b002210c487982d300320e745c5862709533ab475b94bd1c69117e0fd85d322da08420acc2c3291208241fc82a100062d1415183a302b10fe63b0936687470d0c1a283010701056608282a308bd0416161820900060a846218159020a10b41fc8419083e148c1d144198022006c886821287f316842d5935b04250e8e10482a11886233c151847b0b5e0b0c082842d247a44ec0018b45205a140c27e837f07460984a08801301c24b6c0f5892519250e8e2d185b303b2084c35280471925041610482a11886233c23d8159247a0b0c89d8003168a0a8c082841903d640b41d187912686195c6578d0887472b4c5c88a0915fe2efc52f8b4f0772086c40842c3841207ec00180df01ba017c2f980450b42168c2548c89083e195c0ac87670f1a0e8c0a1816f02f20b0a1d1c00300be12a464486570f1a08242f985a1083e056421481fb008a4b9c2108c8b0442169406e80df0546072c1fc8135123647c422584cb0746083c9898f5118e2295c82a43a3874611ac2d743f98396000c64486570ece07ec151837f22c633645ea813f0b223d5c1fc8d1e895308242f985a10006017c214804525ce1084645822111fe0a845a282a3205a117e1bf916307473e0476542c38146447a110c5f30b46168447f84290006017c06e80df05422d141518c4319ea09840ac847b119e0f4405092fb083e050c210902d2156142c935889f222641a45f24209a99e0824110863700060a84a26801b19be354c10482a10442000ca1f8c4329121dc45a282a303ee0dfc8b182c304ab11ec12a4209844218dc31a86330542000c5a282a30c8e035406f80dd1ee2017c210946b299e1de40ff8c43289a11ec46780a1028604f46ab893306fe08245694221a99e0884150800318862d1423d88cf17862b4a1aac5ab083d09566e58ad28443533c001805f01be195c3c887670ebe1d841508b450546191c06a8c4302b211ec46785af15a608241bf8207039604f4196841f07362012104d0f504121d34725420984ee23c2103c58d03ef0d0c7e18344820b47dc070804b0b564732076c0030542310c0ac92fb0b564ed2055c23f1f9101ee0208f6680070d5432b86350c660a8c15086470006081c055842704aa3fb4213825503f61dac3b880d501da179c69780191ac601ea076c0ed020a39c46658db4820b08242e1802f00a24dcc61195191fa23f7c212846d07ea07dc04a820f107e242c0828f08841337d41368e0c81db3b7c813826d212d02ae001820706aa195c150864701aa02ac84e8ebf1c223ea4490802f0b8a5134611801b29ee3faa055c003040e0d5432b82a10c8e035405594f7003651346e68c5d11f502ae7ee80ab0412373402888d71cb63dbc7be802f2a86308c61987a70b8213c487784a51f8a4624071931706423ed407680eb1f0a437c77d42098156310c6e988d71cb63eb422f8220815723ec62180aa840f000c1aa86570c6a18cc7c182a30542191c8fb94890ef20354213820904aa0e8c80e84a929ee34bc2188019227a081a254c5bf0952399c7118daa895316fc1388def09523f2a1d1c427041200a43b587710746179c6978d630032325a1d1c25501aa0e8c74885bf0962015c3ed826f1b5208fca7747db9c46368a258ce5f04de39921d1d48904e209e480b85bf0bba12c4107862707021b4c1d1462784f20c3c1808da1005e) (q (ReplayFast.packedGroup 6 0x2f922bac37f027a440c3678a6d0d9207dca3b81a9185a15d44678b9715a652ac3a9953a97d3000c02f91b718d12f865f08a1110c22fa26c1c3f31b064a0280ed4ab11b140562b685829513194442249cd8d8a221a4d7cb3d139a2cf4544835b135d40464948528a00f0b3ca1b84d298f731ec0154ffd807e476a7f6c0f700552aae48c85110842145207bc0f715553fae285850108453f4e881842125113ebe1ab8b6c9a5b11dc24c8fae8ecf1dd43b38702992f325c7fe476d8eda34b27e8c6c50df53f2e49f89b8939b0dbc4e6446388c6119623a8464984b309460d4b1f84521b021aec35d163d33ee2ee866125e9322e305844e8a8f151c6454b1f93aa0da458f4b21a8ce19b4110c0fb01ee08841654aa78c1611524f4c34b13d12a4e918834d154d27ee3c586fc93af2c844eb836915250fb61f6857c86bb0d8c1ae89fa8c17182c67d4c07980e115a7e1cd7119693ca637a86f70d8a0f4ca998cdb0966150c88191f925c20d142d08a250e2e1aaa6d5cb1519ca10f26a7d53108052c76305860f19ad131629d84c495832ceca968972918b51545f188c50f122fca55ccd4f157236ac58e4361a6fe4b8431f88d4867f0cfc1b08ac106da50ba560cf2915813efe6a3837a9f771cfc7644d3d887a34f2317c62f040229b27dac51b166d3eb6308860d19b53eae21e837a9f4f0d8c50f49cd86b227327afcf5f18851d1e3c5874686a30da41a889ea9f2349e46624f87a3223d42622d451188a068a2bac57503512d861b7835716c12ade55b88109cf713bc73d4f838a7a13227bec53f08f53dee36289349733285c1b48b98908316ac2d185b310813de62948f69a216319c9444f67945e0d5c5b44f5fa4f243f27a6c0452ab20212612ca2d0a3630927a4cf4d09de42fa254c03b09513cd64c38bd909422fca793d1c519193b263b4875f0df53b1e68584809d8314ec2404d21988611ea5a3c47b1a4212024f1c4d521590e9e1d38ab2886b10d44f18b4706ae287a1dec3bd2a1d3ae65778f5f15b93a464a684989d1f366429686cf270d182630494ca9d0b0aec1cd876903ed3a0e052802a9cfb45940ea4bb191f22ec217acbe915a217d45f342e3802a466a16ec2e305ea0b7478f42e3a06e0b8c79b48d3a37210ec021808519d2234c9c34e7b85ce4c1a0d9c559036539a63888f86896f00a425b451983ce14622c4c5892a151e8601f87a08ee700fc3b947b989de1ee2733c0472721397e1bb91e89caf010494d4e47805216ea0eac21903a9162e0f2858a98170f2c60545198a32518a694c1771a5138e628f924c8baf0f4c2eb48dd8d9e237271bc3b124c9388e11f93be926b509c49a4c598052316270ec49716890e8e1bf843b005201148d28b930745384e2b18a7a9c2315945354def857e0c5217bc2f505ee3cb26a2c0d30285331622c8cc487e711ac2368ed4822b00fc08a83f293c3133c2728f26878739f423d43bda24e27821dbcd4507860edc1de8a489bd30d8c5914dd39b5a27f45918363157d36b66d6835f06ba26fa6d6c9d906d22a526d5c36913a535ae1a094271235357e6b58d5e94730db451c4da38b56006c1174d7595ce2af41b689bc8b1310842c44d6ba22a0da41b78bb29abf2afc578836d137d353e55c8a8c87872c8c1e18a589a8b29ec5da83b5167d34ae6b58bb499d3509c67443499a5635144ec834913c935161a9835f162d2aae07d8142886b10d44de49e193f60d444f049e386d20d444f14a01805225122b4caab0ad120464088a00956f35144e14a518fb633421d0ca5107422c8c1d58b7487430e841da8b1a94a329641d08a5095572aac1de83a5156d15a652192b3147115962b28569183d347e5e98a09178e2e44a198a6099a32bcc4df8ae5157e50cc51f4ccb97ee299ca198be4997f337479a8f9d05c640ca43dc783242221ea65ec74b195f3ac42bd4c979e120b9c7eb4c9381420992645c31b0bb531de3618d8c980b30140d14c6f8f1a1d22636c0472759317e1168fbf04551146051845098bb01941174c5b8cd60c72626c3eb04c531065a2823698670d741b58b3c92a307ac06e808101062542615c11b023a00aa11bd4d71ed23fcc11b8fba928f00a44a34bf197e2090411d8f6297e3374411a8de0979b2f345f88fa10482382a5f8c243048e37425e6d0571f1209146fe4bbf977e382c11d8fe4977f091c11e8de092b7256c7c48f63047a3e824adc95b048608d47f2462f87a618ba5cacb45084d2d3e0e58bd50b220c72491c9231fbd2d367c8906d048a37fa57fc0432a9d297e319863522da17fa509c219045a075663781d493ff29b45a2928893f3195c5d58ce493a314fc2bc46098c1227e41b58a0c92b73f6411c905692a700a40d381a9008605ba499ce5704da3de2133c27304ce3a0a490c1cb014e246a47ec2731da608e473648f7814617ba478c2bb072d235e1028b2491430c74447c4c71ea105fe0bf9014911b14a4211488787a6246c015814301f60d1242cccd90285215618e91d705a12046561835716992016a4488e6834b47dc0d245f78b864cfc2fb47db937e2afc1a98aa48f5747dc89d914b1ae9189e07781208bdf076c62d459397e22f942ad8a668b0b2b942b28a3e8963331c29443f18b86284c1f844a9807e38aa19fd231067e0d741b289fe867f0cfc59e44318d9617ba19fc36f06d6) (ReplayFast.packedGroup 6 0x3f9c42490788b6309d41398ebf1ce216c476f46c98d92201c7d08fa31f363e645448f62900f09e440346c98d92391472788451ca1201e7d48f6f1f8a3e147e08e5b224617044258847100e1ebc44b80b30d1a00141d78cac82ab51545f181e7249205523e9cebb151239b233cc0df01ba05dc041808105ba000c4778029118a00ac050814306ea2d3c291817d054e095c96e94e682ef020c04080df01ba05dc25b80ef024a03740148081010605dc0b780df096e03bc01580a712a2251c00182a706061f4c1bf8335027a0cc4262829b0ed619e42ea89268fa700a4040808302ee05bc06f84b701ba03bc01580a705ba221c21144c7a99e1f4a0bbc003054e00a416e84c707020dec36281770f161d143b58c13272a23b20bbc4c701ba037c1bd8003054e00a4041808102ee00ac45789a5014d22be05185fb065a0e5c88b4177823e03dc18d88d102ee445a263c4c706fe020c01480dd01be231400182a70baa04846ef831d05360afc49344c781ba037c462808306ea131c79394e6898f037406f88c5010602044578523110e233c090847b17ca0c7491584c70ed922be1ba80dd01be231416e80830102048418e8a5d0d8622bc894940294bb0dd401488c5005617bc4d2c17b222d23f62d591970e7923dea929548910f148c44348ef80520dfc1c0888f118a539a476cb1f03a122be0be8815265e19dc18e837a910f00a41ba88c511ee00aa3d4c10d021626921aacc890cad0b7616e835511fa1bd4343c2a523ce0aba2a6c88717c90fb68e182ae85bb0d5447e842100be037406f80830f520dec16e813d220623bc0a1831b02f23f0a16ec0df01ba23f402f82dd010612dc07788ec85bb1ea41bd83550106037c06e88fd00be2a6c2a6868707da0a6c44782dc87db153434386f50dde0cc42f691c70286125c0bc80a30c160fb48f142dd91fa0d5402f8a9b0a9a336c06e86870f52037c08f837b0106000c21088af053627342058023014a331423d8b2919a631ec7348bf314ba0b74698865122b1334e7dd8c2098f72ca45f28ccd219233723d4c0dd000623f41aa837521ca00a43d4840f22da3eb439e82a68f53020c47e831100be037c25b802906aa0dd487286990d3e361c16980dd0842346c54d854d0536336c7d685bb0816331461084810f522f92610c57d1efa48aa54dc003054d23f61aa842126d20abc47e837b00be037c04180291536254409a8c11824a12da54dc42106aa3b2495b88fd06f6351c0149369054e020c06f80dd00be047c54d832b26120e6488b4a9b915e0a6c4e6840b111e029466288a108f62ca2510c8a1165123f6210835526d20abc1aa837521ca108495b936901ba037c04182a70536108495b868706ea3b242ea805f118a00ac12d80a50142356c23d88cf11f91b263648e5891fb17bc0a1840f0a1616ec33c83031ea22f92462c0ef01ee0c72457c9cd053602944478497221d228677488ae910f2fbc28d8a1490c341f4aa347a98f5221846bc88fd2415218608c84e5099e3c0ca938ef28f53551c27284cf1e650b7616e8fa08d93194472d459389ca3bb22c4cc111442218461045758f52425a2a6c64328d50d561aa837f00be0a9c157828101ba037c04180170a9a15d423d8589053602948bf891b18f5162614080170ee22f84443813d0bf515d62a68355054e0a0400b82af0106037c06e838106fe017c198832b0bda050c4a881790c4e11ec24080a300560c6c2c484410afa520ca3f85ba8a9b0d541538281002e0abc04180df01ba0e041bf805f068e01b4364854d020603bc181802b14da2f8414d80a511aa233c97888c48a9b1b241aa82a7055e020c06f80dd07020dfc210805f0aea12dc140801705a6006414d888f14da334ca3f81cb026a246c8c88c71014a15341f995470af6164c54d8fb88aeb12dc1538281002e0abc1c082d306fe22845f0829b111e334c48d8257014a15d2669c281002e050c951817928762fa69af8496914310246be813d14da00ac0a1888f11922282364c355054e0abc06f80dd06fe0cc40a1828b0502005c21086c90106017c0bc8421081222825f0cb4328d522862288be3119e2fd4a5488d8911f0cb407b90e7028515d646785748cd727e423d427d816209f21aac35500060b8c1c0837f08420a9431c856d111e0c14335847b26861204450942914af152c2be48a198e245fc46c466b8842440c33588a10991223e1aa8003054a18e42b6845900be46dc21d838105a60dfc2108ddf063a0aec5f0888f18e2551c52b81a90ae611ec8bf8cd3091a0a6a5f0d10328ee2286760847a8b73072c2dc4575a5e215d21aac38105a60dfc2108355060a22845368c7107e6551c511827915452286450835500060a9431c82e306fe10841488d3505161b24881866b099240542a28461203922861c08355060a000c152863905a60dfc21088a114da31c432b83f30f1a433c5b895469143017c00191b706aa0a94171837f08420a2c45086c998e20fcc36448a18352440c61788cf20391b2697888d886ab000c02f91b7070210841fd834700da0d54a2b8be90d9231c445083f317c11b26001838105a60dfc204813d0d9e07dc9a18ed71b0652ac2bacb8b2a8d0d5600182a50c72017c8db82e3087610845f485750d92070c0e991d7053645fc029835504c51b26638837f0d924644634cf5107e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37406f805f205a076c93c83c31535057e0aa80450542037c1078081096e0e8c06e8003010e0dfc15288ff060217cc2d28c9903f60e94228874b2692057c39c83d50af605e438a8143026a04f41989191251a0a6a228c0df01ba0a941ea845124560adc5b88d6117c911462a5857f056e221c09e8a231fa50e960aa80450542037c1078081096e515c1d1842307f60374001808706fe0a941ea88ff060217cc2d18c9903f60d1c036847b090211449a4815f0ae21ce48bf829b066217ec0158457063650f47a88c710b120e94469445189021bec3e9857c85430e8c7a68154810f0e8c0aa88ff0602083c64c837511fe01147648c8d237a4adc15283d50be6168c0fd82a101164e946cc80dd01be017c14d81db010e3e441e18bba85433b2495b82a508a2037406f8081053612dc37d858311be098c150917f0142154246fc39b04ae237a37dc47b0902295c8bf4451a56e4f4415743a38746037c06e845106fe055415283d511fe0c042f985a519323a3c37d874b0a5204f47e9814306363e0a39cd4c726124ffa37dc0df0df512ae81c8f39213634fc39c8eb4874711440aa82af07f20e8a228c1551a9a17cc2d285a3008a23fc1078c990df20dd42558687054a49e422893a508a646fa228c0df01ba0f540408523096e114468d88cf17ca1db4657922a89571be40aa8d4d054a0f542f985a30d0e49e406f84ab274a3664551c3c303b512ae0aa847b008a1be434380df01ba0a948f38d4d24f223fc1ba86d30a2e0f5418082d30be6168c10781fb0102148c25b91690bde050c0118129118a32341cd84aa953731c468d8c688fa705e450287d2874b29ac5d083a517012976a4f83e11f9a30d2150c4b7054215fc15b8be517163582443cbe509ae3d4237dc0dd0df614a239cc73920f112ae0aa8c99068e01b45c58209110e334432884aa82ab0554510c3d5054b2a6c15248ed8d8a23b2457cf4109aa3d2a42ad17f092d0a9e1398ede82ab0554153852f0deb51d42ba468ba94e425a29ec13d2512050c26484798a7a151423c42a782aa022c00182a701ba169c9d2954b10aa1bd4457837b24861a2c5518cdb096628842d085ab04521aac14d871704c5288602f841d25f604f479484968d171bdc3779279102a4c5c5e382230d161a5c34e88ed924e23b2345c68b118a336c14794ce915f0554045885500060a9c06f80dd274a552c1ba86a106221a7c34c892719b62884872829b1f5a098c8eb8c21115d288693c8a5d118b120423d853f162921560aa85a710aa490c1bd808b00060a9c06e93a52a962314510805f1546351c38887130e2a1c5c26482cf04c6458414d8c51083a0cc49ca8cb4944349e43c587451d621c4438b8dab059e11ec4678a20918b05542d3885524860dec0458003054e037c06e93a5118a131c52e848108f645fc3098aff23de15f40b9931295ff4dfc1e18d7a918b490c93c84c71f222eec240847b168e28ac94485730a4e2312551cb432a8921560aa808b01be169c9d2954b10aa0c741728aff033a22be24088ae90ab0dd40aa808b0b4e0c0c793885514bb48ac457c2b7177521560aa808b274a169c06e80df00060a9c1ba83031e4e2154240847b1a1615f421f854114ba312c4574a5d82aa022c00182a706ea4e942d380dd01be0c0c79388550902342c23d857d0a8217bc36183470a1a145c68f4855a3ae215498981a90b5a16cc915919704c60f0c321829a94474f840a148d191a23eda462cec7115f3d445e3448997fe122458542dd9412041c530415585ba055446288af06fe0e041828a5d084515d651185751545297600182a50a5229b414584c6934b1d3c76348c585ba108c462837f02aa0e0418284c72612240a47bc27304ea3b7a469d08d0ca2422a462c15505ba22be37b842282ab055446288af0701234647b8ff0918b055416e88d1118a0dfc7e982af054a49e421d88d308b2233c99882b691a70a9493c82e30876234c603853b090223867af84c691a70dfc40a86870f1a1df49a186cf11a6145c1a3847b172e071c1f08829114a23840d48ccb142923862aa858328522f945fb8b7d11c22fd24a8c4a328f523f65cf897c91df195c5d5945091a3231416e888c915f22bc3c88686918b055416e84230df21a1a457c155055d223e021819f033a19ba443cbb11459212636180190f1637740d144518502005c87e845111fa050c66c8452908f12745ff445182f21142403c52310291f4e5c981428df7020400186cf027a3f4c5368797028653cc2a346c98c4609f20bbca730a36269a0aac0830102037c06e802902ee05541c0837b0d8a223c37d8143123602940aa837b010600a406f80dd010205dc1c086c5111e1bec0a1813518221b2237dc1cb068a0a2c89091fe8d9302040bb80dd01be020c014815506f6223c08f88a105ba1254001847b0cf32ca459d849d166116c6599817d9f6a27620aac1770052020c04080df01ba035416e88c500560284052814302aa0dfc09e83310a5231c4372817d144615d613c921a82fb3b5476987d31d85055633c89470106020406f84b70606040c0bb802901ba231401580a1028604a416e80a5092a023c169800301aa0d1c03686d306ea2d3c27885230d8605f454d8281051615d437d877d02a915d60c1845919c2196436485b10aea09dca1a8eab1cca211475445758aea) (ReplayFast.packedGroup 6 0x2ec422c84810aaa26c4001834f0206326c2de896b12ae293656689be92af1a544ab835716da2d045268afd04a638da4b5caf715e628dc6d48eb3166a39921a7cbbb179a26fc1a78a3712d6290a5e6c69512ae0d3c1ab89af16d92eee57b8af3137e28dc1a74a65919e11ec3ab89b087df1e5432b863307d207045d58b5b053e109c9a1842d0006310c12f8cc5083248f478283ef08f635441aa8c6d0b0613f43b68ad114ca261405689c09763131c12acc43198a09524e9c9d304de2ec24e9d00b13a63f1a5d8d0731fbe274e4e98c9e974b415c6fe8fd9006a327a5cfd0571bfa388c7ec4a8b87820eec5454b938cae109c01b8c888b2f0fd42cb8c48971b07844aa496b815a25aa51bc3c5075e28da529c3ad17190d3e54e834f197526be1e283af14a50d3e54e814b1b4105e61a78179135d2df68888324902320445694a35878a28d25bac5c9187e455a5b8ce031fbe08fc8394b65a0d241c22e5cd750b96287c1b78ba4956f1344261434f869e26ba47ec8fd172d205ea718bc6902332cc4b44371967a147c4ec420b86e2205c105435190220d4455b4b618c221c8a5acc1d518b92d3ea588ea296873a948398fdf02a6380a20bd50b082d2c4e07b82cc953b3c3c71a82711e712a363ca8baa92b3089c15247e98fd2369a12dc25b05351fa675182451c95126e321849b01a25052372c23f1fbd105e5cd841719ce17a41a14699816202bc4ac41539b0a4c8c3f480af265105160a9814516b21a6406a814502a62a3454e8b13217a38847fa8b610b862cd414086e518862d32589c153028a2a3434c80d5153a17245a68b4f23be2c4c5a18281166a310c3724a9d9bfe41bc88d8fdb009e16d234cc14502a61a64154828116b2054c54e8b4f16c342f47108ed51fea170c59a80af26452d3e2e48b1323be2d0c7118d850fd220f43119142968736bc13c8e06966b23ac8a14b139da609e48454a9d9bfe41b488d92a71fb52a365468a9316863d5c1238b35169d2a36a6d8a9d151a378a4efc64316251a6634c8153028a277c5acca9316992cd6769827120452a7611e823b1c3d2a36123823b1fe5277e59a8153028a10b45a68647151a000c3048795053e2d6c67a884f13be26de54e89b693bf27044ef8b5386ae0dbc5a94a8da2362d623abc757151a2b5c1ad8a9e96b337fc7ed906d1d3e08fc6544b4fa17a091c7104b4d969a2d3c812826d21192d3e13c827120252d367408ed504de3aba5a1cdf11c412cd60a98145166a2a4c46c4b35885a054c598c23715912c4e068829a959b2a941ad8af0953b2a741ad8acc95ff2e6c0e991410d9a0d0a4efc9df12ad0fbe67a934307dd27064e08af7aa3a091c11d8e6e95372d8450f4a8d8eae0dbc1ab8b588eaf2a3450c415382a61d5a549c28b14420a94427825f1b4609724efc35913bd1436286928e951b1a544df4a5780ea261a34ac36f0d29054e0a986998f2200a40a287010d321a84511c8f50cad28861458b64941b277c1ac8a0c8da3068c33386d0941f00446bb411580160452505c2a5055e031414d4a07806a01da4f7c5c30b9241ca4e9c035007e36f24e0cea31b4e08fc73149b19f023b2c752468f8d1e0e8e1d190ff1f2926065058621141d23a6a8082a890f703dc168415382a61d5e21694748d2b0d644f2468f874643dc3ab451d98721474614415382a610b450441538d1e054c310842d179d054e34791730e02054c0a2842d0d2a45346e5830b179a0eec1d783c514c2523c984839916e91a5664e92968d1f0514380869f085a2f4a2cac6950b2a1a3a39dce1d238d054e8b5873b028a26fc0a9814f0e021a7c08c8af30d861c0c3c987db157e2cd488583bb127636fa0d6c6210f0206b239dc1450e0235b433d869f02321b0c381879315de04644df8ae515e62afc31081e7293e0eec564882910f622946cd873b0aaa159c4748a3f24ba3ae24bac29f1689235e6888ea691a71024638436786ce2a52443d23115e11d9e89982ae8e730a940f580c501c11bee984928e869f1bec4e0834f13611bee1b38a928d5f36b455f45fb84b20a922a8c28f2899143e6d68de913f914368718dcc89e7249c1524145885a0512265c15123f10d2e2a8873906960d8c4ef43d986ce2bc20a2c1450b120514a724151a2064394286850f0bd64f4a0a2c6fb0bf648fc0a8911326f61abc8b98d6d0f2210f40018ac9164a372c443820504322e446e784cb038e0ecc1ec8075028a20ac9f9897482a31bec2fd923f02a22d3456441519592235c0a88a088997274c3b391731ada1c0c259843d1a7a075436189df045a439400e8a0705163e2ca3384f31efe3e3c15984cb1afe27ba0a8c5fb247e1bec6e7867b00ea05440a68bcf164a26044698b9107661e249bb83e093d30f3c51048878f22372c8b98a03053e284a37dc8871572280c2a88a030df5234e6e5917311a5237e7a182410486387a469c79314060a745094887952a26fc1a6888714062a92443c35f157d1f4e3288aca88a31e4c2284739936e0d3454e46fb86c60d2c4f245fb8e0253943808589964a2b2491883651419154658989d306ae2a32228c791055d0bee17d8f88874b03dc16743a39d323e2413b905885434f1c57b4179a4620d944f4415f894625ca043c155008a326410785f311fe0a942d185a507aa0e8c043837f02be022c9d28d991a0a)) (q (ReplayFast.packedGroup 6 0x240242ac855173d24a6494910a9bc71d0439f81ce9bbf07f4034802a837737847078dfd037637da6e7c2791ba137062a4845487fb16841fe4cfd814203dc1c78cfc9a6f0a4c69b4b6d81420e3c9b583a4948703dc5214b1385ce4262531ce2905f2371a52aca551c2a44f2503c035255a281a527cb6d14c60ebc5274a43962650dc1644931959224c45e8493f948624fa6ded1f90536277ca2c40ab815637b26d6c5cd276d11ce2398edf08e23b62239c47508e6430a6d5d0971eb20be48634d8381c20314152497d84f2396247dc4c714422f0a2e8c5d111f509f6312827c8edf1dbc3a24101838e360c0f2897c8197074c08080ca971b077c5c64da39886131a53fd12d065e152a529c5e9083d26be4d78a5314fd360e0e389fc81b706e406d4d7f80ea162a6bbc46b1aed35f66be826d04f21dcc8014d7d8ee635ee73a826f1d2930c66188eb29aef11b475a4d7580763672597c3bb24290b261648b2e96332c64a754d63a4f22542602c9e9180930c66d4823f1cc9290e1df83c114852e0e6e08c3116c12b365668af294eb133c779455f9706146c4f9455d8abe299c53d855d14e9324e0f491e501b521661328c93013a21626a2c98d093e2ffa69ac7850f0229fa692d51729a932b62058e9090e3109c5a280068b8b21c42e2921c8ab32ccc59f85591671243e4878d24963f00a4656452181e214823c1c641163d14661ba8f7a86db0db428c429780c20a5a12dc78329910326064825a8533183414c47798aaa1182082c77902090876173821c8cff116433f4c9583963252692c6c51ac51d0e2b8874282b31e2c0ac4d23868e3492499c9331d6d347e6c882f09a3b15441b84d17a2f22632688c40d0fd524ce80d82691f491036206849884cf26545b0823d1fe1056e1b7815a82ff099c499817e9897072c0e98c4a99cf372c75c4be982de069a5a0c76307d1257e885852886e32d040d142cb97d2277a07dc2cd059603ec8c1429985325042133c26702fd0bee1b88b3285ef50f429442f185ee0bc417d895f1dd90bee17682eb1df90bde17d82f71f2e0be47754c0b816e302a178c2ef05d20bc479d42d985b240aa2afd4530abd338e205863f092533760b880a6819f125c5a280ce852f0a5c1154cd38b864f5a665c1ed12a532ee9be84548933032c24c43d18d6e04bc9ef42c987a20b223f5c02b01961faa2afc55f17ed32ce03180d2995f047448c8c5a995b33e463d4ca983da12da650c3030a95327662d8a0e819f125424980cf29ed322603283311a89320e27e91c692a3254479a4c7b839a07140d04a1ba41e049448d80f306890e4e196832f0726073c0a1498b92aa286c2508a2c92a325444c5849d132d31a6245842690bb217456940cb81963e7a62ec62d0c562a0a62dc19f033a050a628c3770a5d312e05389188727050c1c983a4987f1c543394c2983163b625eace7d045d278e06c8e4c89a3134470b44df97aa13a426f89e298430dfc608d10318e10e9e57983a7157d2f5685484e3099e42c25e6caa5137e2bbc55f812f1905240e481837e977738445f245fd8e2e17f22a3cb45045a35942f385eb039607342a385149763472411540fd81fa54825d2d0fb237505561bc815494d329dc4b084a114d1088611082cc973f49e487289de97270dcc043415f82be2ca25bfd47718b613225bed2b7165e22820afc15f16752dee6cf82471cb126ae1b589aa96db0eb41e28b7a96c342d427784d91e892d0e53580ad13190e560508394968318441c88ca10ad52ba600a80232776084a4a1cae912862cf257fcd1d1a2d2b362b38a3e95874d7c955917e9573261c0568a668dbf1b7c3708ee094b32ae45da83c514b12ae61dd83b914f50b6e8508bf685b30b6417982db1e310b6679d82d92075257601f80351b7d1c1604e87048a8725748bb44ff89fe150a52fc4d91d9d274e690928e869b149c684851484ab2a9454a834d137d001e00382550f22297c8a881c307d2072c5cd83d313a62e4c55c4ab58f222a66001868684ab095452f80070f2248fc5bf425594be274c1a4829f000e1e442638bab04a9101655a840493a716dc003879113a6195c319863508be17fa4e9c0071532274a55ac0290c6618d469349d394be274c3238dcb09622e9254cca23174e3b5a511c79100521a5c34e8a2293a7001c3c88b5b011a0a7c3238dcb174a2a6431b825513a52a669e88006952f102c209852695170e445b04a658a9615e234cc699147602b44b24a5f800e28d60148a5f27a101ae09d806a94332df48b7406b819e01aa4d9c09f08a925ae55a89b306b62a62003c0070a5e0512490c1d31241255e51e83c515c524fe51a8a9689632a2c56183b3152d0d3e49f8fcb13aa0d9450c41dd913e2e6c29440ed88f64d141e1839c800f077421380030d0e0a943b1800705362bfc44f89b0800f07741528281084e10b414680ed28d2191c662834f0b5e001a1a7cd230901001e5a189ef173e09e44e08ea3000e398a076c0ed0006521c0f88cc5069e16bc25847c797aa1f1a258c5b703e20d3c56994b316e20fbe13c89c0869f10b423d917f1456152c1c784b1028507761fc829f0f2a0fa45ad8bab03ba07040e1834317620fbc1a7817913610d5617082f91e2d0d3e9a1839d17562ec432b8633084e10b462c8a65069e114c671801b06aa13f42c1854e869f) (q (ReplayFast.packedGroup 6 0x2dd419b802712a62b4c4648d2c824b27a41a380df01ba1e0c2588125074a0b6454a478381be27a418b46af80064c242d286a18be6131a2b4c029054a27a40418081068e037c06e87db0aa619944e68b9b11da15a435085a50cda0afc2f9812505e22a522b4c2a50102000c2108be10e02282c4008429014a289449d82d302322dd42b488608d430d1c01482a50fb6020c04080df01ba273400192790d4217fc50580a508f634c2350c029054a020c04080df01ba1f6c4e6878313c21a8435749e18b76249c06448ed8d8a27ec6c686970d3a1084476484993d2037c06e80810106000c00c869f1092282c435802b01de0c624a9c9e119ee160a18bc317063e379c19b8a0112a521ae66c8704845b1da43b081d504590b263b0832f05911c3e32f8ca48b0f1c3c2c3886a9bd71e2c65e4dcd817a23f41b588109003008c009825710011dee277877a8b6b11d42da459f86020cac653407d848a167c0a5807c9aeb0bcc71d407da23a01f2644c46d01b2456a63ec6c513f5318e06c8e10940f013ca774115822a281a627d03b1d2e09e48274c47829a139463e4c3d8dfe021a115c22b172654e23eec0dd0fb930663ca838097af0fd48a18d74978300fc01d8e428357068c331924103550d561aa902f1e591a1628b868518e12dd60f58083010212da3b7c74b18b6435c3b74985870226120e3c1c707c129d63b091a294cb0e04a00837e946f11ac5ba49b5991235924c2c33f18e214a488949478e2e1d224a2c3fd0ba6313a499cbe717ae12844c2460d90020aa21eac26304ba16ac30683d503a121d620b92888e671bdc67546f19fa20dea2e7c76316b50e4e08e804884430e4c110416f89ca29d208dd4350ca2046c4be41378852051207ac003011503ce385923681e30f9401489b5079e03c407980f506f204dc0ce816f02e205d44a3805f0a5e1bac5e087710bb504de14e80f301ea0dcc9608311060626d401480f1128a13c41078183014e07bc1e780d505ca050c04781370a0233bc39985cf10ea24cc7278e531c921bc472249339cae20d43cd885b126639ac9698e60926708e48918ebc90eb03543ad46f1988e4b4a2e7c7330eb6547c43a84d91d9a08e4729413781e60f3c078802903de0b949d2829d01ea0de41078423081215d42638c43198a11eca55411b84ea50d207ac0f1136a0492079c9b5005203c40f788b681e3083c14e8029014e26d40f783cf00460074077811b01ea03cc06e89ff06fa04dc60c85231da9029e07880a70b9e435404645cf9cda03c637885cf00520c3414e831106060de405389b503de0f3c29489250242246407780f119fe05fc3a58acc8de30de48b58e7c8b9f0c3405383790b9e251c29745cfa2d615d2053c6f106f20c348b585750b9e0f3c4da86f1023628041bc830d005225142948501123214bc0ce829d06220c0c053878f003249dc2bb874518c637ac61e8c4a814f0a7400180a708f6029426340a794ca15e449980a71bd64d5a499c44b1a611e9e51b8aee8b9f173c3788303136a048407887a7126528de3c28af092672bcc70a8a3f075a2aca3d3c6f10b9e1c942be8ca1146d173e4da86f105a60dcc1bc8311053a0c347038029060607bc1e780d50a42359449281211232038c07780dd0b9e33fc6e88e4d1ec63dcc017804f0f4d173e1e781ef01ba33fc6e68ecb0b9e24ca765c0d529822302703cdf30a5207bc1e780d5211e3e742e78121141e03bc1158fe32982037470346f18de204dc08c8e7c826f26d4968910306fa04dc0924e7d841e15d2378c9b525a24e9c14e86f106fa27fc29446f1879e26d414e920f0a421e4c1bb86f11cfa083c2634e6d936a07bc1e7858e936b39b44da8ac89cdb3b2c1f28043053a011c009801103de0f3c76b914b1db2107c28184c7289a39b40d14ed98b5609842634ed7808610b24dac043053a011c4da8b4517853b5614e8b451daa39b47fc4ed587ca07bc1e7914b1a113b4e0f785030f553b3e462847b226e068a4dac04303de452c7658043008e3b4c76788fb17860a74023801300224af49b089b511b13b3e02180471d9d3b4e7658043008e14bc767c37711f53b2e02184269d931d144628cbc9d8f0ddc0434abb80062f8c1b4945486bb0d7455d89b906be2a3a254ce2f1c8209ac7154041808212a260cc6c318311a368709067099e41aa2f8c5f10d192f363ed8bcc959b2b345724c2f8116051218dc31b185d3b0e17392d69d830a2c549923c80cf14140334ebf8aee06a2065c1cd019508b6199822c9d770de42974ca380ca328a22ec45d212d3aae7d88c3104e23a3e05590169d03054c7f34e7d9a3a344a6c7c7611b1d39d6130825d0c224d2a736c61104c1163686e91810b1939a60f581a7023604745004e519c2a152c2bf44618b061184a5545fd8f1650942fe8c868f4f01e425287a69c6f148c3d54e1f8a5210442974e1d97220ee45304e1783d6461209fc5e5297d019e033813e9c2319446114dff8b7216342dc83ea96db0cb45b64bfb94da04f45b6cb6d02851b1e3638bfb0c422fe26e0c52928da14ba545c4011516068a532d27714c928065008c5a93c315f450285828e3b278438e4cffa82233fc2c646ab8e0236343554d2994da4a8c20f42c1858234a20e7c0a31b82073a587c0a1039e18445874df19e0e136c7f74de9a51e24062e8823d0486) (ReplayFast.packedGroup 6 0x20c07b833b136104d67518e631d3e235c75385df09c60fc207bc1350192037c04080f703ae125c46a8b410549075e20f85a10be61a3a07bc0830402020406e80df019227a407b802b026a11ec2db8421050a2e6c20481d718963fac18b82570d1e0a9491e830723262ea45ba846122250c5e4f480df01ba000c43d85a50cda17cc3808b6505ea2d3a0ebc2010286247c0eb8b9b14a60d0a0ebc87b25ba16b43388511083d04d606480df01ba020404181d7067643640eb82850192037c06e80810106035419b813520e60c5ca57413581ba037c19d80d5026a417c7ef906324321214253413581ba037c19d80d5062e04d219dc20125f202947f6413584ee04d219bc2011d463a6c63a8ea51cc6194407b88450056029474e43178402037c06e80d513d2084c63680f70b7a00ac04780a528ca11ec18b8ea31d363a947318a891d390c5e00180d5066e0c5c82e884d20c10cde82c8f2b03161d6a18bc65104f22cb2143c65112450a1696180df0102000c0eb930905162a4c9b0870514420fa48ff833706761d7c2d5942d129109f60fe80f7066e2ff401541d7819226c20dac2310b5a21ea09acf951c963e2c7c6865108cd03261a380c9175204d20bdd3cf0486335209ac0c9068e037c8c98285145e0a14518828706b20a144f28287026a0f141d780c901be0d940148285079e0374040808302f6247c4278143133e246c90786fe82f70a144f94135850e00a414280c9053a0d1c06f80dd0102020c0bd81b5026a12dc1d381d7234105ee1f4875f123e0e74427839b0bae23fc4ad413586b200a4064829d079e0d1c06f80dd0102020c001817b139626a44fa89e704a64a7c8758135103e28743fb843504fa285a0bdc77f01920a7431085f502f6271c4d0862d0caa226c452882313e105ee00080c9053a05ec4e441b586ca000c4e289db036a273a143c285137d06d6000817b8c421e1431683af0e1a05ec36b81b4850b0324142836f06b60c5c1438ab3109e2a9218bc0c9068e5404142836f15e60c5c142836f0efe00a4064829d01be02040418003147e2bbc5428be90aaa06f218bc28506de032414e83470006060ca8087a7159a2bbc54281bd15e50a1e142836f06cd0a1644383c9050a03241a380032a020a1c57a8af9075a18843c0831715cd0a1e1a380c92a0230e400180830102037406f834701920f3c14e8285079254040148357050e1e041d8802903be0d1c3108317153612c41c183cf026a1132258c6210f02060c93181bd240602c4583444d870610d460090eb16190a1e1c18b1118762dac1d6929f04a604d440f87f70ffa09f41438bf9086a30321e4c88707920d5c57843c98792032221acc09086904d601184b9026a2f2c49a876117a910d601587eb08862484455428581920a14578923106ae0f265b4884f17110a16064829d068e0204001828515ea2a1c520913315f21e040de855519950a160648081010648c41d383472a020d5c14e8003050a32a45ad8ccb0efa155461c83af12b631b48d08afd16d606f6316862103790a161c1800314fa29144d789ad1a6a094c3868621036a090c11e827b0ff60a121d3c0c9053a47fc2d085f306d72a4c263435186a20da41b78b7686a327dc1b589ec862f1c340ef81650ace215a0ebce6712b505ee3868785257e226445d86550dba1cd2064c0c91abd04961e4858681930d1c06f80dd0102000c01489e9054a03243c588ed0cea0d2493480190d7e0e9c4248a0b01ee1f1c16840c980520a94226828f02f604944f480830102037c06e800309620c5c06485a10b5a32b421886c11a3610844498cc5184a153423d80a5005614640778351086a18840eb43178106020406e80df005204940bd82a5089a12c44f4834725b6084c38085a50842148c68d92790aa6029418b4553868e00ac28c80ef04ce10d2064c0830102037406f8029024a05ec25889e9068e032401580ef01ee0c52064c0830102037c014812502f60a94226828f096227a41a380c922da1c04291886b0cca0afc6c389e0896300a41a388ff06921b1450d84b7076e256a226c17b024a0d1c0018a0b0bfe10a46f4417b80064c240bd91bd098d05ee014800326120a944f4834701be037404080830aa608a4015817b089a12c47e9444d810600a404080df01ba0d1c2a9802b0ad245b422686c5083e113409289e908461bcc305831788f62aea0bdc3470052000c98482a502f615a4041808101be03742a9802b024a27a438084210a4649e4357895319ba131418b80dd12a6155404780d5042616f455d8a050f06201c4308183000603543ad88c9174613643288ee091933ab41378e7e90c3060c3ad8a5f1dc5201e001836913e6289c5188a29145a47d41cf478397420da450f46af89022aea2b4c8ff098d05ee04180290102037c06e83470aa600ac1528003261253cc0bd412580520d1c06f80dd0102020c3ed81250aa600aa092c569054a02044f480df29e60e9c3ed800326120374092817b82f6009c1cb43a780520d1c3c588ed1a7a33041a44125800615a49848347024a10841d38700896304f44648d70824b000c2b49309024a0e9e21484c6824b020c04087db100e00a40118569068e1abc8c8812521e6084c2de85a3074e0a940478003261227a46bb84b1124a060c06a8ae50eb651e2258c08101be53cc06e80830632)))) (q (q (ReplayFast.packedGroup 6 0x4e941a085150042106c2d583c2868311e4603847a81ff047c19d86c30006020486683d3027a0d0420b88750cee03fc06f80dd0a790cee08f80810676105c40a83e1810214ba19dc08100062f448668a0900da0cec14e8233219a2b241b789d28677000c5e88a091722227c7e681e707c220ac3e08b51025e51d40ae411f823e02042488a0906762e42248c0811412047c1a3846706de2ea45e8446781022b2219dc3691591047e0408003023e2e440368a0903ce2f2440b91fd0f8220ac92d8bce823f000c04090cd023e08cc40b8527221108ce0f783cf010217cc6cc93a50b462a8a08fc081023e2c9414e83790a5a3b142ba8d9908322d3208fc0811412047c0858bc6823f020408f93a505a623fc06e829d067608cc37f8eeb1c6609741348f0c84670b4c0f783cf04650cee169833b01020a7416988ff01ba118440b8466823f0b4c0f783cf0102298416e80dd11fe047c5648205077e3bb2233c79305a607bc1e7800317523b1c5218cbf0dee2282230c52d1d8a15d20cdc1e7076a54d40cd42db85b62eea22ec63f11aa338c04544159eba11742308f5d08ce10546e484a71e163d6c11f842d0fa511867ad8f5d08d6145c2488dc909563c2c23084951df912ae02780350b92343c11f85df106a327c9a7914518d643bc32781e528624622249d3470f4a450a233cf5d08ce124c2488dc91eb63d7401a84ab0c8e3b047858c9f08ea390a255cf5b09223724122823f1dfa3c2c253cf5d092b3b04233c4671e29124e2308efc89233d7420a845d88ba3bf220acf5b1eba194447f8f5b1eba16fc2358e431782119c1fa8f15106e3b043ce8f0b082a08f413c90f88913000c21d848584c20a7c043446784e2390a230ce4304e63cea22ec2751e75113606c93c0886b177c2e24401a3f2277c9fd8dbc879317cc00343b1947229021d3c3a713862aa41ad8af8874f0e9c7d78a32874f0dbc1ac89ea873740e43969034867b489ca5c81d084b3467402183a7010a017c21d82e323720b9486a83f307920a9419e825907350cf686a83f307920abc86590dd229a098c0b99155067a152c9648a2b0cfe11fc1d843c9a4420f2413143f387e22d6c91687630c190fc615782a50c720a6a1cdc2630c220f241578c6f07350f262d985a322662d8c352439b80520e6a1d3c2e521ba4534021808103d634148c08481056e24ec19e83a707630ef434743a781024e9414e825d098d0b96014819d033e0e9c1d880810b4e4e944f482e487634c8444743a7800627a4447439b8b4616cc8e186a486cb08fc3f2918886af13ac177c03f120d0a16001898084af37640d0416f82de35e2115c235048637c20ffc16f05de0b5c2678f1a81ef124421140bf89260a6424a40a1847a090c7b240838b9a1a4a040c0f7010e07fc47f82d30106084c2de8301041e020414e822b086e028421080bf188603246bb8cd5128211b42358e41050a46cc3d040c98002092454e84ab019220d418b845d04e2403c7e4901b1ffe07d43308256862f3aa475b8eb31d1a33ec73c4249849220d441d87ff112e093c142826d1e2640a40c58d7c850b35ec7438e411dc60e14761424f84de09e47178e891af635f42778ec30cc23652124cced161239041378e2e81932c2454e40bf8006028423d842128ca34c446780a10842519423d80f7010e07fc47f837917260a7410180c900da000c05f8bf50f0a17d412740bf960a2f6c5ab821b04921fb405f424f8a2e093c3f888b126ca2d520ffc0f7010e0a742638c43119e0284210946508f60f3c06f80dd0102020c0018be31a620d945c98a9303fe0c5c5f2862714ce04241ab8239850a08e409a436581ee000c0508421010e0a742638c4328ca11ec69888cf079e037c06e80830cf20814001867917c62f942c7810b06af3bc47778efb109a38aa050c0f7010e0a7406f80810106108c5a280a117260ddc31788ff18e215d2050c0f7010e0d5c1bc842307ca0a741e780df01ba0204041800306ca10dc107821306022dd42d1839b07e62d3462181ff19ea0984050847b2146152c6a880231ca215742ed90b909be0bd21cdc0f7010e0d5c1bc8c7101ee021c04183650426168c107843706ae0de421183fb00520a741e780df01ba0204204839b085e45a40a18feb184e3604572848916162d7c60e88510436454a1cdc0f7010e0d5c1bc847b119e52aa1b3c1df11090d9607b808706ae0de4211829d079e032406f80dd0102020c00184c704a2310c0ff847b119e10245818ad317e62fd45f1862d0b522d521abc0f7010e0a7421183cf01be03740408083000623fc19d8b750aea131c62181ff08f6233c204867917c634c45f282050b26291c77d82791c550cee0438337879e037c06e8232862f0f3c0788dfe84431004110428591ee1a2a09ac13504ee09d473241ff80524224435891f0f8e344a09acfe704e639c207bc0d50106020406e80df01920a142db81ff01ee3a2c7518ea50ca2398c09c8e4b03f607e463a88ff08520b4c09a8ea70842198474d88451d3a095c71980ef1d0626c212bc5c3161213bc3ec883b0c321e7a0ffc0c9136207fc06489e90b6e03dc06f80dd0102020c34788ff08520c64077802b011e032434788ff01ee10a418c8083042616f44f480df01ba035401d83f5107e1ebc05981830c4d075e328874c81ef032406f80dd0102) (ReplayFast.packedGroup 6 0x1d45634553a072062c74a454782ca065c63c8eb30f9214562ec92be831b06340c7803f1d6e3ad46b98e8c89d313a40c7818d1d6513a66149090891334cc655447983da0682233cbeb116a4fa202ad0791d6a34fc81c8d4300a90f862e680e90cc24d02064c479010e0de41f0846708f2353402282130b462e4c8de8301061e0c34169808708760f94274848911de233c06444e99ac60aa2064c737019111e604384b9008a084c2d184e908f2108c04544e9810e0de45a6947509b3108c25cc04500be558c23fc0810109119e2338081008a084c2d1830f06020c340fd808708760b8c25c855104c634442a58c3d1aa228ac2be847e89730204022808500be11641878737172646f4180830d05a60322233c459008a084c2d1830f0e6e2e4c8de8301061a0b4c044805f010e022c23c80c888cb062c1e28da51b6e13bc3308248870b0e143bd91b31d8509266d6892e800b0c3c1868415000a0c04790866104920de40438dc706ea1b4c16984670df2390415282811b8e3d6479c91e701b20abc99191f71c2e3c2462b8a54856b170425c4249800a0c34720830f082a3d642e0813b1b8e0c0412482b515263c242ef823f08ca2f5c66788350c8e43bc97e82a888cb11641cb8464856b0c340028f3904da3c4a124c30d02760014720830f082a3d642e08dc71e720c047908ced08da20d415a832106fe0f8c14e855304910ad63ff90ef23120ad47848ec11e25130e1f1914b009512e639884e90ab904ee18680051e7204ec789826d1c8104ee002830d09722e4c8de8f091a9a3cf4187873706020fd479f92190f3604ec72044b9800a0c3c186841506020b4c7a78f211eb2198436d8d391c1200ec72044679a7253c2231c5c70d26473c45e43f5a2fe310c2a58d0c872f4d7c2a5917e800b0c340028f37061a001418784150b8e38d401d847507ea0c3400282d3061e10541cb83011e3207e433084631b7e3b0478085df0b8e20d441d887d112e181430c80831e62358426c8c431a9a3ccc93c8b471ebd118e7608f010bbe171c01a823f08ce38d405785470c42327a002c279061e0c3420a8301000a19847184005861a09e41808e31072e3b04187830d082a1cbc13c85c705a607e4002803509861454716823f1c4612e41408c4308c5157634991cf1171130e18682791c7d001613c8005061a38fa002c3971d820c3c18684150e5e09e418082d303f6367471680450be6177c2d185a5000a006c20b843a800b27a4131854b000a2bfc9f084c3099224643ee82e2800b07e42e386931146229c43e8601107a186c002916e8a8f00d428a8c48872f0c341cb451990aa0aa228ac5c70c46185c6878835107621f444b85f088cf013c11f80351846188c9a74397953a09bc13c8e2e8157371c6fd87731c51012e02580b5023e02ac1cb837718a20f3ea3a8236872f012c08f88fb016902ae1f2829d03de0f3c0558a210a8e149c40b88d881570a745a2837718a235042ba404b853a0f3c0f783e50a3202ac025837318be0c0416984370e6e083c22c847b0466310c07080c9018603044628d088097083c21b821111fe43cc1be85a10b4a47dc00a804b252614bc7c38bc68157083c21b851908b202d414e81ef079e0de41bb821111fe43cc697923d0e6e16842d291f7002a012c16680ab01910d9e0ed8d9884a70cc46b240b5959207bc14e851501020f9400183cf01c2030c06080b50422109c2d0841f1aaa3b3c69840b583de020407080c1016a47dc0538e17053a14542a9837906e60c041cb825306ce2a1451f8ab321d62bca1b3c29d07ca145421b800100061d1475884670e0e2c5446288cf155a2b544dc8ad714762a7c0b28c5d0ca60d9a2a9d23d01c247dc18080c11a251456263829d1a42145229ecc7b1bfd119e233802903de14f40098023116d14f61f28eb11aa21d1414e8b15119e23145408aad2a562452129c0030a7a094c57184c7086e2d2c69842538a7a0a7454183cd00062b7c62e89bb068e1e04000825307820ebc5488aaf06f20dcc93e91eb15c22a8438382b10eb9094e0018adf0c4214f414e8a83014e406412986ff155d14f614e8a83079a000c56f8c5d1376029c51e853d12ae2b8c00086210f02406479c8253020e2abc548937d06f20dcc56d8ae11542158438586b7225d14f614e8a831376029c2a9855d20323ce412981070a7915760018adf014e0f940f786230c422b3c57184c71d7e08cc21b847b01c2027c7644553875a0efc29ecaaf152235441828dc285bb0b7459245198006433228ac0031a610ed66cf8dcf1bb502ae0558515076a403474745159b563ec411f8a628157325c1da900d01563f3a1dac26f04e230c2144c62d05110bfe08383b505fd14463f085d0804b00944f0440d8eea328a00fc01f08190d86040836085931dc41644137886e04da030c06117d913fe040943889bf0b4c5be434da6a60d32267c8e71d0904162f28104897316fc2cb44b789fe35ba206c011081912c61b193548957432445744a7974a0ffa24ac70504c112464238c1a88f3020414e93b4882f020404443d39d22047a1a0d50105490cee1ae85af1a960ef20dec781037904ee41a8cec823f020400190cd0042021c14e823301ff368c23d402181fe047c19d808113d2008409d8d991752463c34740218676047c0018081219a1f7436180810b4e)) (q (ReplayFast.packedGroup 6 0x13bc349411581ca00f400287ff1d861cbc1d687b881cb003401e80c9000a0c3c7148e0d01ca37d48ea87b910661cc43da87b71c4a216c41d910729f64d7c0478531036e3862072c30f019238a4002803d070a3832055c03f09de0922047c53b26bd00f6180830f189e032400282d3011e02ac2e3803d2092039481b403d89de00fc2e383f71076225c08a839b00790456277803f0b8e0fdc41d889703ad039623881148157413481c8dfb20961704018818f0292410c23480aa813350942b6408f811e0c041878c4f000a13bc0068099177211b474a409988d62ee2047c301061e313c00284ef0e6e00fc00682d30ef620d441f883b10b61eec44b8099011d00f6328803c813303aca7681b10b024412047c00506020c3c627877b106a1e6c0648427085a13bc006808f209a37ec8218117013240fc39d845b1fae08fc5684099898a008c434408f800a0c041878c4f019210b421384ef007e0034186808f206e37dc818846b0ca213f40c38be71faa320caa68528811f1dec41d889709de00fc169872f1eee1b4c23582d30e5e020c32c859d143209bc323808f0ca24102047c4fd05ea464480080f905822ba2006c34705a60c040028459011e0c3c39b800d01920264072803f0e5e13bc584883b112e020c2ce8a1904f2194474941158e5e13bc584883b10ee063c2b740e586020d1c16980050192023c1878737001a02646fb8459206e00fc32881871faa3b0405dcfff04e23a3204cc459161220ec44b883f0f7620d441b800109de19840418727259a1dfc3ff87770d6e166c097877303be3b0c0b28561009a382c96f80bb02ba0e343de851525e901363b9859b03be1ffc76181650eee198407481f909de00fc46580bb071a181c43e804d08ce1764442404d809a02643cc40bb8d6e0f2c09780e903f200fc40e88211036203c45681bf112a35249f480bb0bb2192430182830c61003622c830f0e6e0014584883b112e20d43ff808f09de00fc0648301061a0b4c0068d43207234fc706900901d21dcc3308ec3259a077c0a080830efe0634071c1652572480c83288c3094a01340df400d88b200341878737000a2c2441d8897107e1eec41a87ff011e032418082d30ac241346fd855308b22c2441d8897107e1eec41a87ff0ac21e6c277803f1956311c88280e3208e410c055904b01ca0454a5d86d30a52045e27884fd080e40f208ac6590cfa33848c8852314dd03962ae865919c213242b88a70815713bc65580e30e620ad427685310cb2132204ac7ff1d85023e1878737000a0c0462780e908b20b4c047818d06ad023e187808f1dba431413c9094811f0c3c002808f08b2039401880950155044e3288271030e045204ac2d3061e00141808c4f03f203a4047873708b20034584883f01ca00c4064830d08f610b421380e7031632ac08784db012a09e46cb90b720522d1c29d84fd091a135c339923322fd039e584883b112e20d43ff80311dc619440c38e731d82093a072c2072131023e18780c91c1e01e6714805584f236da006c05508b203240028301061e0b4c1a3803f0e6e023c2779107107e20ec3dd88971066000400690371bf2413468a8c470e5e1a4c2ca803d0cba196c3c286e90c9612d2006c301000a023c02a8459220e20fc3dd8833000213bc169803f022e039c0728113220a20ec44b88350f360c3c39b80c9001a37ec68c9043188e051c82380791fae4c2c81e840726a2121c3d18863253a13e432d8690801b0034002808f08b2441c41c88911076225c277830f0e6e0b4c39786930b3a1944192400d800a023c02a8459220e20fc3dd883305a600fc8828835061e1cdc0648301061a37dc81c90310ca2311c0c3903319220034760930b062d023e1878005007e1164064808f2132383c055d09b0ca2061c7f48ec1203609c475b408f800a0c041878c4f01d200fc169805508b21cdc0648b09106a1e6c7fe84db06ae07e41868209057202ac6cb84891a7242dcab2909f00a24ba420393510f32429c2788483011e14ec2958b1d08ad0ae622c830f0e6e08240028b091076225c41a87ff007e0324180830f061a09e41278db71d8219440c38e7284130c3c103d0c704f23b8202ac0c9000a0c04187830d05a60d1c02a40799a1e20fc3d6883521de177c11f804f1b0a462466992af181601e20c3c23f193d015601f873708b211ec0c68209161220d441f883b0ffe1eec44b818700aa062c1038c4f1dc603a432883c5146e16741d682b8840f00fc27783e10aa6075e328872f007b00f451b405588b21cdc584883b112e20d43ff80551d6a3adc74684ef0b363b0c33092cd03be0e0c04186d50db245fc2a392f51cf1015601f80d900aa426c32882711846045680d8ec11fd1015606c8459161220ec44b883510b613bc08a814d03ae154c02a908d259a1b4c29584f109fa4b4c84241d781b2075a0c3c465040e36a47078e0d1bee1b6c0c3827109de19842cd87771d86020c097815d24da485a232c03f08c908265d78737228620d441f883b0ffe1eec44b820903163a4c770856189de0f82104d099206e425c759820909de198407487771d8609c435b80831196485c394933c821f1eec3d7810f001e01bc059400d800a13bc22c9107107e1eec169803f022e003441981130f5e032418080b30b0e09e42b08df68b0f03241808dfb0ac3) (q (ReplayFast.packedGroup 6 0x8d41218e6e87873f0411e8f6e8633396411e8e4482f705ec2db4055896e022c210843b05c6021c02a8373000a0f941f184c70aa202fc32b82a9051a1314462884102860f0c09d85070631131625b808b00aa0014263808707ca10ec2a88657084202fc4a844b7810e01540408eba80ab021c02a829d0102012c9d280c7248e15a202ac08707ca022c210805524f22eac154436793d20d9a129c9e904a512d64f4887a836b27a40da44b393d2189a13ec9e904f90cf64f4833c895727a44a241ab93d206aa24fc9e90fb912564f48ece891b27a42c6448993d214f2243c9e91cd111c64f485fc88d327a45b6422193d20882233c9e917f50c6e4f4831a88cb27a467e446393d22a2a22dc9e91a6d10364f48d1c86e327a41b8440793d221621fbc9e9195d0f864f484d0875727a464e43a593d2316a1cdc9e909bd0e364f484b6871327a455b434d93d20d321c3c9e916b10e164f486d086cb27a46b7435793d20e921a0c9e9154d0cde4f48fac866b27a4803432993d2182a192c9e919150c764f48d3c863327a42f7431793d23b42187c9e91a110c364f48cda860327a466b42f593d23592032c9e900c900de4f4803685df27a433342e193d2198a160c9e90b210ad64f4856a852b27a4269428793d212ca0edc9e9196d07664f481da83a327a40ec41a393d20742077c9e901dd050e4f481a2827727a40a1405593d2021c1f1813b00aa0ad414a8286856b27a404383e30276076c21d80d3050f050c14383772a0d0a1e4f482e30116021c1f182e106f901564f48055010e0f8c09d81a107ca10ec15a82e3050e10344da81a3052223140a18c45066232542f7428793d2021c1f1813b0cde011426389e9010e0f8c09d866f008a0f9402a843b01160ad417182c1028608841438ec705c3148c2f7428793d233141f2865706fa0cd414388c503450b06146944e850f27a453689331ade23441439241275d0a1e49988d10e7e1a9a09dc43b010e0f9414383c308f6168c309813b098d0ae61499530856b1204143c95123ce195ca26856880ab021c02a83371b21015604383790a5e27a4181808706f200140218cef07ca020421d8055039a1484294919d09021f548f6895123ce39d4263428389561c740a584e084df4c3c00283e884d70eac03d424f87d21bdc3a5424983ce200a10ec2df05c21052104d0cd00064baa0fcc1df27ed075e4f481cd051a33fa0dbcdd51c4106c61f18380832f0efc083807a831f1a6c35185ba831b19ec6a8418b830602340c489370d4e10520c4c183031228443d489d48313041c0848b26830f27a427e88da82af138c272841482930c740028318827700148cf4139a4f20a9205fd279188602fa089ca5715a501ee79c807b1c6a09c47878ec11e7238d413b8eec80f73cdc71a8f390ca23c042ef8113027201ec6df8ccf047a3c9409d88fe82733c0479c8eed1e6e11ac09c407b80f63bb479c8e3504e23c3c7608f011e6e3ce42e48e3508ea450c41b879d106a43bc03d8eed047e177c475918922f63c9419086d3000a0df209cc651027101ee79c82771c6900ce0ab8187010236fc776803301aa3ce479b865100f639547808f2f04d605220c3c157010236fc06a8f391c6a09c47878ec11e02013c2da823f1e6d055e0018f391e6e19445de80031e72194406a8e35153a11ec01d8c43208a0a2c2418acb1e02047c11f8dbe8293214c787411586820aa2089c46d1c69043e08781131f4a09dc84d411384e609e47e2410f9cba4d7477140e781ce40a41368ee281d327a424a40db83c206643e687cf0f821ec406d815681cb177c1b240e3970612445f240c99bc64d62055cbef1326127c601409585862d3c01d80d5127a0a1c82284830041023e5a28d4e81071e448f3400d809e386c36d800c80ab021c1f1866e807b001447f400da3160392002c03d001a03240028055061e0b4c39b8083011e062c07484ef1ff9023e330803101d23b7c27782b51ffa0fdc0558189106a1cac901809481070324006803d01060012006c0c9000a015401e80e903f2003418782d301c6431c771818b0e6e043c7fe8c8f09b6431485b808f04da40a2087cee30062429c8da8097021e20fc68740e784de09e474440e38192001402a8301061e0c344a085c904f2039c77040c981920c3c84d846b01920c3c75b830f0192015484c909b000a00c408940c985a6001401e805501c60322072c23f0fbd038e277804c8193032402a803d000a0b4c43c84ef1a7e350c2e68661006203a46bb91071c760bbc41a8147028252ec12487ff0efe038c76140c99d6a0014277803d000a0154169804d8002171c330803104921deca5d87290e4e20d441f88370f76013202ac005007a032418782d3068e039402a8e0f18aa314c2e6811504a236a408bc4ef007e1984074847508c622f471d82ef0e521c9c41a883b03be06143ff88970eee3b0c966812f242e1adc40e88211036203c0df889506520244301821c822b032402a80e5061e383c002803f05a600f4330913909de17346298c5501d207e41a38ded0c0e04548838e3b05de20d441d81df0ffe21f444b87771d861a4c0978389070e1ca408b8271032d045e35d87cd0f92203c44085e10651045623580e481070b4c330872f09de4cac041405581ca0324187805501ca00f400282d30cc2171c39781151146) (ReplayFast.packedGroup 6 0x45c336819f0356437c914819d0d46168c08b81b1065a47341f541ab82e648a40ce86a3022e19b40cf86ff14c9067e8998985055e0a94145800717360b8c166419d822e19b467586a922660c240ce82bb113e1a3a0cec1170cda06743c6819f0d520c2410088f50e7e050c67581ab03ae0b443c6873f02861b3c89a81170d0a14a42ba41d7802a0074042800683570ce42f58231003a0ad20cfc947127606a20cec11719d61d9a0a8c02911e9005e1408017124d0466147943e822f1a5c34e869f0f1600a408b87172452046437b86ed0356101449385510552483c0f584888233045c93b869f24521c5c08c90df241e15446a34119822e1a5c0b9871700521a7423c931302320c3449388f50555046608b817308f248a4014869d1b1a17ec6ad41178232045c34e8697226600a41f64119833a045c34f8697226604642dc8c7b03d60d5c0a292c702a21a3a0cec1170f161a7c34e8697226604640d4873f005213cc0d54119a29a0464014869d0d3e483c1ea84c6823324ec34f86c3244e1b140ce819f26020b040e981d7098d045e34f869d0422045c37b8574822f1e2c89a80290d3a1a7c08b8b7303e61cfc48e83190676021c1bd822902321bdc014869d0d3e084426b8fdd1bae53ac266827904ea394a19dc71303da084494284c6863307cc38981170d3a1a7c15281ed0c3e101c10884c683e7045c01486970d3a1a7c1868cb9124e23d4152878b0c3e284c08c8211055250fc19d804a822f1bdc377878b226a00a434b869d0d3e500c08b837b21ca0c643b58cb9124e23d4a0c85e503e6084415480b5067702047fc43198dee1a5c3c591350dde500c34f869d0052045c1bd814303463774209804b06321a7434f821116de131a18cc29f2575045ea01813d11ba440c4939477028631fc1a240018002045a17fc00124c10b5e000888284f700043d141bf800206fa128c0010fad092e34d86a3129907ce19b815880cb01941184185974e0c720bdc221114105461a484bd067d00861a3818502a2008414e817b010207ac0f9808900be07643ea9465041107ce04093a50086011437f825d1bd105ee040808f041100860a8829d030a05ec1a3818502a207cc14e8081274a03740109247120107ce11984b90b9e100a0bdc081274a47fc04781f282a309440a88d25030a02040f5834702f6366425c836700b61f548a891ae82f70d1c1288151078605ec19d914f049509460a8818501020d1c02e8d9902f62e3a125c003173105466af8185068e020469286c50fc6010c874802908f6143c04086c50fc6011402180110b4e03740f58d4b23ae361c12594f3063e2dfc6f7815122320b820a8c08102a247e41e9424b8b7245420c2c18503ff2bdca8d8279177d06160c281eb1b060a748fb82f483e716ac3a741e7890e11e20c2c1eb0e72038406180c1068e0a740c28dcb26c214320c2d489068e05140c2915106861d843668ed32676109c2c44185968a34bc213948f0a5d054e0a98fd882db13547a340738e3a05bc0ff82d7125a3c72019ca1f098229aa00ccae509a2005c5e3808109b61e2400c8b0b143e307c1b4925b077618844158829105a1f04404880f0fea22740198bff0c5652441ed8c1d00e6303c291842c80e7031427f8a6b143e0da40f3808107ae04c403987630c8218f4125890f16be355c9508517047e47f2039c4f1183e0eec04093f5018a0a6c128827b04063f72019ca1f06d2496c4158863010250f493c84970c86303c1fd842f27f200cc5e28a6a8067287c1b4925b1052229441788250fa2307c31083bb03ce060c29c8c1512262eec5f285831c4a48548fd923900e61c247044019800205b4019878b09a22f1c26d878901020f1c0c28b0b143e29ac60780c506d2496c1dc81311056209c4148809101e1fd412580191a962d7c95086bd04320a6c12881f30d922f920f9c1f317fe18ac44087071919092e50f836907ae2ccc10282ff1a0e19ec28b86f1028907ce93c849710aa102c220871702b10616019801709a22f1c04083d70a461b0c60984d7161505b60f584d1178e02041eb8d82806713445e3808107ae1ce426883d70b96000c5e384db03ce2974416889d105622b4392808102da30742fa818503e6145c0a2837f2a7e287c5358bff077212743a58517028a364c019814d1c1507ce268800309b61c941eb85cb03ce297441588ad105a227460e85f50fde1e2499a8d8926ca29ac3ac86b10d66195430e8617143e07cc43f887d0fce228c34982051a0245f412541f383e607d412541858bea0f5c2e581e70f12277429493351b1205143ac86b50d621acc1c0865512720b4c30e86171b8905b626883d7178e136c04091f7054a30742aa83d70b96000c0f38a5d104e20644178825105622b404084df09e250f450f849117ca138453585710772061428b8145182a308453284ad02da2e020c2c5f50f124cd46c4936511c60f7460a875516be2ccc0c285372802217c18c8b8089bf17d426f44e18aaa1e24001849117ca29ac2b883b9246a059c60a44df93ba362435a8c0e89b7000c60d41e783ce287a26bc6970d3a249c34f923f028a1bbc186837b03461c5c1148b1889a7050c38a832489a32e8414e8b0a898b031c04080e0896f04d4722438b895209c413b8ee6863305941c542c386320b0a1e1c3c3046a090c7fd43198632))))) (q (q (q (ReplayFast.packedGroup 6 0xadc2408c2b126e043a234c5050a5103e607c80811b210dc61f283e306e20a341b9846887c31e542b242e78bfe544c1f0400185ce00022cbc68f0dc212a2120c2410fd10d7e4eb8fa7137a0d7c55e45958086283c04443a987523ae22c9c01b002602222c8ca3100ea266a2c6d4470212042c52444b5800a0e02247d2ef07d9032e0658e908753262c1b7927a86cf0dcc25a42b3855e05960b283a9161505961598a6b06ce263460d8591183e128c5f283790f2606b460a9205087e2f1c0b28b8107d2123c0e184be82cb0f140b2870d0b191646140836706f223a21d4c2b3168629ac1b3898d1836164460f81ad0c4230541d484a123de2ffa2c8c37919850ea616d85831db50d9e159808d143e29ac0cb8b328567164c4b385931836523c4b882050f262d8c30f82b313220f0431085911f4601b41b342b392ee25c408b934d169611c44bd8be507520acc31190388b27523c5998a1f0f26306c5728075040a164c08b9133269a2d2c5c08be50752188c2c84593a91e2ccc60d8a1f15ca081403a8c1f0c420f045b185919c1a00f47d1458f8c5a52d22c6d15d1319162629391128b0f1c548af43199c9a0c64759458587421c5c1db458180960a9406280872871146632591708327045c3c5819322660ddc04c851883270abc0c992550411146695d85090aee1d9428c44fb8d72178c27d456f800a09ca2b5d43d054915a6054890a8963125c15240e78962039c75b426da00609b474a45658aa2195a2b1c3c114f512c60738b5c85ff268c4d5899c858f04bc17f4193822e2d2a083c075077e12c4083819284cb16cc1638264889b11b422643958c220e52150c2230e3a05bc11582a08ac33a9c13c905a8aaf1d8c5c24553971623c41db41bd95de2bcc54281bd156513b6040949684832dec12182411b650f461ad83d086ab008c00981ef010222da16cc35505b10b6e27682da882b105436e8e2702963d6220ac415029638a220ccdb71dc23a9c59a8e7281b701d406d439991fe34bc003436d8aaa11642c2841906da1e3c0f69227121a069c0b883410ef10db65728585083215542ab8aed0e2a05d4679839903d60a94062813b06da045c3a3436d937e2afc578916b06da2bac280813d0aa515761f280868a7345249338538816b07bc05a42d7915a0b5a2a9c89f06fe444a2a3d1671b6211d4712453d843a0b9c03d42df85be40dc17c8c4e85bf0b7c5894537a522348c889453188d6327a295c95f18bd1486640856c8a3f3f6482b8dfd005e41621d5c3ab1269143e62c856c88ff11fca5342ab8f1e0aaa1eac51b07a9094e0e5825286ab0bb41aa41cf8652073a278c5a10a1d03e6275808680ff03e403f419f800a13c204ec09d033d11960e68464803f007400f4155800a0552078d14d0622023499b86f70a5235549e480f1033a0df409e83450f1e44d49649289099f214c263439b9fa20e6a255c84f099d07ee0fd84aa8a2b0f5c52e43c3878624f20cdc35f0335121e24393128a1f16b4656446583821192286c99516c2090c7db450b8bfe4f4211ac3ed046a090c11e8ee4846b3be411a8f0689d7012c04544d589d63d4c26a8f4489d713ac85744b5896a052203fc50b1ab201fa029c05311f5131605780b112c502d602584c50169141e14782630e26050a1ccc399055d07660ec8088886b10d4533418994ce02340c444ffa47e1d2a26dc78f1aa248ec3a24435811a136a0c4c18907d90ed60d48a66863310d4732427386320ed413b82731c1913ce88984e507d912762e1849c89e301140a244ed8aca384c5dd44e39ef211ea270c0291d21137e02580868807100c08f44db831201ea26bd4f70cad028e95a80a30275134660b83411366336409d44cd8a460e0220dc41b0a46107a261c6c519d108566a28be4809b0b9c0264053a47a0854755404b8096001447f84c28097131c14e804b1886031c02993a5098513065348109131512f602a895a80b3016404444a98d160a9e23f82a71f8111fe13a897c811311fc0444417808a469402e8416832306a40c88a66893b318492b91748937008c40082ce85970b2c1458b9e85db0bb41758414805f00bc2df8c628717023403d4269871612a477d82691e2505ee169817b05e112461f2879688332bcc2b18ae4881b3efc1c0440b9a2e147c93d440788f6233c53343ed9e5638cc13c8f24810b011420c808487bb0b4c04688a087b734943ed43d3868e0f4c08b8cc3226631f41a443d5826250121e9c3472266357a1ddc73f0e82050a1d5c0110036256467443998f1a44d20c9c7bf0f861f2c3d8819286d318845974367994e3ec2024c08d009108fe03685170859003611f800c8677178ca42405980b2016c1d5432b8dfa2e9c3628a12863336d46cf82751b510b460a1871906810aae38b8399051e050a100c69d0d2e249c6a341f3a8ee3daa0ebc49b055103ee1828469164103a60eb83e3060a1e3c33680e903e6012c0408733085903a60eb83e3053a03ec1968305247e168c07484c683e708044a680c7044103ee182866d264a03ec1be833701d1075e1828381060a19b434e86ef0f1608040eb832b054a005c062843d05361c5ca2d83d483af0b3407d8023081907560ea822e833f0a3412e419d8cda06742d186a30ba6067c167802304c6131a0d8c517182106ae28b953f28e9067e914819d0d46) (ReplayFast.packedGroup 6 0x132c0268f931b1a017c044804309722b241e18095112608d40a7828480ef013c25c80810b6e33549e7805184862b22027c4030102552c0268d6d0bfe0ae429384291736047c31d863f22da0d2c04a8ac8809b0204026804f00ee047c14e808f1736000c0288931169d01de25c8557080501464db8b531419013e026811f01023b142968593018e0a749238b4c809b047c152927909720204304808100062b2437d8094807f045c0464031853a00c201dd31f231100c65ca804a801709cc00482770b7e278c3a64009a12e11fc84b800b20ae00ec01880451d6600241fc8271202e0214041829f07550026018803b011600c426c803b055200c4210846b007649e4157803b05c601140059057075210a45b1909902420022018c00b20ae04a480b8ec11c1617247f28bbf089a3aca005ceb3041e002c21b90988017425c237800980f600fc2548009210613bc33d800b00620b7a005ce0b0b9a013482b80510296002c2128eb2809b12a470584ef00763acc00280d912e100fe01f9057007a12a201fc4a900f63acc0049083212e11d473d903709de00c60188103090213a41da403197ca319c23d40098012382c84b846b006200f482b40318b9a002470591071076225c41f87bb106a43bc01f804509ba03ac32f803b05e635d448b88430e1e422c1ad84171fca46ec65890768013002426e8eb3212e11d45f24009806213740758459220e20d4877805120ae001484b804f029a051c0a08eb3001201d4037804d094a40dc80b859f247a08447f290f30502169400a92a9043d002682b9097000a1164883883510b612ec41f87af0f7643bc01d8d3b00ee20cc13880b3206e405c0048093012e02442cf881320fe09ec7f28c4310c60a0427d822480ef060c4a7404f81d6014482b9107106a20fc3d687bb0062137433d8e3b02220b7c2cf8fe503ea013c3cc807701523aca028c14b1ae900ee01d80511c16020426f8eb320ae11b450a8ac51f7a0dbc5d48bf480a3425c23f803b08d6285475985c908d601b406a8d3b04e2405c7608fe527822efc82b8005086e083c8798211247a426403d80130b460a741478001029a098c09c83808077035422c80511fca11ec01d8e0b006a013c8ad8fa1212e455ca778905106a2efc3ff9057000a3acc1389017014a45fc6218551086e083c1c1829d213201ec1c08ec3029a04e681b908b07220c0201dc68b0102425c759803b09be415c0288fe5008a12e42c9907722ae20d43cd83ff090608cc1a7405188f60144040813880a3425c0288e0b082e144209cc4270272425a028c06d00a204e642985f8825309c475940519c1600d48ab883521de1e6c06a907700a253bc0948fe529d62efc90c905720fe0014025837b1d660c84138833b202e0a0462141299d6611ec13887e1202d040608081c7122204a4916833e825348b40809113038e03d426c891128860bec1d9916b040a3e22080d22d01ea108409c81c7156a0cfc0808003038e23fc21d8419251d0406001810107a2133c12d882b0f822ad40e388ff07f2145c036833f0b6e2854124815d02524a3c5aa834305160a92267cab5038e138c19f85b7099e2fda271c1c709c62cfc55a84e3038e23fc00186a71a3d138e9a1851287a34d0c00188fd07a2144c5da43d1800623f455a8517038e01b43928bb30c8a34ac27183d08a2715dc63744e381ea10842718480838f071c916859d0b522e6c51a889e838f144c2ce85a9173603d4916800300da16dc34785f30b460a9421d8a99287a1df43a788fd142a071c41587c104922d521e8c10113fa2ecc1e88b488a27000c01485a90a2e10ec2ce8b9b245a28d444f85ad0112246402f85128b5b011434745a9946a31c429480f5084612e42ba459d9526105c263451387f2144a2cdcf111c7e09c47ac40a1814217742fb45659ee24f4228ec5d10c8e327c46044e59756082224ec5d111b2230413484e50939133e3c68a9887570cfc44f843b07550ec60028c1885ff0bfc52d83b083f749040fd405980860162129c253161e04ea234cf8717c9118e3808c1c883321043a74195a35608740ca415782ae3d221a7d18f09861822181c2dd00f50ade1968b20848b02341f680338b1a00ca0f3c6dd15e107363108af282ff118c0a440d19cb6091476f40a78a3a28c2031ccef01a207ac6c180d119de0a745a282b7039a074c03180c703ce4c3c0bf8bc3014d05fe67791331b9643d40bf85290d4e250c5cd8941083205e47cb8e0519123f820bfc79319e2106c5bc86fc81a333bc06882af0606001c87282a510a60d3c23483a5099e020c2948dc1221610246368565090205fc6e690d3042915960ce830b0d4d133e041852e88d30a4400340d1860648b415b8303005233bc154829101a233e49878ce68607083c0788303056e11a4154828d098d11a61f2829f08d2523c9078bab196511a6014852909fa2a342ea8657289e4e9c4a54303841e0a9415784690606020c267890288d3020c1c0434f99de52241578505000e471c6779489055e553423442b783da00a42b2879307ca11a409d83a502e20adc70f8c2a856f4c3c15b8481069e1a3a2b2ccef03da0384077826f0aca523c2cd8377241e019c1f583a5090216741f084c68b3b0aa442a89508b372d8c2b2c1ed04de2d6c0f6802901e211a43b7813b074a05c429785290822)) (q (ReplayFast.packedGroup 6 0x23c04980b1003200c621b84c6803303a43c580c10126023c02180211d62321c38880c5041e43cc6978031002a0a041d084c923560062074c0930182010c01080d580620e02060c08f012602c40218021000603040f7829d07ca452c06a8335002a43cc26340d58086024c04780b1018207bc07080c3229600840259489018a084403e842d0b4234a420d837c818b024c04780b1098d03060108003054a0e0450580c50e7a1dac32081588163010ca4480210006027408c80e103de0a94984837b081a1da43af8711068a126c2834093801a0082047c04323ee008438b808f1aa2321c532408f808647dc01080e91c2901f60218427006901de0018a4b071500d601a802100963874010800d01b100d62c08020801b001400640218126023c01089bf006a28fc0ef800315de010c06a9509157e1e248ca882f0fa2030456980b106da188c03b8ea51dbe01f40cc40c1a7aa008401a8a3f00062bbc55f9195105222943c480432a1226fca4481450a2e238c54a80c115e60e7c5598a5119a2239c6af40c180062bbc55f8789137e238c54a8ae5021238e45e68d4b15e1024e0108ac8811f00840018043291247dc0f781db1a6204ec06080c3053a0514213847b09022314047813f188615540a1878f073a024a01ac04303d603840108043028a2b2401a80c780c6109a054d0cf16b500d600180c71a622b24276804303d6360c06281a50dfe15540494021815200d40108043084e03fc06380c1041210644d840ff83d6010c07040a9806a010c0a280631c2d00e607f8528806b00d40218039010300241238000807302040fe8035000600e45d483db0d8a02a41db858513f6080408a40a98086352c4028b8a8073020401a8d5f053a02a40bc8c5f007102a601a80811abe010c14e8b45015248c408840a9806a02040548d5f00860a745a2884f135e0dbc088c427141102a602181452a020cfc44f82ff075a257c15d8350810300d402181fe806b044401a80a90102194437240818222010c0908080806b04440218081023e00d4090c3ef20e5047e02181110102380c08dc2791b4d00d6021808113de035401a8c2307de3f7a040c043010104463478ec1136102a602180a88207205c2c440ff84621b3c49a407d80fa36d2045d39b08de3f72027c0430115002e086826a8003383400485bf01fe37dc0058dd118a6013c1a38437041e383c6d4807b04e20002027ce0d08d603fc6fb800b1ba237f4027930f247e01ec73d8e0e809f37f4706800901fe002c6e8804f229a06ec7608da0809f3834004895d1b5209c46f68a931bc22efc02740ff80163744636800b1ba20024706865101fe25742358da904e237b47608de1042243cc91e85df009e168c2d28013002a0a3c2fb823d04c60b343698dfd065a0cbc1b881f681ff002c6e88e0d05a60c2470780051bfa002436e80090ca201ec4ae846b297616642fb400b9c1a00243288203001636a207dc28b01f608b41568b3d07c61e4c1bb82f50bce2c3a07dc28b045a0ab41b983e307ca0a5c2f3825281d7151c0c840df813203ac14f80df073210a409b80070d3e0c2429540df853e026407580df028a03ec376840503a2097c26340fb813200a429080eb01be051414f80990f1a4904294868f098e05e4130825f1736006c38b81d481bf03ac8c981c3053e000c014843b07f215b41f081d10c6a316469388ab01bd03ae04c829f086e0f8c263856d0c66046414c80fb2855037e0bc928e81bb36cc13c8e2681af06e406b88f881b3023418140d18a364492059ce3d1d42052c6d840959b962b2201cc00d06d60b4c01c90f5008609cc06a8095298204d204ac68f008609cc06a93cf012a54449e08f6e812b010c1398279096e08ec04a40a99c0619447004039801a0dac02180030d1e2fc4577803903de0a748a580ff09cd00e6021814503ba010ca44915107b5003605484c7008600e41b58003095223ec05a8aef06fe0a9408d8d31051e11ec0218273098e52248fb848722fe28ac2a58ca10e861c841828c650602043c7f3807b001a15d2054c0a9098e00e402191f70052031c8a584f103de0dfc1528855092e1c6c6c391a88153010c01c88fb159100ee1e582c680730dac021948923ee121c19083730956010c00180d5292612a413994eb15de046c7f38fa3007200ea04bc0d11b69025606a8a068127000c0de4091892a23144d2808f084e0d32047c50314a5020628f8e9880ff106c895843480ef0ee4058827e80a31a7c91f40438102137c021404f8ca214c2026c9d105c1010e026804f00be12e4044804300ee023c028831f0d1e2ea41ae4051811e01dc0268081009e3e4c06f8051022e49a40c4919306b9014603b808f17ca013c02f8089008612e4040800300a202449ac849f00fe132c1504091809a02040278f930e061e4c152808f00ee169c048931706c22b0c200409181023e4c381879317ca169c048807f027a0ef434640918102127c65a8d710a8a46fa028c077011e2f94027805f0112010c25c80df01ba02040c385270a0a127c9ac84d5091e014477b408f809a02040278f9301be037423d84812a66023c04882e10776149c29f86690c1e14142be83eb0e4502460268081009e3e4c37e8793054a0a04047956500be022402184b900321434564408f890211ec02680df01ba1c0418d8081009e) (q (ReplayFast.packedGroup 6 0x5f20c9c175011a3dd40bb84530b56168c1098011000a0f24117829f146a05f60fa89b0811b05d431b808d17564f441d8408d812e013c31b808d27a2357c07085b7032105de0ba90fd1886025c14f804f02ee0a2c0034177800a55341c0417582ea131c87e87e1012e2f0c5644175809e025c87e84c682e30c5c1b34151956a0e0209ccb8b29d5048655a837e815f357c057411d802612ca08dc4270726104401541198082127208bc11702220464078842c8233453408b82490222131c1458b94822f094c18880f8821b027c116410385860904947805d80ba0a2c2c9936081c3380c08d8000818f0dcc88582bd160204f436781ed023a018409d817102ea377c8088118811b01440e840738a5e077a028c79509c900fe043842c806b4fd4003401796662c5c59c8133166d002e0058cc300161e2c1bc81fe80170a5c06f800b02ca000c6438ba707c61b9c0908c3f14ea304c389874b0f163ac400b803509a22d2c0468a9500aa315c5c14035800600d423d8dea806b005c001829701be2d2c0af402f80ea00d200bc00b00060a5c373847101be05946438121187e29d4609874b032a023417280c68017000c14b86e708e2064c04686e7164a013c1ee8ca701b20b7410e8dbb1e3e3c8477f802f1c61000e0a88017028a01cc111810d0d3e054400b8bad14064b6401f805114460a1408b878b0da61d24090800b00062a52005ccbf02ee002c2af400382fa08dc0018b4c80e7088c08685870446043434f8017175a280c96c803f00a2288c34b869d00e61bbc0f580e1197e205ca0184130221038634f8b2480e700fc0a880511b721a7c00b90f5044604345d68a0325b20f5c14286d318ee040c5b9881711be3bdc03982830415005e111810d0d2e1a74376801701c2093c0e28139152e138209cc03f022e1a7c1428a230dee05740de824b07da0d8c09c4223944603520a8c0170ada054400b82e10dee0434142869f022e088c0908c3f258e023424784d51dee090c24081468447043411184812199088e0a8801705c21c5434e86ed01c204343c5845d274a12041a04151821a52e408b869f02a202341868c99009e04341428121187e3334111827502dd054634e8697021a1a7c91386aa821b0434142869f022e02342c6807a821b043400bc6970d3a005c0a880d2821b1cfc142869f022e1e2c0a1830d05c21b0c046829922260fb40be810d02ed0a6639f878b02861b0c142869f022e0a640be83bf02ed0a6615085710d3e045c14c808d0f161cfc06f869d05c210f434b815f05d60ba416a829c85431cfc3c5869f022e023434e81430d860b8421e82850d2e2dcc150817d16721634a3e8b3685430bac17482d5077e05dc14ecf1d259e3bd214cc1170d3e1cfc3c5830d087a091434f8348807f1a7c01f4285850a0a5e3c581fe850b037c0b2427f8732034a13dc4bd29d509c633d853c84d71e3c89a424f8f16093a0d5c1ab18e109860a7948f2505097e173854e84b73a6c7518da71cc6170c2494259973e044210fc8d70dbe359a03ec21f14ce02b403e4251884249e209fd2790271049e319813e81f70f3405b8250814f029c21384170572195c3ca82a505164a3a057c101000e109c053c8531361025e07d842d084612e42ba954d01f6049c638409381264bc46f980a7015e189404b40fb951a55342b5852881971e348f384d6805300a40654003800603ea129c00304b1092e00184c08493000c67340858006021211dc0030b2108ce00183a8845b000c659416580060592112c0030565064e0018192831f00a40c7421f8006131210ac0030815075e00181d68227000c089420580520b420cec00303390806014824a83ff000c34341fd800611420fbc0030d3107d60018dcc8157000c05541f180060fc20f7c00307e507ae014833c83bf000c61741dd80062e320edc0030429075601483f683a3000c28441c7805212620afc00302bd06f6001898a8377000c2a141a580062ae20d1c00312d902f600180bc8333000c4084191800625fa0c4c00312a1061e0148aaa82bb000c5604159800629a20a7c00305c505360018d16828f000c42e41418052301209fc0291aad04e60018eb8826b00a48b64129800631ca090c0291bb9047e001944e823300a4375411580063642088c003257503fe001927481d3000c93d40e58006263a071c003234d038601481a281ab000c15740d380060aa2062c00301a5030e00181f08183000c4b9402b805200aa05ac00312c902c600189988127000c68140918006265a047c003130501fe001898680fb000c4c44077800625a2025c00312f1010e001898c806b000c4b740218006255200cc00312c100364cd8003806a000c03e80630086385c001c003003200d40108093266d000e010800d000500d6021808e8007010c01080192912000c014803509220e040f7829d009602d41aa914b01c2030c03b807f04de0844216807d0b42168c3d5809109fa038a03fc0770086008401a8381178602d203bc0430042035401ac043003201dc01a80b11aee01f421685ed00d201fa058c019008647dc03b83b7004207bc14e837705e901de03b8019127e010c0108a5906ee23ec010804b03de010c108807d085a168471b40778da6010c0108001001201dc3288fb1016202d444540b1a1363f9c2e080e4811f10b401a40198042) (ReplayFast.packedGroup 6 0x1460038b868083001c61a403f800e30da01bc00701a500d600380d4805f02fc5154007800e1e3406f8a98800f001c01a802f007a02aa017c02f00a2001c01a83e30f2a195c3198635053e4d0c04b8037098e001423d842701da43cc108810d0022004c2d28d53083e26941ab89ff06f900de0178007053e348201ac051000e0a7c4388007053e00bc028847b18861e5432b82a3006a18cc31a8053012e11642c9814f134a4a0c01b80610a52142c22f8041007d01862c9802f00a20fe422c8187005a011401fcde90a3900de14f802f00a211ec62187950cae0a8c21184b9023100d601a802f00a2001c3ca865701c218cc1fc80970b26269401b8429008a12e42858187111900de14f89d3005d00d60368051000e0a7c438400780a2001c043842d006a1bdc039403580a6030c0178051090211ec2be8541000e021c2138037085a111c01f80970a5212d41bf8cc7081e04ec0628061051a154c13d4007807e014c01780510902342c23d857d0a8200d4053800702ea011403fc3c3058609e44ad403580a6030c01780512686116432383471abe28d447980350da61e44041850b12220d7c963811508420e1c1158041046a02847d9403f807e01cc03f403580a2025c01a4073805e0144240847b00a6025c9e8850b0afa030c0438541020a109a01fc051007e145c216916b010e244201fc02f00a2120423d80530afa111403993d10c6a04d4042803f1221021602986f71ba6091203fd16b156a01ce0298d5f19a1014e0178051090215cc23d809700a61e449e889f90036164c6a94053805e014403f842d00e6014c23d8097090215cc5158529198e021495a80a307c607c2042c02f00a2120403f842d0a5201cc9a180530ae611ec04b8ce50cd61e5425a837f02ee240c15e811a80ff014c01784810ae6164c2ae866a80e7014c03982a30aba195a039c05100a6025c2168427238e25d426684b506d5014e0288101000e05140e28871053e02ba028c07300a601442979475000a15d2039c05100e5014e03f80531592013c5e1407f80fe01443539343005e1e340658c6f003615c4335407f964a014c04c805117a22f4c341810e80a74d0c017923f042243cc04c85a30026014c3ca83e1175603b43a7807e80a7014c02884b480a7013c02880071d8209fc14f86091361014655a8051053e13ac1bb837901be2c945648bd30782014a03fca4f01b1014655a829f01ea1e440288007010a0caa028c0f5028a01fc55a829f0f2200bc0289343090211ec2938f69142501fe07a809480a315940038975156900be0c9802f29561e445d5820900a201fc1ba815506f21e440178517268610ac32b82ef024d0146017807f011e026c3ca829f00a2131c04582730b26121412e81c91aaa1532045c05102262852028c08b00a2026a045c09b011e02ac049809701360a7c047802f0a2e2ec40454093812e026c14f80df011e00bc28b807f06ee024c40a8b450117022c0cc409b82a201fa047c19300fe083c10890f3086e169400a808f076201fc01e802f0a2e10b4272408f805e145c96a8468811b0a1c0fd800b29a500be04688cf142a044c04d80df17ee00bc03f8001007a02d2017c09b053e01fc1f180df011e299c50a83c1075e02e4036802f000a0dcc26388fb091212345568ca10af100be0178a8e817301fc04d83c1016a0014594409b942a044c03f815100fe026c5cb8087011e299c9a1850f28521d4c000409b824201fa047c09b156a023a04dc08f030601fc06f8379086a0f141df8b2a811f01fc04780df0136062c00280b584e602ae263859307c1026e06f8a15031601b403f80df0306191c169800506e6131c47d8a21016a07dc56c8071078a0c62047c07f070212d41b58a15011e2e5c03f834703060ee4094882f013612d404394ea81371ecc05a80b902261ab2047ca1500fe02f404d829f010e12d404780970155023e0478acf00ea06da05ec183142a01fc1a380bd172e040c04b808f17ba2b3c3c380750772035c9064103958a2edc03f837f0a5a18dc1c084b5010e0234067856d1e4604e205eca1500fe037c05e8097011e2f7c567805500ea0f1400040bd80fe037c027819100020efc13983c5000a2caa04dc1830136037c05e8097009e06440dd8dae817b023c5ef80ad078a3aba04dc07f010e12d404d80ab832206da04dc09708563104567408598be09fc1848e5e80ff0234467817d012e0664042807f017a0dbc50a407f80fe0a7c0be8097146a4f444388a150b2604540ed827f0aa204045238268810b01fc0be829f10e2023408080ab00fe05f404b829f03321e5432b8635054650ec21081a51d3a040c7318e9b010a026c73b40ab80fe05f404b829f034606643ca88f3017a21c432b82a317362d541ac821b23c23f7c731808504ee3d8203fc17d012e02340c98b97078e07ac0368101080e515c50a819513de02ac47980bd0f0e4ccc5ec807f125602e42c58c93025a04ac2b440ab832601fc0ca8193142a07ac0809457011a101c0be8097033201b45cb83c717b202ac098819b1afe2ca49998a35017907ae0be8007032a029a0e2c09727e106560c985af146a0d720c9c08d119d05f6046817d019e08220bec04f000d05de1c087911f560e020bac0c303b102360ba8177011a3dd40c980130036084c2d08593000a28d4003822f053e)))) (q (q (ReplayFast.packedGroup 6 0x10fc02f887310da218c43787fd001e2c94a1e953f15f62a542c78b16802f16c45018016801f2ce44848099164a145c2918017166e2764065837702620f540f284af0eb2022c1fd927915f622a407d821907fe015c0b581690986212c016800e80bf0264053843f167210bc01d8b2500662cf402f800b0a462cfc59b80cb0ab203ca02fc033167a0264053843f0016156404c80a7087e2ce42178033167a2c940058b3f0e1614cc0468b32807700ec02f8a4900662cf45918099014e10bc21f8b390a72025201dc0c100662cf4061805f0b1a276404f88270ff220ac43187c1105e292459181e9078e242404c8b25092e2bec31680b7115200ec59b85b10262034444484fb293a06fc1a9807100de49c40b08162813f017c5248b2300662cf48a4809580162cfa02fc09900be12c2046c4ad095e11f459b408b966e27642d884f680bf030404c80a7087e2ce459181e9164a007c59f85590e160da201dc4bf03a647b2019c0c10066029c21c809880670264592805f287a2bec31683cd1672029c3c286d31666276417d803301122cfc385803b1bca2c5c35b82d7284100ee59986d3014e2c940198089167e503402f82fb13b20264204953f0d9e04f44949011068e0d1454a821900ea078c3f9824c80671b4c02f82fb13b20264592943d15f602dc2048b39149207840b38033007654fc367813d125240441a38345152a086403a815b2a82093201dcde500762c5a02fcb3901322c9425086d3166e017c1eb81e908662ccc257808b054a49e424b83fb085e13d429a8867149220c400f88e5167d022e25786b50da621b4437887310c61ff441884f9026613d405081b907f630cc93c84a705122bea02fcb23166e2ce459280a70f0a1b4c59984af00be19eca068b3f0f1e02246a88a491636156c09286290c9619341c490b280bf2ccc3698433166e1ad459c8b25014e1e1402f8089167e06cc31094d0811315dc00f847680bf2ccc3698433166e1ad459c87851492156c02f8b3f0112022c463812510da19349b7408b966e2ce459984af16462c6c6a881f3216617d454a408996722cdc3698433166612bc35a87850ca21b8c4598865253a276202fc55b0d6a1e14369872503661a9c2be94d11b16146202ec6e7056900f601e804e80b7074c15b4059924a052202ac03d00aa016472582791f11016687b8055807a0e8a022c6d30d2a293201ec429007a008c0228537043e09e4664404580aa008c01e8701008a2bc420b859509e6055c11e8ff6808b00f402282130b46105c2c9814f011200d401b80cd03de016c0f68c4c80ab008c01e84628047022c02a8023084200dc93c805900ba10a42f985a508f6120420b814f185a099c04a405d8116015402e802300b2108401b9279011a164c04a8de90832017a02cc0590901017602e84c6811b022c02a84210a4600dc01a81fd24f2032c04680ab006a027c11a805d04d102ae1308114813f2d6c06a408d806a032c0fe814f085223fc20b85ff291e0d942ca826680ab0154045c42101be00da011c09b04a200da00fc03503da1e3c135808b169629d4a128325039e0d0400f80130046027c65481c7241e102499d82c0811700d40148c85244e52e43c781ed039e069a035c05f012901a67ef849320bd01260028ca6805f2f4c31080d68057125c01b40298e7e1d04001802b00921a8c017802900d21104100814108c101a6017808e805300bc047804906260c24017869b0d4600ac39f874100061104100818f02820bbc9828525033e00a202fc0d301aa0fb2017c7410e7e00ac02486a30ae2017c1778427005e1a8202fc69b0d46063c8d48329098e1a8c00185f3084e35a421640498056000c92083fd0ae21d04024808b011a0eec0fd805f083a140c37a405f8e821cfc015857100064904024808b015602340fd805f00d201ac2928ec5166102ae22b801b061d023624593b119bd022e01b8741005615c4024808b00064904046842d05ee28ac263408d8ba6023410b848b2755022e01592c7009210840018571006e15d496384c7145650f4638404980924b1c0158571011501260158571084e0124045c02f098d012600185d30d5219b429783f528ea2d32015c0e9000603b49208741226a1cfc07a845301fe040414388e10156022c00f8409098e0e14621917f072e0b1453f802b0b2e15d4128804882034c9c01b40ff811a4b1c63480aa81eb112c04d40ed8d361a8c074853b000603b407a83090156026c10084490776063c2f48427008a00a207ac7410e7e1a8c34d84c701ea3d7a076d27301d903d617791a881db0c4c1cb84c681d303b42bd80e906220f4c189868e81d303b42bd819d0e8203d418a803508f203a489f40f5800a2d6c01a40ed800649049af80ed0ba6131a076cc1708aa113c3a080030af61aa4143920f0c8611e415240e983fe00dc1b982ca800f001c08b40df800e04fa06cc00704b1035e0038bce81ab001c12540d3800e08ca065c00702c903160038c1a8187001c11240bd800e2bba05cc0070d8d02d60038214815f001c0eb40ab800e0742053c00702bd028e00381bc8143001c28a409b800e062204cc00702b9025e0038158812b001c0a64093800e051a048c0072779023e00381108117001c07f4085800e03a2041c00714ed01ce0038b6680db001c5164061800e0242029c0071675) (ReplayFast.packedGroup 6 0x1c578801700162bca00cc0112489004e36980130a51005e01b8077094606b42508ad315da47bc56e4007800e269c00380190106004c5398a3f004601d44668a79004a005c00083790016158c0074025800e020c51f8347001629ec310801a8027001c009803b012d004e0098037287a028a00fd43d0109004e29180230a2e007c084801300220efc0078b01004a2bc40718f670ade005a012c03700220efc0078b01078a0eb40228025025e07e43de87c5101a22cc19382b10052014401f82ab0e3e3544365818e80531adc01690f115e606345594025954a012c03980750bea037200fc1dd0022031460e80430f0a2b9408380750bea003c0918b0116bd004e29180230212004c000800701c6007c1f6892520b226c474c868f015a453426d8030803f001c1f283e300f609bc49280f1035e043c26d868104762bca009c52300220d1c5cd80451ece2932003c029291e14bc0148007000a2d6c3b1875f291e0b4c0f6801f002200bc01c8013034e068409d8529229a0c1c5cd81d50862141428080a9014a363c9ab8459006e00f40088281004a16f4024804d0002019400481531d310136008804d074e1cbc1d7951b15e21a04558404d802203840268279003601a2026c9c104b5012662780490ac241d2024c011074e01340248206809b421c83d808106463fa2024c3af00f2091c4b540138052001c0028b5b0ec2523c00f8011039605cc6ec83430b46119464d932d002500e60178029000e00145ad87630022015a017c029163e00da003c4c700aa131c00e8029291e07b400f802f265a001c37f8256800f07b42638029291e0074017801f265a4a14008830b01de0c441d291a10152019c0578006805f131c01b828f005e008c014803900c600dc1b988fb01bd00e60148023021e523c34780111b96079c254402f8dfe0052014c029098e00dc147828d003a003c0f6801f005e0f94110933711424c0401c861f0a460c041ca82c0807300a42638037051a07b401780390a5100be01484c7006e0a340f680110d1e2d8c0bc84670a5100a600781ed247e084498785a30b4a1bfc63d825706ae00a4073401d803a00da00fc037003a007c24b80890135009e0088e80803b2b2401a8053004e007406b85f50012004404789df092e01248bf804d1aa248fc1534027805e009c5e940538092077a026c01d0da600442758005079d0126972801c808f0efc00740398022119c1be4031801a1884030401385b2004a013c027007a0082013c4eb004d00765e8800b17a600bc564804f004e0074010c011000a0082013c0111fb9008600783c11f61007601e802f1592006e008951b16e1004600d801108f5006e00880cf0135005602983e507c60052008c06f006e00f400887e100620514010876103fa007400d8229004e31b44af4027936200f40a280d308861104013800f126a083472382bf12bd009e01e82d3247e009a018c06f0fc210dc2cf820f000a039c007802984e200a417c826d04f238c2014c0bb207100860378035007a1f84010800f247e329c98786e7004f26c407382ed00c90086008806f006e0a4c01a87e116b60fa44d881c3003a00f400d82290ea20084023820d1c8e183c220831d00d5008601e814525b6061406984430071007601e82270037439421380d8802b05ec0b8800e80270524007401180361f84018801d002a00dc1488293006a006c3f084c7229a48fc2e992db061200440098021004e00a43c78529244e134c30a820480532e744af8230804f00a42c1402196b606a423c87610191007600d813700dd0056037803503fa006c001803705261f8401e8137229a48fc21b92db009a523c4d8801501d600841c680cb05b6052c02f80b304f201ea00dc06f007a009c87980050426168c0248037052600d43f089b100b20fa40e0807100162e9c0c2839d0036007402e84550292160c12f40718042039c0328071197a01f44d780b924c64df42bf8eda80e31b741b7900503ee22fa032c0090102079a02cc06f006a009c87980050fc226c407382130b461684024803705221d841f38065044e09f402c8d6a80cb00d43c781fd07ce1f8411880650036305c22a937d0eae434423986dd135d009e0378049006e0a441498035007a1f840088013002a011c04583e507ce07f40138ca7046205242d58cbb0369009e4d88037006a008404682d30292213c01380fd0302150403880eb0eda0392046c095001d022e0378047002a004c008803705220a4c01a87e10042022c114808d0422168c04c833108b611541f18549027502660078037052626c40c28095a4620f62046c0470026052410683390409022e6538231029216ac2f582b5225a1152024c06f007a01240a2803503da2d8c045930f193616842d1852921b6031c032408b80de012401a81ed2266472c0d4407181ce1cdc36e859b0012401485984151ed9012601a81ed006e0a4c1f280490666083c0e781a080df1f84263405d8f26502402e40218042285202fc16d1ea9015e14d803680ab0a3401b405385e20c7c007402180da128c010403ba87a00da019cb4b0aee5254899402d8d6e0d642fa8d888057008c027400f801e014a00bc05501c1003e04c802b00662cf401d8099014e03042508443087e017c436886f10e6218c3fe800f002e00cc59e80c1094200ec05380990886)) (q (ReplayFast.packedGroup 4 0x2acc6cd82fd10161cd2004c037050207b40b986ff034e0b94004400780022bca001c00300ed00060498007000200cc01a4007806a00048998577169613fc005819d00220074003837d14da0052000c001147d00566f985748007000c00e8013801a10b2001c035007a00040568011002600541ef82c3078a0a9c00185f51871005600b8af2802700fc1e2803d00220f7c05e400386f2011c01e801107bd000601a8003000200f4263859309b50006001801d001a060c0008145098e0f8c3c7942514ea354426d809d023a004a000c003003a003400a801900163544006800100363324517401b801a00146ae823f1699005600e800d028a0014107801480330efc00780050289000e00e800d026e000a00ac197001d000e001801d001a131c2ba8015003202fc05a40198006131c0068575002a31c420480b4802b028c46980be802700540bd8d51225a05fc0074009801200040138eb4801b00d4003c517000e004c00c804100c202f406580ad001a01b42b383c50212036a00cc0070046009400683c50c420064010801a801b00b4009800700460034056802f001e00c401480111b9500c61bc8a2e805f008c1df8011186100a60088028805b004c00380110046145c00680ad020e01d40078273005300144e0400d8162002c00640258026) (q (ReplayFast.packedGroup 3 0x8c01e84c70b26053c0018009001e032c19b816f1ae2152c131400f85a603e401e8023197e0df40d581b1168e026a001c14f0b260f941f1803d05a622841cd82c906fa0cb400182cf052a0a3c132400b810e004a004c14f00b6519c19780031449001600e800d0002003c0028035006e00241bc84eb0aea12a40488c710bea007a004c00f006a0dcc00288fa800f000410180110471000e015804f07220e3c0a1813b01ee0a3c08f81d88003001c5648001017a07340068ae500062bc48b58681218204dc2ba400395ca2b2400680bd000207340018a3f000e1e0401a89bf291e003c50183c10d12042c55282550012) (ReplayFast.packedGroup 1 0x3000200740068145007a004403f4003803a001c00583e507c60014169801301f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34154 : (runProg 6 (evenMask 217) (s34154,get4 s34154 0) p34154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6441 := (m.poolC false [24, 53] [30] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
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
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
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
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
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
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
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
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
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
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h34 h36 h40 h48 h70 h76 h84 h86 h88 h94 h98 h104 h106 h112 h116 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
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
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s34154 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3555,(R Z7420 u116 116),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5011 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z5821 u106 106),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2700,(R Z6826 u116 116),Z2700,Z2700⟩⟩,⟨⟨Z174,Z3771,(R (R Z7710 u94 94) u118 118),Z174⟩,⟨Z1129,(R Z5213 u84 84),Z1129,Z1129⟩,⟨(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R Z6079 u70 70),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118)⟩,⟨Z2977,(R Z6941 u70 70),Z2977,Z2977⟩⟩,⟨⟨Z455,(R Z4250 u84 84),Z455,Z455⟩,⟨Z1316,(R (R (R Z5469 u36 36) u48 48) u112 112),Z1316,Z1316⟩,⟨Z2219,Z6328,Z2219,Z2219⟩,⟨(R Z3121 u116 116),(R Z7057 u94 94),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z669,(R (R (R Z4864 u36 36) u48 48) u112 112),Z669,Z669⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R (R Z5689 u48 48) u106 106) u112 112),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2399 u106 106),Z6688,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3266 63),(R Z7216 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R Z7466 u118 118),(R u65 Z27 65)⟩,⟨Z940,(R (R Z5039 u76 76) u106 106),Z940,Z940⟩,⟨Z1853,(R Z5850 u106 106),Z1853,Z1853⟩,⟨(R u22 Z2768 22),(R Z6876 u118 118),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z237 65),Z3832,(R Z7810 u118 118),(R u65 Z237 65)⟩,⟨(R u88 Z1218 88),(R Z5239 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u40 Z2040 40),Z6124,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3006,(R Z6978 u70 70),Z3006,Z3006⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4510,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1341,(R Z5535 u106 106),Z1341,Z1341⟩,⟨(R (R Z2263 u36 36) u48 48),Z6460,(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u127 Z3166 127),(R Z7105 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4909 u76 76),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1501,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1501,Z1501⟩,⟨(R u113 Z2525 113),(R Z6715 u70 70),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,(R (R Z7245 u94 94) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3642,(R Z7620 u116 116),(R u34 (R u1 Z45 1) 34)⟩,⟨Z984,(R Z5071 u84 84),Z984,Z984⟩,⟨Z1900,(R Z5942 u116 116),Z1900,Z1900⟩,⟨(R u127 Z2850 127),(R (R Z6899 u70 70) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3876,(R Z7848 u118 118),(R u79 Z328 79)⟩,⟨Z1267,(R Z5266 u84 84),Z1267,Z1267⟩,⟨Z2122,Z6176,Z2122,Z2122⟩,⟨(R u127 Z3049 127),(R Z7008 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z567,(R (R Z4678 u48 48) u112 112),Z567,Z567⟩,⟨Z1390,Z5596,Z1390,Z1390⟩,⟨Z2330,(R (R Z6526 u94 94) u118 118),Z2330,Z2330⟩,⟨Z3215,Z7158,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4935 u76 76) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u22 Z1518 22),(R Z5760 u36 36),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2543 49),Z6742,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3434,(R (R Z7290 u116 116) u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R Z7664 u116 116),(R u65 Z126 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z5153 u36 36) u48 48) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u34 Z1929 34),(R Z6019 u116 116),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u49 Z2921 49),(R Z6919 u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4122 u84 84),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1295,(R Z5290 u84 84),Z1295,Z1295⟩,⟨Z2149,Z6248,Z2149,Z2149⟩,⟨Z3091,(R (R Z7035 u70 70) u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4764 u48 48) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1407,(R Z5636 u106 106),Z1407,Z1407⟩,⟨Z2358,(R Z6623 u118 118),Z2358,Z2358⟩,⟨(R u127 Z3249 127),Z7176,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4982 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1631 u24 24),(R Z5796 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2607 49),(R Z6768 u94 94),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3495,Z7342,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3566,Z7429,(R u1 Z8 1)⟩,⟨(R u22 Z877 22),(R (R (R (R Z5017 u36 36) u48 48) u76 76) u112 112),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1796,(R (R Z5833 u48 48) u112 112),Z1796,Z1796⟩,⟨(R u49 Z2719 49),(R Z6835 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3794,(R Z7723 u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1154 u24 24),(R Z5222 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2003,(R Z6088 u70 70),Z2003,Z2003⟩,⟨Z2984,(R Z6945 u70 70),Z2984,Z2984⟩⟩,⟨⟨Z472,(R (R Z4405 u48 48) u112 112),Z472,Z472⟩,⟨Z1323,(R (R Z5484 u48 48) u112 112),Z1323,Z1323⟩,⟨Z2229,Z6348,Z2229,Z2229⟩,⟨(R u63 Z3125 63),(R Z7066 u118 118),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z683,Z4874,Z683,Z683⟩,⟨Z1465,(R (R Z5703 u48 48) u112 112),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6696 u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7227 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R Z7488 u118 118),(R u65 Z31 65)⟩,⟨Z961,(R (R (R Z5047 u48 48) u76 76) u112 112),Z961,Z961⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z5859 u48 48) u112 112),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨Z2806,(R Z6883 u118 118),Z2806,Z2806⟩⟩,⟨⟨Z249,Z3854,Z7833,Z249⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5246 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u40 (R Z2053 u36 36) 40),Z6147,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R Z3015 u106 106),(R (R Z6983 u70 70) u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z512,(R (R (R Z4574 u36 36) u48 48) u112 112),Z512,Z512⟩,⟨Z1366,(R (R Z5555 u48 48) u112 112),Z1366,Z1366⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6476,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3188,Z7113,Z3188,Z3188⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4918 u76 76),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R u22 Z1505 22),(R (R Z5739 u48 48) u112 112),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2529 113),(R (R Z6720 u70 70) u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,(R Z7263 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3649,(R Z7627 u116 116),(R (R Z87 u70 70) u98 98)⟩,⟨(R Z991 u24 24),(R (R Z5111 u48 48) u112 112),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z1911,(R Z5956 u70 70),Z1911,Z1911⟩,⟨Z2860,(R Z6904 u70 70),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z340 79),Z3881,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1282,(R (R (R (R Z5273 u36 36) u48 48) u84 84) u112 112),Z1282,Z1282⟩,⟨(R Z2134 u106 106),Z6200,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3057 127),(R (R Z7014 u70 70) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z577,(R (R Z4714 u48 48) u112 112),Z577,Z577⟩,⟨Z1395,(R (R Z5604 u48 48) u112 112),Z1395,Z1395⟩,⟨Z2341,Z6580,Z2341,Z2341⟩,⟨(R (R Z3227 u94 94) u118 118),Z7162,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4962 u48 48) u76 76) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5775 u36 36) u48 48) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z6747,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3451,(R Z7296 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3726,Z7677,(R u65 Z130 65)⟩,⟨(R u22 Z1082 22),(R (R Z5168 u48 48) u112 112),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u40 (R u34 Z1935 34) 40),(R Z6032 u70 70),(R u40 (R u34 Z1935 34) 40),(R u40 (R u34 Z1935 34) 40)⟩,⟨(R u113 Z2943 113),(R Z6924 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4174 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1299,(R (R Z5297 u84 84) u106 106),Z1299,Z1299⟩,⟨(R u34 Z2153 34),Z6264,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z3096,Z7040,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z4780 u48 48) u84 84) u112 112),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1411,(R (R Z5648 u48 48) u112 112),Z1411,Z1411⟩,⟨Z2368,Z6659,Z2368,Z2368⟩,⟨(R u127 Z3253 127),Z7183,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4989 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1655 u94 94),(R Z5800 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2634 113),(R Z6777 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3505,(R Z7352 u94 94),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R Z7436 u94 94),(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z5022 u76 76) u106 106),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1800,(R Z5840 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2744 113),(R Z6854 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3813,(R (R Z7727 u94 94) u116 116),(R u1 Z195 1)⟩,⟨(R u88 Z1161 88),(R Z5227 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2022,(R (R Z6096 u70 70) u118 118),Z2022,Z2022⟩,⟨Z2989,(R Z6963 u70 70),Z2989,Z2989⟩⟩,⟨⟨Z481,Z4426,Z481,Z481⟩,⟨Z1330,Z5506,Z1330,Z1330⟩,⟨Z2238,Z6428,Z2238,Z2238⟩,⟨(R u127 Z3151 127),(R Z7079 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z691,(R Z4888 u106 106),Z691,Z691⟩,⟨Z1491,(R (R (R Z5713 u36 36) u48 48) u112 112),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6704 u116 116) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3295 127),Z7233,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R Z7582 u94 94),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5053 u48 48) u76 76) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1874,(R (R Z5865 u48 48) u112 112),Z1874,Z1874⟩,⟨Z2829,(R Z6888 u70 70),Z2829,Z2829⟩⟩,⟨⟨(R u22 Z267 22),Z3862,Z7839,(R u22 Z267 22)⟩,⟨Z1235,(R (R Z5251 u84 84) u106 106),Z1235,Z1235⟩,⟨Z2086,Z6155,Z2086,Z2086⟩,⟨(R u63 Z3019 63),(R (R Z6988 u70 70) u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4610,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1375,(R (R Z5562 u48 48) u112 112),Z1375,Z1375⟩,⟨Z2295,(R Z6500 u94 94),Z2295,Z2295⟩,⟨Z3196,(R Z7120 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4924 u76 76) u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1510,(R (R Z5747 u48 48) u112 112),Z1510,Z1510⟩,⟨(R u113 Z2533 113),(R Z6727 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,Z7279,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3683,(R Z7634 u94 94),(R u1 Z92 1)⟩,⟨Z1023,(R (R Z5134 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1919,Z5984,Z1919,Z1919⟩,⟨(R u40 Z2871 40),(R Z6909 u70 70),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3886,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1287,(R (R Z5278 u84 84) u106 106),Z1287,Z1287⟩,⟨Z2139,Z6216,Z2139,Z2139⟩,⟨Z3068,(R Z7026 u70 70),Z3068,Z3068⟩⟩,⟨⟨Z583,(R Z4737 u76 76),Z583,Z583⟩,⟨Z1399,(R (R (R Z5613 u36 36) u48 48) u112 112),Z1399,Z1399⟩,⟨Z2345,(R Z6591 u116 116),Z2345,Z2345⟩,⟨(R u63 Z3233 63),Z7166,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4968 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5784 u36 36) u48 48) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 (R u34 Z2551 34) 49),(R Z6753 u94 94),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3456,(R Z7305 u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z152,Z3739,Z7681,Z152⟩,⟨(R u22 Z1086 22),(R Z5177 u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u34 Z1941 34),(R Z6040 u70 70),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R u113 Z2953 113),(R (R Z6930 u70 70) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4206 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1303,(R (R (R Z5308 u48 48) u84 84) u112 112),Z1303,Z1303⟩,⟨Z2189,Z6280,Z2189,Z2189⟩,⟨Z3107,Z7045,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z646 79),(R Z4819 u106 106),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1420,Z5654,Z1420,Z1420⟩,⟨Z2382,(R Z6667 u118 118),Z2382,Z2382⟩,⟨(R u127 Z3257 127),Z7190,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4995 u76 76) u106 106),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u36 36),(R (R Z5807 u48 48) u112 112),(R (R u34 (R Z1733 u33 33) 34) u36 36),(R (R u34 (R Z1733 u33 33) 34) u36 36)⟩,⟨Z2652,Z6788,Z2652,Z2652⟩,⟨Z3512,Z7387,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R (R Z7442 u94 94) u118 118),(R u65 Z23 65)⟩,⟨Z917,(R Z5027 u76 76),Z917,Z917⟩,⟨Z1813,(R Z5846 u106 106),Z1813,Z1813⟩,⟨(R u22 Z2762 22),(R Z6872 u118 118),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u1 Z206 1),Z3826,(R (R Z7731 u94 94) u116 116),(R u1 Z206 1)⟩,⟨Z1171,(R Z5235 u84 84),Z1171,Z1171⟩,⟨(R Z2028 u104 104),Z6108,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2995,(R (R Z6971 u70 70) u94 94),Z2995,Z2995⟩⟩,⟨⟨Z485,Z4466,Z485,Z485⟩,⟨(R Z1337 u94 94),(R Z5525 u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2245,(R Z6441 u118 118),Z2245,Z2245⟩,⟨(R u127 Z3162 127),(R Z7096 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z696,(R (R Z4899 u48 48) u112 112),Z696,Z696⟩,⟨(R Z1495 u94 94),Z5722,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2515 49),(R Z6711 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R Z7239 u94 94),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R (R Z7586 u94 94) u118 118),(R u1 Z41 1)⟩,⟨Z974,(R Z5062 u84 84),Z974,Z974⟩,⟨(R Z1892 u33 33),(R (R Z5871 u48 48) u112 112),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u127 Z2841 127),(R Z6893 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3868,(R Z7843 u116 116),(R u15 Z309 15)⟩,⟨Z1260,(R (R Z5258 u36 36) u84 84),Z1260,Z1260⟩,⟨(R Z2105 u33 33),(R Z6163 u118 118),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u63 Z3035 63),(R Z7001 u70 70),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4649 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1382,(R (R Z5577 u48 48) u112 112),Z1382,Z1382⟩,⟨Z2319,(R Z6520 u94 94),Z2319,Z2319⟩,⟨Z3201,(R (R Z7126 u94 94) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4928 u76 76) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u22 Z1514 22),(R (R Z5754 u36 36) u106 106),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2538 113),Z6731,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3418,Z7283,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3694,(R (R Z7641 u94 94) u118 118),(R u65 Z115 65)⟩,⟨Z1064,(R (R Z5144 u48 48) u112 112),Z1064,Z1064⟩,⟨Z1924,Z5996,Z1924,Z1924⟩,⟨Z2912,(R (R Z6914 u70 70) u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u40 Z366 40),(R Z4080 u76 76),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1291,(R Z5284 u84 84),Z1291,Z1291⟩,⟨(R u34 Z2144 34),(R Z6228 u118 118),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3082,(R (R Z7031 u70 70) u116 116),Z3082,Z3082⟩⟩,⟨⟨Z588,(R Z4751 u84 84),Z588,Z588⟩,⟨Z1403,Z5623,Z1403,Z1403⟩,⟨Z2354,Z6600,Z2354,Z2354⟩,⟨(R u63 Z3241 63),(R (R Z7170 u116 116) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4975 u48 48) u76 76) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1627 u24 24),(R (R Z5792 u48 48) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2595 49),(R Z6761 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3465,(R Z7332 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3756,(R (R Z7703 u94 94) u118 118),(R Z164 u36 36)⟩,⟨(R u22 Z1096 22),(R (R Z5188 u48 48) u112 112),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R Z6059 u70 70) u94 94),(R (R (R Z1972 u70 70) u98 98) u104 104),(R (R (R Z1972 u70 70) u98 98) u104 104)⟩,⟨Z2961,(R (R Z6935 u70 70) u94 94),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4238 u48 48) u84 84) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1307,(R Z5312 u84 84),Z1307,Z1307⟩,⟨Z2212,Z6292,Z2212,Z2212⟩,⟨Z3116,(R Z7050 u116 116),Z3116,Z3116⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4834 u48 48) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1433,(R (R (R Z5668 u36 36) u48 48) u112 112),Z1433,Z1433⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6679 u116 116),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3261 127),Z7198,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5002 u36 36) u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5814,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨(R Z2670 u36 36),(R Z6815 u116 116),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3536,(R Z7392 u116 116),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3559,(R Z7421 u118 118),(R u1 Z4 1)⟩,⟨Z864,(R (R Z5012 u36 36) u76 76),Z864,Z864⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z5824 u48 48) u112 112),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u49 Z2701 49),(R Z6827 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z180,Z3773,(R (R Z7720 u94 94) u116 116),Z180⟩,⟨Z1148,(R Z5214 u84 84),Z1148,Z1148⟩,⟨Z1977,(R Z6080 u70 70),Z1977,Z1977⟩,⟨Z2978,(R Z6942 u70 70),Z2978,Z2978⟩⟩,⟨⟨Z459,(R (R Z4354 u48 48) u112 112),Z459,Z459⟩,⟨Z1317,(R (R Z5477 u48 48) u112 112),Z1317,Z1317⟩,⟨Z2223,Z6332,Z2223,Z2223⟩,⟨(R Z3122 u116 116),Z7062,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z671,Z4868,Z671,Z671⟩,⟨Z1447,(R (R Z5694 u48 48) u112 112),Z1447,Z1447⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6691 u116 116),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 Z3268 63),Z7222,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R Z7480 u116 116),(R u65 Z28 65)⟩,⟨Z941,(R (R Z5040 u76 76) u106 106),Z941,Z941⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R Z5853 u48 48) u112 112),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R u22 Z2769 22),(R Z6878 u116 116),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z238 65),Z3842,(R Z7813 u118 118),(R u65 Z238 65)⟩,⟨(R u88 Z1228 88),(R (R Z5240 u84 84) u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u40 Z2046 40),(R Z6128 u94 94),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3009,(R (R Z6979 u70 70) u116 116),Z3009,Z3009⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4538 u48 48) u112 112),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1343,(R (R Z5538 u48 48) u112 112),Z1343,Z1343⟩,⟨Z2276,Z6464,Z2276,Z2276⟩,⟨Z3175,Z7106,Z3175,Z3175⟩⟩,⟨⟨(R Z719 u70 70),(R Z4910 u76 76),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u22 Z1502 22),(R Z5735 u106 106),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2526 113),(R Z6716 u70 70),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3327,(R (R Z7246 u94 94) u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R Z7621 u118 118),(R u65 Z63 65)⟩,⟨Z985,(R Z5072 u84 84),Z985,Z985⟩,⟨Z1901,(R Z5943 u116 116),Z1901,Z1901⟩,⟨(R u127 Z2852 127),(R Z6900 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3878,(R (R Z7849 u116 116) u118 118),(R u79 Z331 79)⟩,⟨Z1268,(R Z5267 u84 84),Z1268,Z1268⟩,⟨(R Z2130 u106 106),Z6184,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3050 127),(R Z7011 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z568,(R (R Z4680 u48 48) u112 112),Z568,Z568⟩,⟨Z1392,(R Z5598 u36 36),Z1392,Z1392⟩,⟨Z2338,(R (R Z6527 u94 94) u118 118),Z2338,Z2338⟩,⟨(R Z3224 u118 118),Z7159,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4936 u76 76) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1519,(R (R (R Z5764 u36 36) u48 48) u112 112),Z1519,Z1519⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6744,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨Z3436,(R Z7291 u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,(R Z7665 u118 118),(R u65 Z127 65)⟩,⟨(R Z1074 u86 86),(R Z5156 u36 36),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u34 Z1930 34),(R Z6020 u116 116),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u49 Z2930 49),(R Z6920 u70 70),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z406,Z4138,Z406,Z406⟩,⟨Z1296,(R Z5291 u84 84),Z1296,Z1296⟩,⟨(R u34 Z2150 34),(R Z6250 u94 94),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z3092,(R (R Z7036 u70 70) u118 118),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z620 15),Z4766,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1408,(R (R Z5639 u48 48) u112 112),Z1408,Z1408⟩,⟨Z2365,(R Z6624 u118 118),Z2365,Z2365⟩,⟨(R u127 Z3250 127),(R Z7177 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4984 u76 76) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u88 Z1649 88),(R Z5797 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2610 49),Z6774,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,(R Z7348 u94 94),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3570,(R Z7431 u116 116),(R u1 Z9 1)⟩,⟨Z888,(R (R Z5018 u36 36) u76 76),Z888,Z888⟩,⟨Z1797,(R (R Z5834 u48 48) u112 112),Z1797,Z1797⟩,⟨(R u113 Z2738 113),(R (R Z6836 u94 94) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3795,(R (R Z7724 u94 94) u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 Z1156 88),(R Z5224 u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2015,(R (R Z6091 u70 70) u116 116),Z2015,Z2015⟩,⟨Z2986,(R Z6959 u70 70),Z2986,Z2986⟩⟩,⟨⟨Z475,(R (R Z4406 u48 48) u112 112),Z475,Z475⟩,⟨Z1324,(R (R (R Z5490 u48 48) u106 106) u112 112),Z1324,Z1324⟩,⟨Z2230,Z6404,Z2230,Z2230⟩,⟨(R u63 Z3127 63),Z7067,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z688,(R (R Z4879 u48 48) u112 112),Z688,Z688⟩,⟨Z1470,(R (R Z5704 u48 48) u112 112),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6697,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3291 127),Z7229,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3616,(R Z7567 u94 94),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R Z5050 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5860,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u63 Z2814 63),(R Z6884 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u22 Z255 22),Z3858,(R Z7835 u118 118),(R u22 Z255 22)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5247 u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R (R u40 (R Z2056 u36 36) 40) u48 48),Z6148,(R (R u40 (R Z2056 u36 36) 40) u48 48),(R (R u40 (R Z2056 u36 36) 40) u48 48)⟩,⟨(R Z3016 u106 106),(R (R Z6984 u70 70) u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4605 u48 48) u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1369,Z5558,Z1369,Z1369⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6484 u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3190,(R Z7116 u118 118),Z3190,Z3190⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4919 u76 76),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1506,Z5740,Z1506,Z1506⟩,⟨(R u113 Z2530 113),(R Z6722 u70 70),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,(R Z7269 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3651,(R Z7628 u118 118),Z88⟩,⟨(R Z992 u24 24),Z5112,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1912,Z5964,Z1912,Z1912⟩,⟨(R u40 Z2862 40),(R Z6905 u70 70),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u79 Z341 79),Z3882,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1283,(R (R Z5274 u36 36) u84 84),Z1283,Z1283⟩,⟨Z2135,Z6203,Z2135,Z2135⟩,⟨(R u127 Z3061 127),(R Z7015 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z579,(R (R Z4718 u48 48) u112 112),Z579,Z579⟩,⟨Z1396,Z5606,Z1396,Z1396⟩,⟨Z2342,Z6584,Z2342,Z2342⟩,⟨(R (R Z3228 u94 94) u118 118),Z7163,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4963 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5776 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),Z6748,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,Z7298,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z139,Z3735,Z7678,Z139⟩,⟨(R u22 Z1083 22),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u40 (R u34 Z1936 34) 40),(R Z6035 u70 70),(R u40 (R u34 Z1936 34) 40),(R u40 (R u34 Z1936 34) 40)⟩,⟨(R u113 Z2946 113),(R Z6926 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4178,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1300,(R (R (R Z5299 u48 48) u84 84) u112 112),Z1300,Z1300⟩,⟨(R u34 Z2154 34),Z6272,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3097,Z7041,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z633 15),(R Z4783 u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1412,Z5650,Z1412,Z1412⟩,⟨(R Z2369 u48 48),Z6660,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3254 127),Z7184,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4990 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5801 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),Z6781,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3506,(R Z7368 u118 118),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R Z7439 u94 94),(R u65 Z20 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z5024 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1808,(R Z5841 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2745 113),(R Z6861 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3816,(R (R Z7728 u94 94) u118 118),(R u1 Z199 1)⟩,⟨(R u88 Z1162 88),(R (R Z5228 u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2024 u104 104),(R Z6099 u70 70),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2990,(R (R Z6968 u70 70) u116 116),Z2990,Z2990⟩⟩,⟨⟨Z482,Z4450,Z482,Z482⟩,⟨Z1334,(R Z5511 u36 36),Z1334,Z1334⟩,⟨Z2240,Z6436,Z2240,Z2240⟩,⟨(R u127 Z3152 127),(R Z7080 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z692,(R (R Z4890 u48 48) u112 112),Z692,Z692⟩,⟨Z1492,(R Z5715 u36 36),Z1492,Z1492⟩,⟨(R u49 Z2509 49),(R Z6707 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3297 127),(R Z7235 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R Z7583 u94 94),(R u1 Z38 1)⟩,⟨Z969,(R Z5056 u76 76),Z969,Z969⟩,⟨Z1879,Z5866,Z1879,Z1879⟩,⟨(R u127 Z2834 127),(R Z6889 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z269,Z3863,(R (R Z7840 u116 116) u118 118),Z269⟩,⟨Z1236,(R (R (R Z5254 u48 48) u84 84) u112 112),Z1236,Z1236⟩,⟨Z2095,Z6156,Z2095,Z2095⟩,⟨(R u63 Z3023 63),(R (R (R Z6989 u70 70) u94 94) u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4612,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1376,(R (R (R Z5568 u48 48) u106 106) u112 112),Z1376,Z1376⟩,⟨Z2316,(R Z6504 u94 94),Z2316,Z2316⟩,⟨Z3198,(R Z7122 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4925 u76 76) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u22 Z1511 22),(R (R Z5748 u48 48) u112 112),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2534 113),(R (R Z6728 u70 70) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,(R Z7280 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3689,(R Z7635 u94 94),(R u1 Z100 1)⟩,⟨(R u22 Z1025 22),Z5136,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1920,(R Z5985 u94 94),Z1920,Z1920⟩,⟨(R u40 Z2873 40),(R Z6911 u70 70),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z349,(R Z4009 u36 36),Z349,Z349⟩,⟨Z1288,(R (R (R Z5281 u48 48) u84 84) u112 112),Z1288,Z1288⟩,⟨Z2140,Z6220,Z2140,Z2140⟩,⟨Z3071,(R (R Z7028 u70 70) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z585,(R (R Z4744 u76 76) u106 106),Z585,Z585⟩,⟨Z1400,(R Z5615 u36 36),Z1400,Z1400⟩,⟨Z2347,(R Z6592 u116 116),Z2347,Z2347⟩,⟨(R u63 Z3235 63),(R Z7167 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4969 u36 36) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5785 u36 36) u48 48) u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2576 113),Z6756,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3458,Z7306,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z155,Z3741,(R (R Z7685 u116 116) u118 118),Z155⟩,⟨(R u22 Z1093 22),(R (R Z5179 u48 48) u112 112),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u34 Z1942 34),(R Z6052 u70 70),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u113 Z2955 113),(R Z6931 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4210 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1304,(R (R (R Z5309 u48 48) u84 84) u112 112),Z1304,Z1304⟩,⟨Z2191,(R Z6284 u116 116),Z2191,Z2191⟩,⟨Z3109,Z7047,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4822 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1421,(R Z5656 u106 106),Z1421,Z1421⟩,⟨Z2383,(R Z6668 u118 118),Z2383,Z2383⟩,⟨(R u127 Z3258 127),(R Z7191 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z4998 u48 48) u76 76) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u36 36),(R (R Z5811 u48 48) u112 112),(R (R u34 (R Z1734 u33 33) 34) u36 36),(R (R u34 (R Z1734 u33 33) 34) u36 36)⟩,⟨Z2656,(R Z6790 u116 116),Z2656,Z2656⟩,⟨Z3515,(R Z7389 u116 116),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R Z7443 u94 94),(R u65 Z24 65)⟩,⟨Z922,(R (R (R Z5032 u48 48) u76 76) u112 112),Z922,Z922⟩,⟨Z1814,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1814,Z1814⟩,⟨(R u22 Z2763 22),Z6873,(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨(R u1 Z213 1),Z3827,(R (R Z7732 u94 94) u118 118),(R u1 Z213 1)⟩,⟨Z1181,(R Z5236 u84 84),Z1181,Z1181⟩,⟨Z2029,Z6112,Z2029,Z2029⟩,⟨Z2998,(R Z6973 u70 70),Z2998,Z2998⟩⟩,⟨⟨Z491,Z4470,Z491,Z491⟩,⟨Z1338,(R (R Z5528 u48 48) u112 112),Z1338,Z1338⟩,⟨Z2246,(R Z6444 u118 118),Z2246,Z2246⟩,⟨(R u127 Z3163 127),Z7101,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z697,(R (R Z4900 u48 48) u112 112),Z697,Z697⟩,⟨(R Z1496 u94 94),Z5723,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2517 49),(R Z6712 u118 118),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3318,(R Z7240 u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3637,(R Z7587 u94 94),(R u34 (R u1 Z42 1) 34)⟩,⟨Z978,(R Z5064 u84 84),Z978,Z978⟩,⟨(R Z1893 u33 33),Z5872,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u127 Z2846 127),(R Z6895 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3873,Z7845,(R u15 Z315 15)⟩,⟨Z1262,(R Z5259 u84 84),Z1262,Z1262⟩,⟨(R Z2107 u33 33),(R Z6164 u118 118),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u63 Z3036 63),(R Z7004 u70 70),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4657 u48 48) u106 106) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1387,(R (R Z5581 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2326,(R (R Z6521 u94 94) u116 116),Z2326,Z2326⟩,⟨Z3202,(R Z7127 u94 94),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4929 u76 76) u84 84),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u22 Z1515 22),(R (R (R Z5757 u36 36) u48 48) u112 112),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2540 113),Z6735,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3420,(R Z7284 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3697,(R Z7642 u94 94),(R u65 Z116 65)⟩,⟨Z1065,Z5146,Z1065,Z1065⟩,⟨(R u40 (R u34 Z1925 34) 40),Z6008,(R u40 (R u34 Z1925 34) 40),(R u40 (R u34 Z1925 34) 40)⟩,⟨(R u49 Z2914 49),(R (R Z6915 u70 70) u118 118),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z374 u24 24),(R (R (R Z4106 u48 48) u76 76) u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1292,(R Z5287 u84 84),Z1292,Z1292⟩,⟨(R u34 Z2145 34),Z6232,(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3085,(R (R Z7032 u70 70) u118 118),Z3085,Z3085⟩⟩,⟨⟨Z589,Z4754,Z589,Z589⟩,⟨Z1404,(R Z5625 u106 106),Z1404,Z1404⟩,⟨Z2355,Z6612,Z2355,Z2355⟩,⟨(R u63 Z3242 63),(R Z7171 u116 116),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4976 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1628 u24 24),Z5793,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2596 49),(R Z6762 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3467,Z7338,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3763,(R Z7704 u94 94),(R Z165 u36 36)⟩,⟨(R (R u22 Z1098 22) u24 24),(R (R Z5189 u48 48) u112 112),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R Z6060 u70 70) u94 94),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118)⟩,⟨Z2965,(R Z6937 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4240 u48 48) u84 84) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1308,(R (R Z5427 u48 48) u112 112),Z1308,Z1308⟩,⟨Z2214,Z6304,Z2214,Z2214⟩,⟨(R Z3118 u116 116),(R Z7051 u118 118),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4842 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5671 u36 36),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6680 u116 116),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3263 127),(R Z7199 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5003 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1765,Z5816,Z1765,Z1765⟩,⟨(R Z2671 u36 36),(R Z6816 u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3538,(R (R Z7395 u116 116) u118 118),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3560,(R Z7423 u94 94),(R u1 Z5 1)⟩,⟨(R u22 Z875 22),(R (R (R Z5014 u36 36) u76 76) u106 106),(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z5828 u48 48) u112 112),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u49 Z2706 49),Z6828,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3774,(R (R Z7721 u94 94) u118 118),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1151 u24 24),(R (R (R Z5218 u48 48) u84 84) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z1978 40),(R Z6083 u70 70),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2981,(R (R Z6943 u70 70) u116 116),Z2981,Z2981⟩⟩,⟨⟨Z460,Z4374,Z460,Z460⟩,⟨Z1318,Z5478,Z1318,Z1318⟩,⟨Z2224,(R Z6340 u116 116),Z2224,Z2224⟩,⟨(R Z3123 u116 116),Z7063,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z676,(R Z4869 u106 106),Z676,Z676⟩,⟨Z1452,(R (R Z5698 u48 48) u112 112),Z1452,Z1452⟩,⟨Z2401,(R Z6692 u116 116),Z2401,Z2401⟩,⟨(R u63 Z3269 63),(R Z7225 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,(R Z7481 u118 118),(R u65 Z29 65)⟩,⟨Z943,(R (R Z5041 u76 76) u106 106),Z943,Z943⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5857 u48 48) u112 112),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u22 Z2773 22),(R Z6879 u118 118),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R (R Z7815 u116 116) u118 118),(R u65 Z239 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R (R Z5243 u48 48) u84 84) u112 112),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R (R u40 (R Z2051 u36 36) 40) u48 48),Z6136,(R (R u40 (R Z2051 u36 36) 40) u48 48),(R (R u40 (R Z2051 u36 36) 40) u48 48)⟩,⟨(R Z3012 u106 106),(R (R Z6980 u70 70) u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4548,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1356,(R (R (R Z5547 u36 36) u48 48) u112 112),Z1356,Z1356⟩,⟨(R (R Z2289 u106 106) u112 112),Z6472,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3177,(R Z7107 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R Z720 u94 94),(R Z4912 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1503,(R Z5736 u106 106),Z1503,Z1503⟩,⟨(R u113 Z2527 113),(R Z6718 u70 70),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3328,(R Z7247 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,Z7622,(R u65 Z64 65)⟩,⟨Z986,Z5100,Z986,Z986⟩,⟨Z1905,(R Z5947 u118 118),Z1905,Z1905⟩,⟨Z2855,(R Z6901 u70 70),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z334 79),Z3879,(R Z7851 u118 118),(R u79 Z334 79)⟩,⟨Z1273,(R (R Z5268 u36 36) u84 84),Z1273,Z1273⟩,⟨(R Z2131 u106 106),Z6188,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3051 127),(R Z7012 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z574,(R (R Z4694 u48 48) u112 112),Z574,Z574⟩,⟨Z1393,Z5599,Z1393,Z1393⟩,⟨Z2339,(R (R Z6528 u94 94) u118 118),Z2339,Z2339⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z7160 u116 116),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4952 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u22 Z1520 22),(R (R Z5768 u36 36) u106 106),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2545 49),(R Z6745 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3437,(R Z7292 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,Z7673,(R u65 Z128 65)⟩,⟨Z1075,(R Z5158 u106 106),Z1075,Z1075⟩,⟨(R u34 Z1931 34),Z6028,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u49 Z2932 49),(R (R Z6921 u70 70) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4142,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1297,(R (R (R (R Z5294 u48 48) u84 84) u106 106) u112 112),Z1297,Z1297⟩,⟨(R u34 Z2151 34),(R Z6252 u94 94),(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z3094,Z7037,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z621 15),(R Z4775 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1409,(R (R Z5643 u48 48) u112 112),Z1409,Z1409⟩,⟨Z2366,Z6628,Z2366,Z2366⟩,⟨(R u127 Z3251 127),Z7179,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4987 u48 48) u76 76) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u88 Z1650 88),(R (R (R Z5798 u48 48) u106 106) u112 112),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2632 113),Z6775,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,(R (R Z7350 u94 94) u116 116),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R Z7432 u118 118),(R u1 Z12 1)⟩,⟨Z910,(R (R Z5019 u36 36) u76 76),Z910,Z910⟩,⟨Z1798,Z5835,Z1798,Z1798⟩,⟨(R u113 Z2739 113),(R (R Z6837 u94 94) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3799,(R (R Z7725 u94 94) u118 118),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 Z1158 88),(R (R Z5225 u36 36) u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2016,(R (R Z6092 u70 70) u116 116),Z2016,Z2016⟩,⟨Z2987,(R (R Z6960 u70 70) u94 94),Z2987,Z2987⟩⟩,⟨⟨Z478,Z4418,Z478,Z478⟩,⟨Z1328,(R Z5492 u106 106),Z1328,Z1328⟩,⟨Z2236,(R Z6408 u94 94),Z2236,Z2236⟩,⟨(R u63 Z3128 63),Z7070,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z689,(R (R (R Z4885 u48 48) u106 106) u112 112),Z689,Z689⟩,⟨Z1471,Z5707,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6700,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),Z7230,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z35,Z3617,Z7573,Z35⟩,⟨(R Z965 u84 84),(R (R (R Z5051 u48 48) u76 76) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R Z5863 u48 48) u112 112),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R u63 Z2815 63),(R Z6885 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u22 Z261 22),Z3860,Z7836,(R u22 Z261 22)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5249 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2083,Z6151,Z2083,Z2083⟩,⟨(R Z3017 u106 106),(R (R Z6986 u70 70) u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4606 u48 48) u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1370,(R Z5559 u106 106),Z1370,Z1370⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z6488 u118 118),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3194,Z7117,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z726 15),(R Z4920 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u22 Z1508 22),(R (R Z5743 u48 48) u112 112),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2531 113),(R Z6723 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,(R Z7270 u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3661,(R (R Z7630 u116 116) u118 118),(R u1 Z89 1)⟩,⟨(R Z995 u24 24),Z5125,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1913,Z5968,Z1913,Z1913⟩,⟨(R u40 Z2865 40),(R (R Z6906 u70 70) u94 94),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u79 Z343 79),Z3883,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1285,(R (R Z5275 u36 36) u84 84),Z1285,Z1285⟩,⟨Z2137,Z6204,Z2137,Z2137⟩,⟨(R u127 Z3062 127),(R (R Z7024 u70 70) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z580,Z4726,Z580,Z580⟩,⟨Z1397,Z5607,Z1397,Z1397⟩,⟨Z2343,Z6587,Z2343,Z2343⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7164 u116 116),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4966 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5779 u36 36) u48 48) u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6749,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3454,Z7302,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z141,Z3737,(R Z7679 u116 116),Z141⟩,⟨(R u22 Z1084 22),(R Z5175 u106 106),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u40 (R u34 Z1937 34) 40),(R Z6036 u70 70),(R u40 (R u34 Z1937 34) 40),(R u40 (R u34 Z1937 34) 40)⟩,⟨(R u113 Z2947 113),(R Z6927 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4186,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1301,(R (R (R Z5303 u48 48) u84 84) u112 112),Z1301,Z1301⟩,⟨Z2155,Z6275,Z2155,Z2155⟩,⟨Z3100,(R Z7042 u94 94),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4809 u48 48) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1413,Z5652,Z1413,Z1413⟩,⟨Z2373,(R Z6663 u116 116),Z2373,Z2373⟩,⟨(R u127 Z3255 127),(R Z7185 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4991 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5802,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6782 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3508,(R Z7375 u118 118),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R Z7440 u94 94),(R u65 Z21 65)⟩,⟨(R Z914 u84 84),(R (R (R Z5025 u48 48) u76 76) u112 112),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1809,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1809,Z1809⟩,⟨(R Z2750 u118 118),Z6869,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u1 Z200 1),Z3820,(R Z7729 u94 94),(R u1 Z200 1)⟩,⟨(R u88 Z1165 88),(R (R (R Z5231 u48 48) u84 84) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2025 u104 104),(R Z6100 u70 70),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2991,(R (R Z6969 u70 70) u118 118),Z2991,Z2991⟩⟩,⟨⟨Z483,(R (R Z4454 u48 48) u112 112),Z483,Z483⟩,⟨(R Z1335 u94 94),(R Z5514 u106 106),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2241,(R Z6437 u116 116),Z2241,Z2241⟩,⟨(R u127 Z3153 127),Z7081,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z694,(R (R Z4894 u48 48) u112 112),Z694,Z694⟩,⟨Z1493,(R Z5716 u36 36),Z1493,Z1493⟩,⟨(R u49 Z2511 49),(R Z6708 u116 116),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3299 127),(R Z7236 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3632,(R Z7584 u94 94),(R u34 (R u1 Z39 1) 34)⟩,⟨Z972,(R Z5059 u84 84),Z972,Z972⟩,⟨Z1885,(R (R Z5869 u48 48) u112 112),Z1885,Z1885⟩,⟨(R u127 Z2837 127),(R (R Z6890 u70 70) u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,Z3864,(R Z7841 u116 116),Z300⟩,⟨Z1257,(R Z5256 u84 84),Z1257,Z1257⟩,⟨Z2096,(R Z6159 u116 116),Z2096,Z2096⟩,⟨(R u63 Z3024 63),(R (R (R Z6990 u70 70) u94 94) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4634 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1377,(R Z5569 u106 106),Z1377,Z1377⟩,⟨Z2317,(R Z6512 u94 94),Z2317,Z2317⟩,⟨Z3199,(R Z7123 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4926 u76 76) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1512,(R (R Z5749 u48 48) u112 112),Z1512,Z1512⟩,⟨(R u113 Z2535 113),(R (R Z6729 u70 70) u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3412,(R Z7281 u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3690,(R Z7638 u94 94),(R u1 Z101 1)⟩,⟨(R u22 Z1027 22),(R Z5138 u36 36),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1922,(R Z5987 u94 94),Z1922,Z1922⟩,⟨(R Z2881 u24 24),(R Z6912 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z353,(R (R Z4034 u48 48) u112 112),Z353,Z353⟩,⟨Z1289,(R Z5282 u84 84),Z1289,Z1289⟩,⟨(R u34 Z2141 34),(R Z6223 u116 116),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3073,(R (R Z7029 u70 70) u118 118),Z3073,Z3073⟩⟩,⟨⟨Z586,(R (R (R Z4747 u48 48) u76 76) u112 112),Z586,Z586⟩,⟨Z1401,(R (R Z5621 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2348,(R Z6595 u118 118),Z2348,Z2348⟩,⟨(R u63 Z3237 63),(R Z7168 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4970 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5787 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R (R Z2593 u98 98) u116 116) u118 118),Z6759,(R (R (R Z2593 u98 98) u116 116) u118 118),(R (R (R Z2593 u98 98) u116 116) u118 118)⟩,⟨Z3462,(R Z7321 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z158,Z3745,(R Z7687 u118 118),Z158⟩,⟨(R u22 Z1094 22),(R (R Z5183 u48 48) u112 112),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u34 Z1943 34),(R Z6054 u70 70),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R u113 Z2956 113),(R Z6933 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4212 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1305,(R Z5310 u84 84),Z1305,Z1305⟩,⟨Z2210,(R Z6286 u118 118),Z2210,Z2210⟩,⟨Z3110,Z7048,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z648 79),(R Z4828 u36 36),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1424,(R (R Z5659 u48 48) u112 112),Z1424,Z1424⟩,⟨Z2384,Z6672,Z2384,Z2384⟩,⟨(R u127 Z3259 127),Z7193,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4999 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u36 36),(R (R Z5812 u48 48) u112 112),(R (R u34 (R Z1735 u33 33) 34) u36 36),(R (R u34 (R Z1735 u33 33) 34) u36 36)⟩,⟨Z2665,(R Z6791 u118 118),Z2665,Z2665⟩,⟨Z3528,(R Z7390 u118 118),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R Z7458 u116 116),(R u65 Z25 65)⟩,⟨Z937,(R Z5033 u76 76),Z937,Z937⟩,⟨Z1815,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1815,Z1815⟩,⟨(R u22 Z2766 22),Z6874,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3829,(R (R Z7794 u116 116) u118 118),(R u65 Z232 65)⟩,⟨(R u88 Z1216 88),(R (R Z5237 u36 36) u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u40 Z2033 40),Z6120,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z3002,(R Z6974 u70 70),Z3002,Z3002⟩⟩,⟨⟨Z502,(R (R Z4498 u48 48) u112 112),Z502,Z502⟩,⟨(R Z1339 u94 94),(R Z5532 u36 36),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2252,Z6448,Z2252,Z2252⟩,⟨(R u127 Z3164 127),Z7102,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z704,(R (R Z4904 u76 76) u84 84),Z704,Z704⟩,⟨(R Z1497 u94 94),Z5724,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2518 49),(R Z6713 u70 70),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,(R Z7243 u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3639,(R Z7603 u118 118),(R u1 Z43 1)⟩,⟨Z979,(R Z5065 u84 84),Z979,Z979⟩,⟨(R Z1894 u33 33),Z5883,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u127 Z2847 127),(R Z6897 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3874,(R (R Z7846 u116 116) u118 118),(R u15 Z318 15)⟩,⟨Z1264,(R (R Z5261 u84 84) u106 106),Z1264,Z1264⟩,⟨(R Z2108 u33 33),Z6168,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u63 Z3037 63),(R (R Z7006 u70 70) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1388,(R (R Z5582 u48 48) u112 112),Z1388,Z1388⟩,⟨Z2328,(R (R Z6524 u94 94) u116 116),Z2328,Z2328⟩,⟨Z3203,(R Z7143 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z738 15),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1516,(R Z5758 u36 36),Z1516,Z1516⟩,⟨Z2541,Z6736,Z2541,Z2541⟩,⟨Z3432,(R Z7285 u118 118),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3703,(R Z7657 u116 116),(R u65 Z117 65)⟩,⟨(R Z1070 u86 86),Z5147,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u40 Z1927 40),Z6012,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u49 Z2917 49),(R Z6916 u70 70),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4116 u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1293,(R (R (R Z5288 u48 48) u84 84) u112 112),Z1293,Z1293⟩,⟨Z2146,Z6236,Z2146,Z2146⟩,⟨Z3086,(R Z7033 u70 70),Z3086,Z3086⟩⟩,⟨⟨Z590,(R Z4758 u36 36),Z590,Z590⟩,⟨Z1405,(R (R Z5628 u48 48) u112 112),Z1405,Z1405⟩,⟨Z2356,(R Z6619 u116 116),Z2356,Z2356⟩,⟨(R u63 Z3247 63),(R Z7172 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z758,(R Z4980 u76 76),Z758,Z758⟩,⟨Z1629,Z5794,Z1629,Z1629⟩,⟨(R u49 Z2597 49),Z6764,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3489,(R Z7340 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3765,(R Z7707 u94 94),(R Z166 u36 36)⟩,⟨(R (R u22 Z1100 22) u24 24),Z5190,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z6067 u70 70),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨Z2966,(R Z6938 u70 70),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z450 65),(R Z4242 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1311,Z5441,Z1311,Z1311⟩,⟨Z2217,(R Z6308 u94 94),Z2217,Z2217⟩,⟨(R Z3119 u116 116),Z7052,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4855 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5676 u48 48) u112 112),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6683 u118 118),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3264,(R Z7200 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5008 u48 48) u76 76) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1782,(R Z5817 u106 106),Z1782,Z1782⟩,⟨(R Z2672 u36 36),(R Z6818 u94 94),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3540,(R Z7397 u118 118),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3561,Z7426,(R u1 Z6 1)⟩,⟨(R u22 Z876 22),(R (R Z5015 u36 36) u76 76),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z5832 u48 48) u112 112),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u49 Z2707 49),(R Z6834 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3793,(R Z7722 u94 94),(R Z190 u84 84)⟩,⟨(R Z1153 u24 24),(R Z5220 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z1984 40),(R Z6084 u70 70),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2982,(R (R Z6944 u70 70) u118 118),Z2982,Z2982⟩⟩,⟨⟨Z471,(R Z4396 u106 106),Z471,Z471⟩,⟨Z1322,Z5479,Z1322,Z1322⟩,⟨Z2225,(R Z6344 u118 118),Z2225,Z2225⟩,⟨Z3124,(R Z7065 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z682,(R (R Z4872 u48 48) u112 112),Z682,Z682⟩,⟨Z1464,(R (R Z5702 u48 48) u112 112),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6695 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),Z7226,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,(R (R Z7486 u116 116) u118 118),(R u65 Z30 65)⟩,⟨Z960,(R (R (R Z5043 u48 48) u76 76) u112 112),Z960,Z960⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R Z5858 u48 48) u112 112),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨Z2774,(R (R Z6881 u116 116) u118 118),Z2774,Z2774⟩⟩,⟨⟨(R Z244 u70 70),Z3848,(R Z7817 u118 118),(R Z244 u70 70)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5245 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R (R u40 (R Z2052 u36 36) 40) u48 48),Z6140,(R (R u40 (R Z2052 u36 36) 40) u48 48),(R (R u40 (R Z2052 u36 36) 40) u48 48)⟩,⟨(R Z3014 u106 106),(R Z6981 u70 70),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4550,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1364,(R Z5552 u106 106),Z1364,Z1364⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6474,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3182,Z7112,Z3182,Z3182⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R (R Z4917 u48 48) u76 76) u112 112),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1504,(R Z5737 u106 106),Z1504,Z1504⟩,⟨(R u113 Z2528 113),(R Z6719 u70 70),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3351,(R Z7262 u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3647,(R Z7625 u118 118),(R u65 Z69 65)⟩,⟨Z990,Z5106,Z990,Z990⟩,⟨Z1906,(R Z5955 u70 70),Z1906,Z1906⟩,⟨Z2859,(R Z6902 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z335 79),Z3880,(R (R Z7852 u116 116) u118 118),(R u79 Z335 79)⟩,⟨Z1274,(R (R (R Z5270 u36 36) u84 84) u106 106),Z1274,Z1274⟩,⟨(R Z2133 u106 106),(R Z6192 u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3056 127),(R (R Z7013 u70 70) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z576,(R (R Z4710 u48 48) u112 112),Z576,Z576⟩,⟨Z1394,(R Z5601 u106 106),Z1394,Z1394⟩,⟨Z2340,(R Z6532 u94 94),Z2340,Z2340⟩,⟨(R Z3226 u94 94),(R Z7161 u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4954 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R (R Z5770 u36 36) u48 48) u106 106) u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6746 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3439,Z7295,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3724,Z7674,(R u65 Z129 65)⟩,⟨(R u22 Z1081 22),(R (R Z5161 u48 48) u112 112),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z1934,(R Z6031 u70 70),Z1934,Z1934⟩,⟨(R u113 Z2940 113),(R Z6923 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4146,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1298,(R (R Z5296 u84 84) u106 106),Z1298,Z1298⟩,⟨Z2152,Z6260,Z2152,Z2152⟩,⟨Z3095,Z7038,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4777 u84 84) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1410,(R (R Z5647 u48 48) u112 112),Z1410,Z1410⟩,⟨Z2367,Z6656,Z2367,Z2367⟩,⟨(R u127 Z3252 127),Z7180,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4988 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u88 Z1652 88),(R Z5799 u106 106),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2633 113),(R Z6776 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3500,(R (R Z7351 u94 94) u118 118),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3575,(R Z7435 u94 94),(R (R u1 Z18 1) u33 33)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z5020 u36 36) u76 76),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1799,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1799,Z1799⟩,⟨(R u113 Z2743 113),(R Z6838 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z194,Z3800,(R Z7726 u94 94),Z194⟩,⟨(R u88 Z1159 88),(R Z5226 u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2019,(R (R Z6095 u70 70) u118 118),Z2019,Z2019⟩,⟨Z2988,(R Z6962 u70 70),Z2988,Z2988⟩⟩,⟨⟨Z480,Z4422,Z480,Z480⟩,⟨Z1329,(R (R Z5499 u48 48) u112 112),Z1329,Z1329⟩,⟨Z2237,Z6416,Z2237,Z2237⟩,⟨(R u63 Z3140 63),(R Z7071 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z690,(R Z4887 u106 106),Z690,Z690⟩,⟨Z1490,(R Z5708 u36 36),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6703 u116 116) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3294 127),Z7232,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,Z7577,(R u1 Z36 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5052 u48 48) u76 76) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,(R (R Z5864 u48 48) u112 112),Z1871,Z1871⟩,⟨(R u63 Z2826 63),(R Z6886 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u22 Z263 22),Z3861,(R Z7837 u116 116),(R u22 Z263 22)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5250 u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2084,Z6152,Z2084,Z2084⟩,⟨Z3018,(R (R Z6987 u70 70) u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4608 u48 48) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1371,Z5561,Z1371,Z1371⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6492,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3195,(R Z7119 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4923 u76 76) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u22 Z1509 22),Z5744,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2532 113),(R Z6726 u70 70),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,Z7278,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3663,(R Z7632 u118 118),(R u1 Z91 1)⟩,⟨(R Z996 u24 24),(R Z5128 u36 36),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z1918,Z5980,Z1918,Z1918⟩,⟨Z2870,(R Z6908 u70 70),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z344 79),Z3885,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1286,(R Z5277 u84 84),Z1286,Z1286⟩,⟨(R u34 Z2138 34),Z6212,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R u127 Z3063 127),(R (R Z7025 u70 70) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z581,(R Z4733 u76 76),Z581,Z581⟩,⟨Z1398,(R Z5608 u36 36),Z1398,Z1398⟩,⟨Z2344,Z6588,Z2344,Z2344⟩,⟨(R u63 Z3232 63),(R Z7165 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4967 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5783 u36 36) u48 48) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),Z6752,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3455,(R Z7304 u116 116),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z146,Z3738,(R Z7680 u118 118),Z146⟩,⟨(R u22 Z1085 22),(R Z5176 u106 106),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u40 Z1940 40),(R Z6038 u70 70),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2952 113),(R (R Z6929 u70 70) u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4202 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1302,(R (R (R Z5307 u48 48) u84 84) u112 112),Z1302,Z1302⟩,⟨(R u34 Z2156 34),Z6276,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨Z3101,Z7044,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z645 79),Z4817,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1414,(R Z5653 u36 36),Z1414,Z1414⟩,⟨(R Z2374 u48 48),(R Z6664 u116 116),(R Z2374 u48 48),(R Z2374 u48 48)⟩,⟨(R u127 Z3256 127),(R Z7186 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4992 u36 36) u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5803 u48 48) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2645 u116 116),Z6784,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3510,(R Z7385 u116 116),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3582,(R (R Z7441 u94 94) u116 116),(R u65 Z22 65)⟩,⟨(R Z915 u86 86),(R Z5026 u76 76),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1812,(R Z5845 u106 106),Z1812,Z1812⟩,⟨(R u22 Z2757 22),Z6870,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3823,(R (R (R Z7730 u94 94) u116 116) u118 118),(R u1 Z201 1)⟩,⟨Z1167,(R Z5234 u84 84),Z1167,Z1167⟩,⟨(R Z2027 u104 104),Z6104,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2992,(R Z6970 u70 70),Z2992,Z2992⟩⟩,⟨⟨Z484,Z4458,Z484,Z484⟩,⟨(R Z1336 u94 94),(R (R Z5517 u48 48) u112 112),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2242,(R Z6440 u116 116),Z2242,Z2242⟩,⟨(R u127 Z3154 127),Z7095,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z695,(R (R Z4898 u48 48) u112 112),Z695,Z695⟩,⟨(R Z1494 u94 94),(R (R Z5721 u48 48) u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2514 49),(R Z6710 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3316 u112 112),Z7237,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R (R Z7585 u94 94) u116 116),(R u1 Z40 1)⟩,⟨Z973,(R Z5061 u84 84),Z973,Z973⟩,⟨Z1886,(R (R Z5870 u48 48) u112 112),Z1886,Z1886⟩,⟨(R u127 Z2840 127),(R Z6892 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3866,(R Z7842 u118 118),(R u15 Z308 15)⟩,⟨Z1259,(R Z5257 u84 84),Z1259,Z1259⟩,⟨(R Z2104 u33 33),(R Z6160 u116 116),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u63 Z3025 63),(R (R Z6991 u70 70) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4636 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1381,(R (R Z5573 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2318,(R Z6516 u94 94),Z2318,Z2318⟩,⟨Z3200,(R (R Z7125 u94 94) u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1513,(R Z5753 u36 36),Z1513,Z1513⟩,⟨(R u113 Z2536 113),(R Z6730 u70 70),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3417,Z7282,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3691,(R (R Z7640 u94 94) u116 116),(R u1 Z104 1)⟩,⟨Z1063,(R Z5141 u106 106),Z1063,Z1063⟩,⟨Z1923,(R Z5988 u94 94),Z1923,Z1923⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z6913 u70 70),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4056 u76 76) u84 84),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1290,(R Z5283 u84 84),Z1290,Z1290⟩,⟨Z2143,(R Z6224 u116 116),Z2143,Z2143⟩,⟨Z3080,(R Z7030 u70 70),Z3080,Z3080⟩⟩,⟨⟨Z587,(R Z4749 u76 76),Z587,Z587⟩,⟨Z1402,Z5622,Z1402,Z1402⟩,⟨Z2353,(R Z6596 u118 118),Z2353,Z2353⟩,⟨(R u63 Z3239 63),Z7169,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4972 u76 76) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1606,(R Z5789 u106 106),Z1606,Z1606⟩,⟨Z2594,Z6760,Z2594,Z2594⟩,⟨Z3463,(R Z7330 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3746,(R (R Z7702 u94 94) u116 116),(R Z163 u36 36)⟩,⟨(R u22 Z1095 22),(R (R Z5187 u48 48) u112 112),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R Z6056 u70 70),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨(R u113 Z2958 113),(R Z6934 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4234 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1306,(R Z5311 u84 84),Z1306,Z1306⟩,⟨Z2211,(R Z6288 u118 118),Z2211,Z2211⟩,⟨Z3113,Z7049,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z656 79),(R Z4831 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1427,Z5661,Z1427,Z1427⟩,⟨Z2394,Z6675,Z2394,Z2394⟩,⟨(R u127 Z3260 127),Z7197,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5000 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R Z5813 u48 48) u112 112),(R (R u34 (R Z1736 u33 33) 34) u36 36),(R (R u34 (R Z1736 u33 33) 34) u36 36)⟩,⟨(R Z2668 u36 36),(R Z6807 u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3531,Z7391,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,(R Z7459 u118 118),(R u65 Z26 65)⟩,⟨Z938,(R (R (R (R Z5038 u48 48) u76 76) u106 106) u112 112),Z938,Z938⟩,⟨Z1817,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1817,Z1817⟩,⟨Z2767,(R Z6875 u116 116),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z233 65),Z3830,(R Z7796 u118 118),(R u65 Z233 65)⟩,⟨(R u88 Z1217 88),(R Z5238 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u40 Z2034 40),Z6123,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z3004,(R Z6977 u70 70),Z3004,Z3004⟩⟩,⟨⟨(R Z506 u76 76),Z4502,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1340 u94 94),Z5533,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2258,(R Z6452 u94 94),Z2258,Z2258⟩,⟨(R u127 Z3165 127),(R Z7104 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z710,(R Z4907 u76 76),Z710,Z710⟩,⟨Z1499,(R (R Z5728 u48 48) u112 112),Z1499,Z1499⟩,⟨(R u49 (R Z2524 u33 33) 49),(R Z6714 u70 70),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3324,(R Z7244 u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3641,(R Z7610 u118 118),(R u34 (R u1 Z44 1) 34)⟩,⟨Z980,(R (R (R Z5069 u48 48) u84 84) u112 112),Z980,Z980⟩,⟨Z1899,Z5918,Z1899,Z1899⟩,⟨(R u127 Z2849 127),(R (R Z6898 u70 70) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3875,(R Z7847 u116 116),(R u15 Z320 15)⟩,⟨Z1265,(R (R (R Z5264 u48 48) u84 84) u112 112),Z1265,Z1265⟩,⟨Z2121,Z6172,Z2121,Z2121⟩,⟨(R u127 Z3045 127),(R (R Z7007 u70 70) u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4660 u48 48) u106 106) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1389,(R (R Z5583 u48 48) u112 112),Z1389,Z1389⟩,⟨Z2329,(R (R Z6525 u94 94) u118 118),Z2329,Z2329⟩,⟨Z3209,(R Z7150 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R (R Z4933 u48 48) u76 76) u84 84) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u22 Z1517 22),(R Z5759 u36 36),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2542 49),(R Z6737 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3433,(R Z7287 u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3704,(R Z7658 u118 118),(R u65 Z118 65)⟩,⟨(R Z1071 u86 86),(R Z5148 u36 36),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 Z1928 40),Z6016,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u49 Z2920 49),(R Z6917 u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4121 u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1294,(R Z5289 u84 84),Z1294,Z1294⟩,⟨(R u34 Z2147 34),Z6244,(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨Z3087,(R (R (R Z7034 u70 70) u116 116) u118 118),Z3087,Z3087⟩⟩,⟨⟨Z591,(R Z4761 u106 106),Z591,Z591⟩,⟨Z1406,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1406,Z1406⟩,⟨Z2357,(R Z6620 u116 116),Z2357,Z2357⟩,⟨(R u127 Z3248 127),Z7173,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4981 u36 36) u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1630 u24 24),Z5795,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2598 49),Z6767,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,(R Z7341 u118 118),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3767,(R (R Z7709 u94 94) u116 116),(R Z167 u36 36)⟩,⟨(R (R u22 Z1102 22) u24 24),Z5192,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R (R (R Z1975 u70 70) u98 98) u118 118),(R Z6068 u70 70),(R (R (R Z1975 u70 70) u98 98) u118 118),(R (R (R Z1975 u70 70) u98 98) u118 118)⟩,⟨Z2976,(R Z6940 u70 70),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z452 65),(R Z4248 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1314,(R Z5464 u36 36),Z1314,Z1314⟩,⟨Z2218,Z6316,Z2218,Z2218⟩,⟨Z3120,Z7055,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z660 79),(R Z4859 u36 36),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5679,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2398 u112 112),(R Z6684 u118 118),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3265 63),Z7215,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5010 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1783,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1783,Z1783⟩,⟨(R Z2673 u36 36),Z6824,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3553,(R Z7412 u94 94),Z3553,Z3553⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34154 ok34154)
