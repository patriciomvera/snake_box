import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s29597 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457393) (lf 118760409694246) (lf 90117)) (node (lf 3691372583) (lf 927820693310210064) (lf 3691372583) (lf 3691372583)) (node (lf 129207314800843) (lf 864790092555223092) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880275) (lf 1099008059235991647) (lf 16577880275) (lf 16577880275))) (node (node (lf 1138699) (lf 107214597963800) (lf 945863679390810172) (lf 1138699)) (node (lf 8929043885775664726162) (lf 8265123208911926280208) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 102262635135034) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020102025499227553852) (lf 7748542312855034740744) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 3422724115) (lf 107214463991860) (lf 3422724115) (lf 3422724115)) (node (lf 4362543129) (lf 119852807913496) (lf 4362543129) (lf 4362543129)) (node (lf 1585337444088922192) (lf 9298239987019668127816) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3326221) (lf 9002812830075578630164) (lf 3326221) (lf 3326221))) (node (node (lf 8043618171440365453450) (lf 109964249694280) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 1134992876326518812) (lf 1630403) (lf 1630403)) (node (lf 8255283307) (lf 666609717040283660) (lf 8255283307) (lf 8255283307)) (node (lf 3178821) (lf 118759604289572) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204363) (lf 3391869) (lf 828755793951522858) (lf 1204363)) (node (lf 58827831894059) (lf 702640714760290320) (lf 58827831894059) (lf 58827831894059)) (node (lf 61028197556295) (lf 1135006070466052148) (lf 61028197556295) (lf 61028197556295)) (node (lf 112434676557187077582389300) (lf 9002677715489687502856) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9887580933094851559428) (lf 13087211544) (lf 7748542345840383574084) (lf 9887580933094851559428)) (node (lf 64325524332597) (lf 1134992876326060056) (lf 64325524332597) (lf 64325524332597)) (node (lf 8191327264458147414166) (lf 927847081992372288) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007711) (lf 118756651335692) (lf 1007711) (lf 1007711))) (node (node (lf 29139004497941) (lf 107214598209590) (lf 29139004497941) (lf 29139004497941)) (node (lf 94905178124558541550665770) (lf 138546787581976) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1876163) (lf 1080977168320561230) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 7748524305053594992660) (lf 3375389) (lf 3375389))) (node (node (lf 720662262378037388) (lf 1135020368882270286) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687948871) (lf 8264952088618760306734) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941613) (lf 105015708942372) (lf 1941613) (lf 1941613)) (node (lf 3359055) (lf 1062957271447273508) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9463472261) (lf 107212047581200) (lf 1098976173398392882) (lf 9463472261)) (node (lf 61026049810471) (lf 8264961079325340647440) (lf 61026049810471) (lf 61026049810471)) (node (lf 62127843434569) (lf 864791192066850870) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147479) (lf 74770817531912) (lf 8121147479) (lf 8121147479))) (node (node (lf 1140973579) (lf 107212853379100) (lf 118760544010310) (lf 1140973579)) (node (lf 134152768102548) (lf 864791188308672536) (lf 134152768102548) (lf 134152768102548)) (node (lf 12765696389844703002650) (lf 8265123235300205346880) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 9445859000902036996286) (lf 972885281047347212) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3691192343) (lf 963877535123947578) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860085) (lf 8855256896282189807644) (lf 68723570860085) (lf 68723570860085)) (node (lf 827429) (lf 8855419057754612645974) (lf 827429) (lf 827429)) (node (lf 3162411) (lf 97859890626596) (lf 3162411) (lf 3162411))) (node (node (lf 1269903) (lf 117660831383638) (lf 1269903) (lf 1269903)) (node (lf 8486466157489704943750) (lf 900815591039369262) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 882798991828877354) (lf 1957999) (lf 1957999)) (node (lf 3539285) (lf 1099008059235991588) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1140924423) (lf 963877532305375248) (lf 7748515317645549535288) (lf 1140924423)) (node (lf 16174817425) (lf 8855337954478412857360) (lf 16174817425) (lf 16174817425)) (node (lf 63228026200147) (lf 981884782378696758) (lf 63228026200147) (lf 63228026200147)) (node (lf 8255135803) (lf 828737102253850632) (lf 8255135803) (lf 8255135803))) (node (node (lf 1187857) (lf 878307492130979886) (lf 1187857) (lf 1187857)) (node (lf 35737953558581) (lf 1080969471201902616) (lf 35737953558581) (lf 35737953558581)) (node (lf 1794205) (lf 963880277192114248) (lf 1794205) (lf 1794205)) (node (lf 17248952513) (lf 118757188206612) (lf 17248952513) (lf 17248952513))) (node (node (lf 10330428900450345598984) (lf 107215269298240) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564847) (lf 7600959364060951412764) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 1135039055815180400) (lf 16577781959) (lf 16577781959)) (node (lf 3473719) (lf 1062942977795899428) (lf 3473719) (lf 3473719))) (node (node (lf 6510092321) (lf 123156242038880) (lf 6510092321) (lf 6510092321)) (node (lf 110514207752328) (lf 9298239972726016966702) (lf 110514207752328) (lf 110514207752328)) (node (lf 16040714415) (lf 909835982755938374) (lf 16040714415) (lf 16040714415)) (node (lf 3473761) (lf 882806686598234150) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 155659) (lf 3277173) (lf 945866977925742630) (lf 155659)) (node (lf 2617548809) (lf 1008885487810838544) (lf 2617548809) (lf 2617548809)) (node (lf 13624713357) (lf 8265042163909842763828) (lf 13624713357) (lf 13624713357)) (node (lf 16309182643) (lf 6567671468958578475016) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033271307) (lf 107215269134360) (lf 118760812396604) (lf 5033271307)) (node (lf 33538930286643) (lf 9298167898639304491024) (lf 33538930286643) (lf 33538930286643)) (node (lf 1761367) (lf 981886981401952314) (lf 1761367) (lf 1761367)) (node (lf 16980599021) (lf 666609713080860684) (lf 16980599021) (lf 16980599021))) (node (node (lf 10134659219) (lf 1080962874132037667) (lf 10134659219) (lf 10134659219)) (node (lf 106115288719541) (lf 981902372551442456) (lf 106115288719541) (lf 106115288719541)) (node (lf 12987084341976450596896) (lf 1080977167783460942) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3457297) (lf 7748461254658811691028) (lf 3457297) (lf 3457297))) (node (node (lf 33537050976269) (lf 109964249989192) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940565910847266882) (lf 963856090218020892) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7449960491) (lf 891789698409218060) (lf 7449960491) (lf 7449960491)) (node (lf 3342661) (lf 108856349261860) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 8707691958588081111082) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 8855220860888101011472) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644900102929432590) (lf 8265123228703135580212) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 112434676557187076642734132) (lf 828737101985251336) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1206980094371930116) (lf 878297595318222876) (lf 118760409792580) (lf 1206980094371930116)) (node (lf 33538661720085) (lf 900815587817930776) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709622509769) (lf 927847084408291392) (lf 123709622509769) (lf 123709622509769)) (node (lf 2105595) (lf 828739301008523276) (lf 2105595) (lf 2105595))) (node (node (lf 46732801187861) (lf 1008906383028650038) (lf 46732801187861) (lf 46732801187861)) (node (lf 138001260109995) (lf 8855220867485170778140) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 1008923970718318676) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 7748542319452104507412) (lf 3522845) (lf 3522845))) (node (node (lf 778273) (lf 123158389325908) (lf 778273) (lf 778273)) (node (lf 98531217821732469624815622) (lf 8264961095818015064110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1639378441399517284) (lf 6375997476) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3244369) (lf 945866977925742628) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221601413) (lf 810737552788455440) (lf 972885283597484082) (lf 13221601413)) (node (lf 11142328850567594852366) (lf 9297996761853464100880) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843434513) (lf 8855337975369133785142) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880279) (lf 118756382916616) (lf 16577880279) (lf 16577880279))) (node (node (lf 3154239499) (lf 1008895937198424092) (lf 118760812445770) (lf 3154239499)) (node (lf 93696104730989123407855654) (lf 1080963973643681816) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16846119123) (lf 1008911877701107776) (lf 16846119123) (lf 16846119123)) (node (lf 8658067553) (lf 118756651696140) (lf 8658067553) (lf 8658067553))) (node (node (lf 5838659591) (lf 1008913531397734458) (lf 5838659591) (lf 5838659591)) (node (lf 68723839311901) (lf 837755298235498524) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 1008923972329013334) (lf 7852564549) (lf 7852564549)) (node (lf 3326251) (lf 111055640772644) (lf 3326251) (lf 3326251))) (node (node (lf 1564823) (lf 1008926176385433690) (lf 1564823) (lf 1564823)) (node (lf 5436416071) (lf 981880382318870574) (lf 5436416071) (lf 5436416071)) (node (lf 7449960495) (lf 118759201955890) (lf 7449960495) (lf 7449960495)) (node (lf 3490135) (lf 882798990016725030) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1677860873) (lf 1080943082922598416) (lf 891813886658396216) (lf 1677860873)) (node (lf 63225878470707) (lf 8265069165716397735952) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438020456222074355730) (lf 7379562422871689527354) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980598971) (lf 9002839845076273135624) (lf 16980598971) (lf 16980598971))) (node (node (lf 82209907356971112272592904) (lf 963877534318641198) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 4362543159) (lf 109956800512024) (lf 4362543159) (lf 4362543159)) (node (lf 2072733) (lf 109959216529480) (lf 2072733) (lf 2072733)) (node (lf 3187075) (lf 828743699055034388) (lf 3187075) (lf 3187075))) (node (node (lf 6107144219) (lf 981891934036115520) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268288241696) (lf 8265042150715703230492) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 991335) (lf 105015709261880) (lf 991335) (lf 991335)) (node (lf 3506491) (lf 882803388063301668) (lf 3506491) (lf 3506491))) (node (node (lf 12953329809) (lf 131952335061104) (lf 12953329809) (lf 12953329809)) (node (lf 58829979639883) (lf 8264961099116549947444) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380161132323242064) (lf 1098987168514957382) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3162467) (lf 118759604289574) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 134148203872294) (lf 1138821)) (node (lf 319497) (lf 6641530507245635469328) (lf 319497) (lf 319497)) (node (lf 1613965) (lf 927840484922605620) (lf 1613965) (lf 1613965)) (node (lf 66528306159701) (lf 666607514191822856) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11476787339) (lf 117660831105048) (lf 129756868476988) (lf 11476787339)) (node (lf 33538661834789) (lf 783712100156669976) (lf 33538661834789) (lf 33538661834789)) (node (lf 12618104422856248672278) (lf 1135009369001230394) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549869) (lf 76968364376076) (lf 16980549869) (lf 16980549869))) (node (node (lf 12013723795) (lf 107214464286772) (lf 12013723795) (lf 12013723795)) (node (lf 12886417588) (lf 1008926169741606936) (lf 12886417588) (lf 12886417588)) (node (lf 876645) (lf 8265105228598277226574) (lf 876645) (lf 876645)) (node (lf 3293461) (lf 118757188403220) (lf 3293461) (lf 3293461))) (node (node (lf 10478020867438799962124) (lf 981897981551394894) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11953940565910645915652) (lf 8855446047466539712540) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726091) (lf 1062926485121916940) (lf 15906726091) (lf 15906726091)) (node (lf 3260743) (lf 14496006180) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 3473791) (lf 945849385739747370) (lf 2483101701)) (node (lf 15772115115) (lf 7379508356586416799760) (lf 15772115115) (lf 15772115115)) (node (lf 131405532717199) (lf 9298167918430513791028) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135041812513980596) (lf 909801896485879816) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537279629) (lf 878301993364799516) (lf 9002956971651933814852) (lf 10537279629)) (node (lf 101716973740181) (lf 95665565057048) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564376776) (lf 1008911876090396736) (lf 14564376776) (lf 14564376776)) (node (lf 2105535) (lf 76971182964748) (lf 2105535) (lf 2105535))) (node (node (lf 810733704834072708) (lf 107214598504502) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126004372998078634) (lf 7379508363183486566428) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925283) (lf 119854821228628) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 118757188567060) (lf 3490079) (lf 3490079))) (node (node (lf 188431) (lf 131954482479188) (lf 188431) (lf 188431)) (node (lf 127008023060679) (lf 8855274920576303972398) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941739) (lf 129749620613156) (lf 1941739) (lf 1941739)) (node (lf 3162451) (lf 115454224498724) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4765048839) (lf 878304191582781456) (lf 891813885987225656) (lf 4765048839)) (node (lf 1071961176664260750) (lf 8265006115321614434320) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192721) (lf 1008906378532257846) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577650871) (lf 7453250292487068925960) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731956871) (lf 89620667629596) (lf 1062968272872112202) (lf 9731956871)) (node (lf 135802102669491) (lf 1080966172666970136) (lf 135802102669491) (lf 135802102669491)) (node (lf 16846119067) (lf 1135012667536113728) (lf 16846119067) (lf 16846119067)) (node (lf 8658034753) (lf 801722100888141844) (lf 8658034753) (lf 8658034753))) (node (node (lf 12282159239) (lf 107214866939962) (lf 12282159239) (lf 12282159239)) (node (lf 11658900736126696718364) (lf 9297996768450533867548) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15906676933) (lf 8855446081551400173658) (lf 15906676933) (lf 15906676933)) (node (lf 3506479) (lf 134148203528228) (lf 3506479) (lf 3506479))) (node (node (lf 2214830097) (lf 119854821228579) (lf 2214830097) (lf 2214830097)) (node (lf 44535120437257) (lf 1135002771931168814) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194347) (lf 107758515421244) (lf 16175194347) (lf 16175194347)) (node (lf 3440987) (lf 828760191729549350) (lf 3440987) (lf 3440987)))) (node (node (node (lf 110510650499207) (lf 107212048367632) (lf 1062950674377605176) (lf 110510650499207)) (node (lf 100617462112403) (lf 981863889644453904) (lf 100617462112403) (lf 100617462112403)) (node (lf 1089990970954113218) (lf 8855301948771138011194) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846119099) (lf 1098953083654209544) (lf 16846119099) (lf 16846119099))) (node (node (lf 10035389081661512712200) (lf 1080959579020197934) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 8120639543) (lf 109959216431128) (lf 8120639543) (lf 8120639543)) (node (lf 778331) (lf 8265123239698251857992) (lf 778331) (lf 778331)) (node (lf 3285391) (lf 945837291111497748) (lf 3285391) (lf 3285391))) (node (node (lf 10537361547) (lf 1080971125838446656) (lf 10537361547) (lf 10537361547)) (node (lf 17248559289) (lf 927827290783072284) (lf 17248559289) (lf 17248559289)) (node (lf 991333) (lf 666607518017028104) (lf 991333) (lf 991333)) (node (lf 3350935) (lf 1062947375842476068) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 138549404860536) (lf 1335331) (lf 1335331)) (node (lf 12175328513094792527882) (lf 7379535397975390371892) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1990771) (lf 1098989367538040895) (lf 1990771) (lf 1990771)) (node (lf 3309929) (lf 111055640952870) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 134154915053606) (lf 1138823)) (node (lf 466953) (lf 7600761199080276983824) (lf 466953) (lf 466953)) (node (lf 1695823) (lf 9298086853637220974644) (lf 1695823) (lf 1695823)) (node (lf 68727597867061) (lf 666607517010395144) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624500363) (lf 131948911812632) (lf 972886384317087812) (lf 13624500363)) (node (lf 64324987412517) (lf 927827290380009496) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441649815) (lf 8265042170506912530496) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056879) (lf 882782497342259212) (lf 1056879) (lf 1056879))) (node (node (lf 14161436819) (lf 878304194132918326) (lf 14161436819) (lf 14161436819)) (node (lf 33539064422427) (lf 123153356161048) (lf 33539064422427) (lf 33539064422427)) (node (lf 106994141370981130044981282) (lf 9298140911126400680014) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 882786896194338836) (lf 3424537) (lf 3424537))) (node (node (lf 10537361549) (lf 1080977173353726030) (lf 10537361549) (lf 10537361549)) (node (lf 1026930679425286276) (lf 9298239962830412316700) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846250187) (lf 118757188689940) (lf 16846250187) (lf 16846250187)) (node (lf 3195211) (lf 909834881834975268) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630618117) (lf 89620667195420) (lf 7231952437086679138354) (lf 4630618117)) (node (lf 1941675) (lf 8855247882485865283600) (lf 1941675) (lf 1941675)) (node (lf 1071978770998050958) (lf 837769591886659638) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 138554908639412) (lf 1062924286098178056) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10537246853) (lf 900805692213452828) (lf 909835981749305414) (lf 10537246853)) (node (lf 101167217918100) (lf 927840484519739416) (lf 101167217918100) (lf 101167217918100)) (node (lf 67626072694859) (lf 8043744292016778559552) (lf 67626072694859) (lf 67626072694859)) (node (lf 2023663) (lf 882782497342455820) (lf 2023663) (lf 2023663))) (node (node (lf 810733704834072708) (lf 878307492936286266) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738222026805) (lf 8855247889082935050268) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876069) (lf 131949449314388) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 9002956945263654748180) (lf 3260709) (lf 3260709))) (node (node (lf 1319063) (lf 138551552344148) (lf 1319063) (lf 1319063)) (node (lf 8486466157489772093634) (lf 900815588623450158) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1974509) (lf 6375997478) (lf 1974509) (lf 1974509)) (node (lf 3342675) (lf 1062964968028782628) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13355835527) (lf 927831143100301328) (lf 1062950674377441336) (lf 13355835527)) (node (lf 16174669969) (lf 7600959357463881646096) (lf 16174669969) (lf 16174669969)) (node (lf 12396716473473078771728) (lf 8043744286519220420662) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8389615723) (lf 7748434226463977652232) (lf 8389615723) (lf 8389615723))) (node (node (lf 11745222791) (lf 810743601377476654) (lf 129756868477008) (lf 11745222791)) (node (lf 9076653869361651925142) (lf 927847081589604376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843419) (lf 8265069196502723313736) (lf 1843419) (lf 1843419)) (node (lf 17249050865) (lf 891794094777729044) (lf 17249050865) (lf 17249050865))) (node (node (lf 84626873552489231146975240) (lf 900827140743299136) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516143) (lf 8265006121918684200988) (lf 516143) (lf 516143)) (node (lf 843847) (lf 9298239996915272777818) (lf 843847) (lf 843847)) (node (lf 3277107) (lf 909820588183601188) (lf 3277107) (lf 3277107))) (node (node (lf 4362346521) (lf 1135026963804553306) (lf 4362346521) (lf 4362346521)) (node (lf 110514274869385) (lf 981880384332185646) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943823) (lf 945863680263340100) (lf 16040943823) (lf 16040943823)) (node (lf 3318163) (lf 97861903990822) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900799099506311300) (lf 107212852920344) (lf 1098997068683182136) (lf 900799099506311300)) (node (lf 133603213631667) (lf 1134986279256752144) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056095482002) (lf 8855337977568157040698) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329366077) (lf 972885280778911752) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 720655664502898824) (lf 1135002774548742190) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023605) (lf 1008919572671741976) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827035) (lf 8855446071655795523656) (lf 1827035) (lf 1827035)) (node (lf 3178765) (lf 9002776801278559600660) (lf 3178765) (lf 3178765))) (node (node (lf 14698111123) (lf 107215269593152) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 927827293198991388) (lf 581699) (lf 581699)) (node (lf 991305) (lf 909801897895477256) (lf 991305) (lf 991305)) (node (lf 3473729) (lf 891813885987192868) (lf 3473729) (lf 3473729))) (node (node (lf 417827) (lf 819734300642705424) (lf 417827) (lf 417827)) (node (lf 15772278987) (lf 7379562419573154644020) (lf 15772278987) (lf 15772278987)) (node (lf 16577896691) (lf 1098993765584617535) (lf 16577896691) (lf 16577896691)) (node (lf 3260781) (lf 134148203708454) (lf 3260781) (lf 3260781)))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 1062957271447273510) (lf 155653)) (node (lf 3154436103) (lf 79170474541072) (lf 3154436103) (lf 3154436103)) (node (lf 8634058124478159274122) (lf 9298023803242437673012) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 5460866824533992112136) (lf 16577880243) (lf 16577880243))) (node (node (lf 1006739467) (lf 102265520603160) (lf 118760409694268) (lf 1006739467)) (node (lf 8929061900174174208146) (lf 981863891657768976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1531287650685304900) (lf 1135009369000935482) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 14020102025498824900668) (lf 118756383260680) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 5570207763) (lf 963877534721294388) (lf 5570207763) (lf 5570207763)) (node (lf 8120705081) (lf 123151745450008) (lf 8120705081) (lf 8120705081)) (node (lf 1585320401457250336) (lf 1135017065582624840) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375377) (lf 828743699323617300) (lf 3375377) (lf 3375377))) (node (node (lf 1286173) (lf 981894680869027912) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 8043744272225569259548) (lf 1663171) (lf 1663171)) (node (lf 7315742795) (lf 76972189581324) (lf 7315742795) (lf 7315742795)) (node (lf 3195205) (lf 1062950674377408548) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 3416479) (lf 7231952432688632627242) (lf 1597579)) (node (lf 10994520702000933650442) (lf 9297861653864642740240) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 61028197556239) (lf 8265105214304626065460) (lf 61028197556239) (lf 61028197556239)) (node (lf 112434676557187077582258228) (lf 74769341120520) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1206973497100812292) (lf 138549404860440) (lf 972888583340376132) (lf 1206973497100812292)) (node (lf 31339638464533) (lf 810743593928343576) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 8043708263219759530048) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 974959) (lf 1062926485121433612) (lf 974959) (lf 974959))) (node (node (lf 46731190542357) (lf 963877534855512118) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 7379481341585722294300) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 9298239990318203011150) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 8707754996888236507156) (lf 3391773) (lf 3391773))) (node (node (lf 270363) (lf 117660831105108) (lf 270363) (lf 270363)) (node (lf 98531217821735768226848834) (lf 8855247898978539700270) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13429788193594314408036) (lf 107758515421220) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3490127) (lf 1098986069003108388) (lf 3490127) (lf 3490127)))) (node (node (node (lf 10000343173) (lf 734172510832263184) (lf 7453367409167124955186) (lf 10000343173)) (node (lf 61026049810447) (lf 8855256889685120040976) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523123217) (lf 7600959378354602573878) (lf 44535523123217) (lf 44535523123217)) (node (lf 8121147447) (lf 882780298319020040) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973575) (lf 963877533110681628) (lf 1098987168514834502) (lf 1140973575)) (node (lf 1499191) (lf 900819985864507416) (lf 1499191) (lf 1499191)) (node (lf 12765696389844702937114) (lf 8855419045659984740416) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2105473) (lf 972886380558991372) (lf 2105473) (lf 2105473))) (node (node (lf 5838675991) (lf 981886984287633466) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860061) (lf 819740902141902876) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852630117) (lf 981902374564741206) (lf 7852630117) (lf 7852630117)) (node (lf 3244331) (lf 101158828163108) (lf 3244331) (lf 3244331))) (node (node (lf 1564827) (lf 1135024764781297750) (lf 1564827) (lf 1564827)) (node (lf 1646665) (lf 927837186387722286) (lf 1646665) (lf 1646665)) (node (lf 7584211023) (lf 118758665084970) (lf 7584211023) (lf 7584211023)) (node (lf 3359063) (lf 801734195516096550) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1677795335) (lf 981891930814890000) (lf 972885284000137272) (lf 1677795335)) (node (lf 131954281660560) (lf 900799098364952592) (lf 131954281660560) (lf 131954281660560)) (node (lf 102158438020456222141603906) (lf 8855446061760190873654) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980599027) (lf 7231952413996934955016) (lf 16980599027) (lf 16980599027))) (node (node (lf 44531361898509) (lf 927848737299611694) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825655861) (lf 105561169854488) (lf 3825655861) (lf 3825655861)) (node (lf 2072801) (lf 981894675970031688) (lf 2072801) (lf 2072801)) (node (lf 17248821441) (lf 1062930883167944724) (lf 17248821441) (lf 17248821441))) (node (node (lf 10330428900450345582600) (lf 963875884313002048) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1581121) (lf 900805693018800156) (lf 1581121) (lf 1581121)) (node (lf 135255904018630) (lf 105013293342740) (lf 135255904018630) (lf 135255904018630)) (node (lf 3506487) (lf 1098971775351734308) (lf 3506487) (lf 3506487))) (node (node (lf 10805813393) (lf 123158389522528) (lf 10805813393) (lf 10805813393)) (node (lf 118760746303624) (lf 1135002771931463726) (lf 118760746303624) (lf 118760746303624)) (node (lf 8855513644349823500462) (lf 118760544133190) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3490145) (lf 891813885987192870) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286739) (lf 3309941) (lf 118760812396582) (lf 286739)) (node (lf 319525) (lf 1080943082922508304) (lf 319525) (lf 319525)) (node (lf 1941707) (lf 8855337974269622157364) (lf 1941707) (lf 1941707)) (node (lf 9224480056519836713138) (lf 7231754255613330292744) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5033517067) (lf 113262784528408) (lf 14496170044) (lf 5033517067)) (node (lf 31339638579237) (lf 1080943083460100112) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426781003799) (lf 9298167921729048674362) (lf 65426781003799) (lf 65426781003799)) (node (lf 141304224719085) (lf 666609713215078412) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10403094675) (lf 1080962877555081268) (lf 10403094675) (lf 10403094675)) (node (lf 105565532897460) (lf 1008923970718318616) (lf 105565532897460) (lf 105565532897460)) (node (lf 17248821465) (lf 113257751412814) (lf 17248821465) (lf 17248821465)) (node (lf 3490065) (lf 8707691946493453205524) (lf 3490065) (lf 3490065))) (node (node (lf 85835946946058649289785356) (lf 1135017068199903304) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11953868501719538221060) (lf 8265123215508996046876) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7181262891) (lf 909804096918732812) (lf 7181262891) (lf 7181262891)) (node (lf 3162439) (lf 111055640952868) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 3383707) (lf 882798990016872490) (lf 1089541)) (node (lf 11745452171) (lf 783705508053106704) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644899552838074382) (lf 981883682867068980) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104664576181) (lf 74770817515528) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537246859) (lf 810737553593761820) (lf 1098986069003206724) (lf 10537246859)) (node (lf 64325524299813) (lf 95663149137944) (lf 64325524299813) (lf 64325524299813)) (node (lf 123159866687688) (lf 9298086860234290741312) (lf 123159866687688) (lf 123159866687688)) (node (lf 2105591) (lf 76969840787468) (lf 2105591) (lf 2105591))) (node (node (lf 83418980840616371454885892) (lf 1008913531129298998) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001260109979) (lf 783712105122873372) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892515) (lf 1080981565829988436) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 972888580119150612) (lf 3359007) (lf 3359007))) (node (node (lf 221207) (lf 131948912214051) (lf 221207) (lf 221207)) (node (lf 118211393167559) (lf 8855256906177794457646) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639378441600868452) (lf 115455096930340) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3260753) (lf 118760812396580) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221666949) (lf 819744752043212816) (lf 945853783786258482) (lf 13221666949)) (node (lf 11142328850567594819598) (lf 7379562399781945344016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192777) (lf 8265069186607118663734) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880247) (lf 1062924286098194440) (lf 16577880247) (lf 16577880247))) (node (node (lf 3154239495) (lf 1008913529384468508) (lf 1098989367538090058) (lf 3154239495)) (node (lf 93696104730989123407855638) (lf 100063611633688) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14698569883) (lf 9298167925027583557696) (lf 14698569883) (lf 14698569883)) (node (lf 8658067521) (lf 1062968268711362572) (lf 8658067521) (lf 8658067521))) (node (node (lf 5838921751) (lf 1080966176089964602) (lf 5838921751) (lf 5838921751)) (node (lf 68723570810909) (lf 8264979100320919928860) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564517) (lf 9298167937122211463254) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 5369020452) (lf 3359023) (lf 3359023))) (node (node (lf 1564815) (lf 1080983764853276707) (lf 1564815) (lf 1564815)) (node (lf 44535120453641) (lf 1008901980485746734) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927759) (lf 1062947375842844722) (lf 7449927759) (lf 7449927759)) (node (lf 3539287) (lf 909820588183601190) (lf 3539287) (lf 3539287)))) (node (node (node (lf 40133852274697) (lf 1080953530431176720) (lf 8707755016679445807160) (lf 40133852274697)) (node (lf 92487031301390908245950482) (lf 8855364976076177129488) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 133605361377491) (lf 7600923351756606799930) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315739) (lf 882780298319200264) (lf 16846315739) (lf 16846315739))) (node (node (lf 10035389073414974177288) (lf 981880387217866798) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 35737953558553) (lf 981894675969933336) (lf 35737953558553) (lf 35737953558553)) (node (lf 138553499271324) (lf 1135017065582329928) (lf 138553499271324) (lf 138553499271324)) (node (lf 3219847) (lf 81367887298580) (lf 3219847) (lf 3219847))) (node (node (lf 6107127827) (lf 1008911880586788928) (lf 6107127827) (lf 6107127827)) (node (lf 11806492703664705601568) (lf 8855337961075482624028) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 843849) (lf 107764958093380) (lf 843849) (lf 843849)) (node (lf 3178813) (lf 97861903990820) (lf 3178813) (lf 3178813))) (node (node (lf 15100813457) (lf 131954482544752) (lf 15100813457) (lf 15100813457)) (node (lf 50033081278475) (lf 8855256909476329340980) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194349) (lf 945866978798223434) (lf 16175194349) (lf 16175194349)) (node (lf 3309923) (lf 1062950674377408550) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 118761349333030) (lf 1204357)) (node (lf 3825508361) (lf 6862891436130552741904) (lf 3825508361) (lf 3825508361)) (node (lf 15906414733) (lf 8265069185507607035956) (lf 15906414733) (lf 15906414733)) (node (lf 68727329415253) (lf 666607515668217864) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 13624270987) (lf 119859854393368) (lf 134154915053628) (lf 13624270987)) (node (lf 33538661834773) (lf 837755296490422296) (lf 33538661834773) (lf 33538661834773)) (node (lf 12618104422856248573974) (lf 7600959383852160712768) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153060609606975724) (lf 765688905285795852) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14161207443) (lf 1135006073083625524) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 1080983764853276696) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 8855401038958056620110) (lf 942181) (lf 942181)) (node (lf 3326229) (lf 1098959680723976212) (lf 3326229) (lf 3326229))) (node (node (lf 10478020865789331144716) (lf 1008919577168183374) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15369576645) (lf 1008892086491807772) (lf 15369576645) (lf 15369576645)) (node (lf 15906726059) (lf 1098955282677751820) (lf 15906726059) (lf 15906726059)) (node (lf 3293511) (lf 129749620326436) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 3506559) (lf 1098971775352045610) (lf 4630585349)) (node (lf 15771984011) (lf 7600869285471334072336) (lf 15771984011) (lf 15771984011)) (node (lf 131405532684431) (lf 1080962874669400116) (lf 131405532684431) (lf 131405532684431)) (node (lf 138554908754100) (lf 74772159692808) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 10537279629) (lf 837759151358033948) (lf 1062968272469459012) (lf 10537279629)) (node (lf 134702591025331) (lf 819754091852234776) (lf 134702591025331) (lf 134702591025331)) (node (lf 123159866687688) (lf 1080969471202066496) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056439) (lf 118756651352076) (lf 2056439) (lf 2056439))) (node (node (lf 85771907383428) (lf 1135007172595253302) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126004372998078618) (lf 7600869292068403839004) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990851) (lf 1080987063388209236) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 1062930883168305172) (lf 3522847) (lf 3522847))) (node (node (lf 778263) (lf 10939727956) (lf 778263) (lf 778263)) (node (lf 118210990497927) (lf 7379562416274619760686) (lf 118210990497927) (lf 118210990497927)) (node (lf 16175177957) (lf 134148203995172) (lf 16175177957) (lf 16175177957)) (node (lf 3227987) (lf 14496170020) (lf 3227987) (lf 3227987)))) (node (node (node (lf 9597689991) (lf 864780748316999696) (lf 909828284765143096) (lf 9597689991)) (node (lf 1581231) (lf 8855301925681393827856) (lf 1581231) (lf 1581231)) (node (lf 12396716473473078771784) (lf 1080963973643927606) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1112522164304265398) (lf 765686708812726280) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 13892722831) (lf 107212853674012) (lf 1098997069891141706) (lf 13892722831)) (node (lf 135802102669463) (lf 102262634922008) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410684874907) (lf 927851480038883400) (lf 120410684874907) (lf 120410684874907)) (node (lf 8657969249) (lf 828743699055018004) (lf 8657969249) (lf 8657969249))) (node (node (lf 14429642887) (lf 1135009371618508858) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 7379562406379015110684) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 1008926171352268890) (lf 16443547845) (lf 16443547845)) (node (lf 3522863) (lf 828755793682972708) (lf 3522863) (lf 3522863))) (node (node (lf 4362346525) (lf 119857707155546) (lf 4362346525) (lf 4362346525)) (node (lf 4899512329) (lf 8855401021365870575662) (lf 4899512329) (lf 4899512329)) (node (lf 16175194343) (lf 111057050353724) (lf 16175194343) (lf 16175194343)) (node (lf 3473755) (lf 97860561813542) (lf 3473755) (lf 3473755)))) (node (node (node (lf 110510650499205) (lf 1134996725959720976) (lf 1098979471933440056) (lf 110510650499205)) (node (lf 133602945179827) (lf 1008885487811330064) (lf 133602945179827) (lf 133602945179827)) (node (lf 981902380672499858) (lf 864793391090106426) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9298289549712696230074) (lf 7305793433487435923464) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956873) (lf 1080971124630487086) (lf 9731956873) (lf 9731956873)) (node (lf 66524279136281) (lf 1135017065582231576) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 8855419050058031251528) (lf 778327) (lf 778327)) (node (lf 3293443) (lf 118757188222996) (lf 3293443) (lf 3293443))) (node (node (lf 12550643867) (lf 105561169854499) (lf 12550643867) (lf 12550643867)) (node (lf 1153027620231119008) (lf 8043708243428550230044) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8121098313) (lf 74773166325768) (lf 8121098313) (lf 8121098313)) (node (lf 3375425) (lf 1098976173398310948) (lf 3375425) (lf 3375425))) (node (node (lf 303139) (lf 138551552344184) (lf 303139) (lf 303139)) (node (lf 12175328519691862294538) (lf 8855274923874838855732) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679251) (lf 1098989367538212938) (lf 7852679251) (lf 7852679251)) (node (lf 3178861) (lf 5369200678) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 7231925411090868355114) (lf 1204359)) (node (lf 1333096278577676296) (lf 702640712344371216) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 44535523139655) (lf 1008905279020630068) (lf 44535523139655) (lf 44535523139655)) (node (lf 66528306045013) (lf 7748299118475156291592) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 7453250302387237781643) (lf 131952334995480) (lf 8707755023276515573828) (lf 7453250302387237781643)) (node (lf 64324987412501) (lf 1008892084880637976) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164807) (lf 8855337980866691924032) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056863) (lf 891789696731217932) (lf 1056863) (lf 1056863))) (node (node (lf 1220629) (lf 864791194952532022) (lf 1220629) (lf 1220629)) (node (lf 67624059232299) (lf 1135030259721961496) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892581) (lf 8855446074954330406990) (lf 1892581) (lf 1892581)) (node (lf 3473689) (lf 7748515297854340235284) (lf 3473689) (lf 3473689))) (node (node (lf 10805813397) (lf 113260637388878) (lf 10805813397) (lf 10805813397)) (node (lf 1630279) (lf 1134992876326813724) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 1062930883168428052) (lf 16846250155) (lf 16846250155)) (node (lf 3244363) (lf 107757508788260) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483200005) (lf 105564055560256) (lf 9002839868166017318962) (lf 2483200005)) (node (lf 1941645) (lf 810727105817378832) (lf 1941645) (lf 1941645)) (node (lf 1071978770998018190) (lf 8855274924974350483510) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2023543) (lf 1098953083654012936) (lf 2023543) (lf 2023543))) (node (node (lf 1155205) (lf 927831143905607708) (lf 7748542346939895201862) (lf 1155205)) (node (lf 134152768102578) (lf 1008905279020367896) (lf 134152768102578) (lf 134152768102578)) (node (lf 50033349713947) (lf 8265105220901695832128) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023615) (lf 118756651532300) (lf 2023615) (lf 2023615))) (node (node (lf 98966516703364) (lf 927843788759089210) (lf 98966516703364) (lf 98966516703364)) (node (lf 35738222026781) (lf 810733702887145500) (lf 35738222026781) (lf 35738222026781)) (node (lf 893029) (lf 1135039055815114836) (lf 893029) (lf 893029)) (node (lf 3309861) (lf 1062968269248233492) (lf 3309861) (lf 3309861))) (node (node (lf 1319055) (lf 981902379597906006) (lf 1319055) (lf 1319055)) (node (lf 7896134315035445444742) (lf 8043681231726390607918) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484325) (lf 14967046182) (lf 16980484325) (lf 16980484325)) (node (lf 3375445) (lf 1098993765584617508) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13355901063) (lf 927848735286345744) (lf 1098979471933276216) (lf 13355901063)) (node (lf 1581201) (lf 900799095949033488) (lf 1581201) (lf 1581201)) (node (lf 12396716473473078722576) (lf 8855401025763917086774) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8389615707) (lf 972875385174114312) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706439) (lf 878301994572759086) (lf 134154915053648) (lf 13892706439)) (node (lf 1107989974287310998) (lf 105558753935384) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16980386011) (lf 8855365006862502707272) (lf 16980386011) (lf 16980386011)) (node (lf 17249050849) (lf 909808493555646484) (lf 17249050849) (lf 17249050849))) (node (node (lf 10330320810210796666888) (lf 927847087293972544) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1581247) (lf 8855301932278463594524) (lf 1581247) (lf 1581247)) (node (lf 843815) (lf 1080987063925211232) (lf 843815) (lf 843815)) (node (lf 3326259) (lf 93463857414180) (lf 3326259) (lf 3326259))) (node (node (lf 6509830169) (lf 1135026965952036954) (lf 6509830169) (lf 6509830169)) (node (lf 119310502125705) (lf 8855446057362144362542) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943791) (lf 118760409915460) (lf 16040943791) (lf 16040943791)) (node (lf 3375457) (lf 1062947375842476070) (lf 3375457) (lf 3375457)))) (node (node (node (lf 109960357789828) (lf 95668450738200) (lf 891820483057057852) (lf 109960357789828)) (node (lf 133603213598867) (lf 8855401004873196158992) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158341) (lf 9298059835337991585850) (lf 64327135158341) (lf 64327135158341)) (node (lf 14020102025499227619436) (lf 9002893888271801679880) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1204243) (lf 1135014320159031342) (lf 1204243) (lf 1204243)) (node (lf 3825639449) (lf 1080977167783411736) (lf 3825639449) (lf 3825639449)) (node (lf 1827031) (lf 1008916275747618888) (lf 1827031) (lf 1827031)) (node (lf 3195149) (lf 6789203541226405904404) (lf 3195149) (lf 3195149))) (node (node (lf 12550627467) (lf 1135012670153392192) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 1008892084881096732) (lf 614467) (lf 614467)) (node (lf 13282196226605658701896) (lf 118756383383560) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3506497) (lf 909828284765110308) (lf 3506497) (lf 3506497))) (node (node (lf 1400995) (lf 837748699420622864) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 864790090139303988) (lf 13893197963) (lf 13893197963)) (node (lf 16846332147) (lf 1098993765584724050) (lf 16846332147) (lf 16846332147)) (node (lf 3309933) (lf 909834881834975270) (lf 3309933) (lf 3309933)))))) (node (node (node (node (node (lf 286725) (lf 3506545) (lf 1098986069003108390) (lf 286725)) (node (lf 30239724199943) (lf 963849490866044944) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663173) (lf 7600959377255090946100) (lf 1663173) (lf 1663173)) (node (lf 16846315731) (lf 630578717038575624) (lf 16846315731) (lf 16846315731))) (node (node (lf 1812045835) (lf 107214866432024) (lf 1098986069003108412) (lf 1812045835)) (node (lf 8929061901273685835922) (lf 8855446040869469945872) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1531287650685304852) (lf 8265105217603160948794) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 139105067245805) (lf 9002956938666584981512) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5570256915) (lf 1008905283517022260) (lf 5570256915) (lf 5570256915)) (node (lf 66524816023577) (lf 131948912214040) (lf 66524816023577) (lf 66524816023577)) (node (lf 1585337444088922144) (lf 981897974504915022) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3408145) (lf 7231952420594004721684) (lf 3408145) (lf 3408145))) (node (node (lf 15944730714125) (lf 1008916278633300040) (lf 15944730714125) (lf 15944730714125)) (node (lf 1728707) (lf 8265105201110486532124) (lf 1728707) (lf 1728707)) (node (lf 7315742763) (lf 765688908842614796) (lf 7315742763) (lf 7315742763)) (node (lf 3227973) (lf 1098979471933243428) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 3506557) (lf 7453313361573549899818) (lf 1335443)) (node (lf 10994736874783047434250) (lf 783705505637187600) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100948774286038799349235726) (lf 8855401024664405458996) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 112434528969722038816768052) (lf 765686706262540296) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1206980094371930122) (lf 138551552344088) (lf 9002920942854914785348) (lf 1206980094371930122)) (node (lf 64325255864357) (lf 819750793317302296) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798002144061472918) (lf 8265069192104676802624) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974943) (lf 765688905285812236) (lf 974943) (lf 974943))) (node (node (lf 46730922074117) (lf 981884785264377910) (lf 46730922074117) (lf 46730922074117)) (node (lf 94905178124558541550600218) (lf 783712102706954268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 1135020364117508174) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 9002902902068126203924) (lf 3473693) (lf 3473693))) (node (node (lf 270359) (lf 119859854393428) (lf 270359) (lf 270359)) (node (lf 98530627489893313900199942) (lf 810743598491795502) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1639371844329750628) (lf 108858027065380) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3178833) (lf 118760543928356) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221568645) (lf 878287698908119056) (lf 882803388868755506) (lf 13221568645)) (node (lf 11142112669538808283150) (lf 819734305072136208) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62128917192783) (lf 8043681236124437119030) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986798647) (lf 909801896485896200) (lf 7986798647) (lf 7986798647))) (node (node (lf 3154255887) (lf 981874339434151964) (lf 9002956972751445442630) (lf 3154255887)) (node (lf 31339772796967) (lf 981884780365135896) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825607806998102042) (lf 981890279936835648) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8658067577) (lf 7748542315054057996300) (lf 8658067577) (lf 8658067577))) (node (node (lf 3691175955) (lf 981891933633462330) (lf 3691175955) (lf 3691175955)) (node (lf 35738221977629) (lf 7084387479601361141788) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315693637) (lf 9298140915524447191126) (lf 7315693637) (lf 7315693637)) (node (lf 3260715) (lf 4026843172) (lf 3260715) (lf 3260715))) (node (node (lf 1826971) (lf 1135024766928781398) (lf 1826971) (lf 1826971)) (node (lf 44535120453701) (lf 8855364992568851546158) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584210991) (lf 1062942977796333610) (lf 7584210991) (lf 7584210991)) (node (lf 3408215) (lf 828755793682972710) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1140924421) (lf 1008895936393117712) (lf 8707746009480191049784) (lf 1140924421)) (node (lf 1466419) (lf 9298059812248247402512) (lf 1466419) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 1008906380142968886) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980599019) (lf 972878683709046792) (lf 16980599019) (lf 16980599019))) (node (node (lf 44531361882121) (lf 95663149137955) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772813337) (lf 1135012667535654936) (lf 31339772813337) (lf 31339772813337)) (node (lf 1843357) (lf 1008916274136907848) (lf 1843357) (lf 1843357)) (node (lf 1157563658807279808) (lf 1098959680723779604) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1269787) (lf 963877535526600768) (lf 1269787) (lf 1269787)) (node (lf 11806208975238779568160) (lf 7896107269240841109532) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8121098343) (lf 105014769737770) (lf 8121098343) (lf 8121098343)) (node (lf 3522871) (lf 828760191729549348) (lf 3522871) (lf 3522871))) (node (node (lf 12953329821) (lf 1135030262339436640) (lf 12953329821) (lf 12953329821)) (node (lf 118760746287240) (lf 7084369478396991160372) (lf 118760746287240) (lf 118760746287240)) (node (lf 1974385) (lf 1062958370959122502) (lf 1974385) (lf 1974385)) (node (lf 3514795) (lf 909828284765110310) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 1062960569982205990) (lf 77978150488493595035746308)) (node (lf 3825524745) (lf 79172890460176) (lf 3825524745) (lf 3825524745)) (node (lf 1663117) (lf 900818889574252596) (lf 1663117) (lf 1663117)) (node (lf 2007157) (lf 972854494452875272) (lf 2007157) (lf 2007157))) (node (node (lf 9597722763) (lf 13086916632) (lf 134148203872316) (lf 9597722763)) (node (lf 31339638579221) (lf 9298239956233342550032) (lf 31339638579221) (lf 31339638579221)) (node (lf 12618104422856248672326) (lf 1080966173204283450) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249050869) (lf 666609714691473420) (lf 17249050869) (lf 17249050869))) (node (node (lf 12013707411) (lf 1080962874132160564) (lf 12013707411) (lf 12013707411)) (node (lf 12416630964) (lf 1080981565829988376) (lf 12416630964) (lf 12416630964)) (node (lf 15101272225) (lf 1135020364117213262) (lf 15101272225) (lf 15101272225)) (node (lf 3522833) (lf 9002839851673342902292) (lf 3522833) (lf 3522833))) (node (node (lf 10477894764999764770828) (lf 113262784577614) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 11953940559313576148996) (lf 8855419025868775440412) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040960235) (lf 945832893937762316) (lf 16040960235) (lf 16040960235)) (node (lf 3211591) (lf 5369200676) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 3408255) (lf 882798990822244394) (lf 872488965)) (node (lf 15772016811) (lf 6715425569931664982032) (lf 15772016811) (lf 15772016811)) (node (lf 131405532717255) (lf 8855446060660679245876) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104664461493) (lf 882780298319003656) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1155211) (lf 878300893853155356) (lf 972892981386952772) (lf 1155211)) (node (lf 64325524299797) (lf 1008901980485435416) (lf 64325524299797) (lf 64325524299797)) (node (lf 123159866687688) (lf 963875879145603136) (lf 123159866687688) (lf 123159866687688)) (node (lf 2105583) (lf 882782497342275596) (lf 2105583) (lf 2105583))) (node (node (lf 99516339626131) (lf 1080963977066709046) (lf 99516339626131) (lf 99516339626131)) (node (lf 138001260044443) (lf 6862999529118679597084) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990891) (lf 1008926169741606996) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 9002920916466635718676) (lf 3408159) (lf 3408159))) (node (node (lf 221199) (lf 131952334995540) (lf 221199) (lf 221199)) (node (lf 127007486189767) (lf 819750797746552878) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175177963) (lf 14496292900) (lf 16175177963) (lf 16175177963)) (node (lf 3293521) (lf 1062960569982205988) (lf 3293521) (lf 3293521)))) (node (node (node (lf 882786900221427845) (lf 878301992559493136) (lf 1098976173398556722) (lf 882786900221427845)) (node (lf 11745452175) (lf 7600923328666862616592) (lf 11745452175) (lf 11745452175)) (node (lf 53331750363153) (lf 8855364996966898057270) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577781975) (lf 1098953083654029320) (lf 16577781975) (lf 16577781975))) (node (node (lf 5301985295) (lf 1080953531236483100) (lf 972892981789605962) (lf 5301985295)) (node (lf 93696104730989123407757334) (lf 1135007169977434136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16846119115) (lf 1080969471739166784) (lf 16846119115) (lf 16846119115)) (node (lf 8658034801) (lf 81366410887188) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282159251) (lf 1080971125435793466) (lf 12282159251) (lf 12282159251)) (node (lf 11658630518499585720348) (lf 8855274910680699322396) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 6778560549) (lf 1080981566367072342) (lf 6778560549) (lf 6778560549)) (node (lf 3440943) (lf 14495825956) (lf 3440943) (lf 3440943))) (node (node (lf 8191210140627507527822) (lf 1080983764853276739) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 4899528713) (lf 1080959575597416494) (lf 4899528713) (lf 4899528713)) (node (lf 7449927727) (lf 909832140437930040) (lf 7449927727) (lf 7449927727)) (node (lf 3359067) (lf 945849385739436070) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4899086345) (lf 1080943082922860560) (lf 8707773031077955321912) (lf 4899086345)) (node (lf 92487031319405306755432466) (lf 927820696129224720) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120410953375891) (lf 864793388674187322) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315707) (lf 74772159889416) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035389081661512728588) (lf 1008901984982138926) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 66524816023607) (lf 1008916274136809496) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826911) (lf 8265105225299742343240) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 882786895388786708) (lf 3227907) (lf 3227907))) (node (node (lf 6107389979) (lf 1008913531800387648) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705568800) (lf 900805695434719260) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8121098341) (lf 115461539487826) (lf 8121098341) (lf 8121098341)) (node (lf 3277117) (lf 945853783786012708) (lf 3277117) (lf 3277117))) (node (node (lf 15101075617) (lf 1135039058432458864) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519692063694914) (lf 819754096281436212) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 17248952557) (lf 118760812568650) (lf 17248952557) (lf 17248952557)) (node (lf 3342691) (lf 1098979471933243430) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1098993765584617510) (lf 1335429)) (node (lf 466981) (lf 7084252365015470014480) (lf 466981) (lf 466981)) (node (lf 1941645) (lf 8855364995867386429492) (lf 1941645) (lf 1941645)) (node (lf 68727597867109) (lf 7231790284410349322248) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11476885643) (lf 123156241842200) (lf 891820483728162884) (lf 11476885643)) (node (lf 64325524299827) (lf 864776894657298456) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311441748167) (lf 900825484228100160) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056891) (lf 828739301008506892) (lf 1056891) (lf 1056891))) (node (node (lf 12013756563) (lf 1135014320561684532) (lf 12013756563) (lf 12013756563)) (node (lf 33539064487979) (lf 119854821228568) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 8265123242996786741326) (lf 876647) (lf 876647)) (node (lf 3375385) (lf 7305793440084505690132) (lf 3375385) (lf 3375385))) (node (node (lf 10478020867438799912972) (lf 1008919579315667022) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 13490495621) (lf 9298167905236374257692) (lf 13490495621) (lf 13490495621)) (node (lf 16040943819) (lf 882786897200971796) (lf 16040943819) (lf 16040943819)) (node (lf 3342663) (lf 134148203708452) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 3539327) (lf 9002956957358282653738) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 810727103401459728) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998051014) (lf 9298239976024551850036) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 134706416615604) (lf 945830694041714696) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1187981) (lf 864780749122306076) (lf 1098997069488488516) (lf 1187981)) (node (lf 134702322573461) (lf 864790088797028376) (lf 134702322573461) (lf 134702322573461)) (node (lf 15034163400) (lf 105561170018368) (lf 15034163400) (lf 15034163400)) (node (lf 2056431) (lf 1098955282677284876) (lf 2056431) (lf 2056431))) (node (node (lf 98966516703378) (lf 1135014320695902262) (lf 98966516703378) (lf 98966516703378)) (node (lf 1126004372998013082) (lf 810733700471226396) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990819) (lf 123153356161108) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 1098959680724140052) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614215221262) (lf 13087211604) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023109831) (lf 864786791604420654) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980517101) (lf 97862910623782) (lf 16980517101) (lf 16980517101)) (node (lf 3277139) (lf 134148203872292) (lf 3277139) (lf 3277139)))) (node (node (node (lf 10134560903) (lf 878307490117713936) (lf 101160438956088) (lf 10134560903)) (node (lf 1433745) (lf 864770301345923088) (lf 1433745) (lf 1433745)) (node (lf 12396644407632502259728) (lf 100063611879478) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 13872528070710259515448) (lf 7231925392399170682888) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 11745222795) (lf 1134996726765027356) (lf 118761349333072) (lf 11745222795)) (node (lf 855785096552530070) (lf 1135009369000722456) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 138003407855771) (lf 7896134315027861192776) (lf 138003407855771) (lf 138003407855771)) (node (lf 8657969217) (lf 81367887282196) (lf 8657969217) (lf 8657969217))) (node (node (lf 14429905047) (lf 1135014320964337722) (lf 14429905047) (lf 14429905047)) (node (lf 516155) (lf 7600923335263932383260) (lf 516155) (lf 516155)) (node (lf 134156258156740) (lf 9298167939321234718810) (lf 134156258156740) (lf 134156258156740)) (node (lf 3162419) (lf 93462515236900) (lf 3162419) (lf 3162419))) (node (node (lf 6509830173) (lf 119854821228611) (lf 6509830173) (lf 6509830173)) (node (lf 5436416009) (lf 963865985822670894) (lf 5436416009) (lf 5436416009)) (node (lf 16175194319) (lf 891820484734795844) (lf 16175194319) (lf 16175194319)) (node (lf 3490139) (lf 882803388063301670) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79174032212100) (lf 1135014318145765392) (lf 9002956965054864048184) (lf 79174032212100)) (node (lf 102816485367955) (lf 1080943082922999824) (lf 102816485367955) (lf 102816485367955)) (node (lf 1089988771729391762) (lf 9298023806540972556346) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2072701) (lf 882780299124572168) (lf 2072701) (lf 2072701))) (node (node (lf 9731940489) (lf 95668451344430) (lf 9731940489) (lf 9731940489)) (node (lf 4362543157) (lf 113255335444504) (lf 4362543157) (lf 4362543157)) (node (lf 778319) (lf 981894677983346760) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 1062930883167961108) (lf 3318163) (lf 3318163))) (node (node (lf 14698127515) (lf 105564055994432) (lf 14698127515) (lf 14698127515)) (node (lf 1597507) (lf 8265069172313467502620) (lf 1597507) (lf 1597507)) (node (lf 991345) (lf 882780300131205128) (lf 991345) (lf 991345)) (node (lf 3408193) (lf 101159096746020) (lf 3408193) (lf 3408193))) (node (node (lf 319523) (lf 702640708586242064) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 837768494790950964) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679219) (lf 118761349439570) (lf 7852679219) (lf 7852679219)) (node (lf 3195245) (lf 14496006182) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 7748434245155675324458) (lf 1335431)) (node (lf 1400875) (lf 8264843985735028801552) (lf 1400875) (lf 1400875)) (node (lf 61028331806795) (lf 1080962874132299828) (lf 61028331806795) (lf 61028331806795)) (node (lf 66528305913909) (lf 972858892499451912) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1155085) (lf 131948912074776) (lf 9002902928456405270596) (lf 1155085)) (node (lf 33538930286629) (lf 1080949679992307736) (lf 33538930286629) (lf 33538930286629)) (node (lf 118211661586583) (lf 900825486644019264) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007735) (lf 909804095509135372) (lf 1007735) (lf 1007735))) (node (node (lf 46730922074131) (lf 878307492667850806) (lf 46730922074131) (lf 46730922074131)) (node (lf 32439015923739) (lf 131949449314328) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 1008919574282502222) (lf 1925349) (lf 1925349)) (node (lf 3490073) (lf 972885281584218132) (lf 3490073) (lf 3490073))) (node (node (lf 10805813389) (lf 113262784872526) (lf 10805813389) (lf 10805813389)) (node (lf 47834058006599) (lf 6715425586424339398702) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772246187) (lf 1098959680724262932) (lf 15772246187) (lf 15772246187)) (node (lf 3260747) (lf 945863679390810148) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630683653) (lf 13086916643) (lf 882803388063383602) (lf 4630683653)) (node (lf 15839084684) (lf 9297969740255699828752) (lf 15839084684) (lf 15839084684)) (node (lf 8781650092016033906830) (lf 837769594302578742) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147507) (lf 765686706262556680) (lf 8121147507) (lf 8121147507))) (node (node (lf 1286285) (lf 927848736091652124) (lf 9002920943954426413126) (lf 1286285)) (node (lf 1098979476296319124) (lf 1080962874132037656) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12765696389844703002698) (lf 8855401031261475225664) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1958111) (lf 1098955282677465100) (lf 1958111) (lf 1958111))) (node (node (lf 1237015) (lf 927848738104918074) (lf 1237015) (lf 1237015)) (node (lf 68723839311931) (lf 9297969746852769595420) (lf 68723839311931) (lf 68723839311931)) (node (lf 958565) (lf 138546787582036) (lf 958565) (lf 958565)) (node (lf 3326245) (lf 1098997066267262996) (lf 3326245) (lf 3326245))) (node (node (lf 1564833) (lf 1008923977362178134) (lf 1564833) (lf 1564833)) (node (lf 8486430125394151096454) (lf 8265042160611307880494) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941733) (lf 828755794152849450) (lf 1941733) (lf 1941733)) (node (lf 3391829) (lf 129756868476964) (lf 3391829) (lf 3391829)))) (node (node (node (lf 891795199122014343) (lf 89619862028304) (lf 7305793459875714990136) (lf 891795199122014343)) (node (lf 1974465) (lf 8043681215233716191248) (lf 1974465) (lf 1974465)) (node (lf 1728595) (lf 8265123229802647207990) (lf 1728595) (lf 1728595)) (node (lf 8389615675) (lf 8707664918298619166728) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892968591) (lf 837765199141748782) (lf 1098997070428012626) (lf 13892968591)) (node (lf 1107989974220161174) (lf 981890277923356696) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101288605) (lf 927851482454802504) (lf 15101288605) (lf 15101288605)) (node (lf 17249050817) (lf 81369229459476) (lf 17249050817) (lf 17249050817))) (node (node (lf 10330428900450345598996) (lf 927848738507571264) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564859) (lf 864776898415689756) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 9298240000213807661152) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 945849385739436068) (lf 3359031) (lf 3359031))) (node (node (lf 4362346513) (lf 1080987066810892384) (lf 4362346513) (lf 4362346513)) (node (lf 119310502109321) (lf 1008901982096457774) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911055) (lf 1062957271447494724) (lf 16040911055) (lf 16040911055)) (node (lf 3408225) (lf 1098976173398310950) (lf 3408225) (lf 3408225)))) (node (node (node (lf 109960827576454) (lf 107214061027352) (lf 909834881834975292) (lf 109960827576454)) (node (lf 6863008549520194945170) (lf 963849493148254224) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 46734814781461) (lf 1008908577555513402) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852675792889672658419772) (lf 891787498379329544) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1543675923) (lf 837768497676632116) (lf 1543675923) (lf 1543675923)) (node (lf 8120639541) (lf 113257751363608) (lf 8120639541) (lf 8120639541)) (node (lf 1827023) (lf 9298167929425630068808) (lf 1827023) (lf 1827023)) (node (lf 3244301) (lf 801722101559345172) (lf 3244301) (lf 3244301))) (node (node (lf 14698111115) (lf 1135014321366990912) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 1080949679992766492) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 1062924286098661384) (lf 1925227) (lf 1925227)) (node (lf 3522881) (lf 101160438923300) (lf 3522881) (lf 3522881))) (node (node (lf 1466531) (lf 864770297587499024) (lf 1466531) (lf 1466531)) (node (lf 15772377291) (lf 8265006135112823734324) (lf 15772377291) (lf 15772377291)) (node (lf 16443662547) (lf 129756868477023) (lf 16443662547) (lf 16443662547)) (node (lf 3342701) (lf 107757508788262) (lf 3342701) (lf 3342701)))))) (node (node (node (node (node (lf 548869) (lf 3539313) (lf 118760543928358) (lf 548869)) (node (lf 3825524773) (lf 981863889643962384) (lf 3825524773) (lf 3825524773)) (node (lf 15906463941) (lf 900818887158333492) (lf 15906463941) (lf 15906463941)) (node (lf 16846315699) (lf 630578717172793352) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885787659) (lf 105564055535640) (lf 118760543928380) (lf 2885787659)) (node (lf 1482805) (lf 1008885489422041104) (lf 1482805) (lf 1482805)) (node (lf 1531287650685190164) (lf 8265123232001670463546) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 16980599029) (lf 1098997065461956616) (lf 16980599029) (lf 16980599029))) (node (node (lf 5570453523) (lf 1008913530995081268) (lf 5570453523) (lf 5570453523)) (node (lf 8120639513) (lf 8053751832) (lf 8120639513) (lf 8120639513)) (node (lf 12987084341976450596896) (lf 1008919572671791182) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3440913) (lf 828743700665794580) (lf 3440913) (lf 3440913))) (node (node (lf 33537051025421) (lf 1080973872671359048) (lf 33537051025421) (lf 33537051025421)) (node (lf 1613893) (lf 8855401011470265925660) (lf 1613893) (lf 1613893)) (node (lf 7449960523) (lf 882782499154460684) (lf 7449960523) (lf 7449960523)) (node (lf 3293509) (lf 107756703416356) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597587) (lf 3539325) (lf 828755795293700138) (lf 1597587)) (node (lf 10994736881380117200906) (lf 8264925050528321617936) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100949364644900102929465358) (lf 963869284357554228) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676543674628493180980) (lf 801715503818375176) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1206980094170578948) (lf 783715955829489692) (lf 945863679390908484) (lf 1206980094170578948)) (node (lf 64325255864341) (lf 837765192095219736) (lf 64325255864341) (lf 64325255864341)) (node (lf 9076798001593970114710) (lf 8855365002464456196160) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 115457138689183988937637950) (lf 801717702841647116) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 46732801155093) (lf 981891933365026870) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816351084699) (lf 8264925057125391384604) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 981902372551442516) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 909808493958610964) (lf 3490077) (lf 3490077))) (node (node (lf 270351) (lf 123156241842260) (lf 270351) (lf 270351)) (node (lf 98531217785703672605851654) (lf 6863008546213539004462) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639378441600868458) (lf 111057050353700) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3211601) (lf 111056043720740) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000375941) (lf 878297594512916496) (lf 7748515314347014651954) (lf 10000375941)) (node (lf 11142328850567594852390) (lf 7084387473004291375120) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53331750412305) (lf 8265042165009354391606) (lf 53331750412305) (lf 53331750412305)) (node (lf 7986667575) (lf 74772159709192) (lf 7986667575) (lf 7986667575))) (node (node (lf 5301739535) (lf 981891931620196380) (lf 945866977925791818) (lf 5301739535)) (node (lf 65424633258007) (lf 1008906378532012056) (lf 65424633258007) (lf 65424633258007)) (node (lf 14698569931) (lf 8855446067257749012544) (lf 14698569931) (lf 14698569931)) (node (lf 8658067569) (lf 972888579582279692) (lf 8658067569) (lf 8658067569))) (node (node (lf 5838659603) (lf 1008908582051905594) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311925) (lf 7379535384781250838556) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315693605) (lf 8855446079352376918102) (lf 7315693605) (lf 7315693605)) (node (lf 3309867) (lf 107756703236132) (lf 3309867) (lf 3309867))) (node (node (lf 1237135) (lf 1008926174237950042) (lf 1237135) (lf 1237135)) (node (lf 4899528773) (lf 963865983540953134) (lf 4899528773) (lf 4899528773)) (node (lf 7449960527) (lf 882803389875388466) (lf 7449960527) (lf 7449960527)) (node (lf 3424599) (lf 93462515236902) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1677795333) (lf 1008913528579162128) (lf 9002893914660080746552) (lf 1677795333)) (node (lf 32439284441139) (lf 8043708236831480463376) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020455122562727954) (lf 1080963974181027894) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16980599003) (lf 8707691939896383438856) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035172900632860393480) (lf 107214061338670) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279136309) (lf 927851479636181016) (lf 66524279136309) (lf 66524279136309)) (node (lf 16980385949) (lf 1080973869248577608) (lf 16980385949) (lf 16980385949)) (node (lf 3162371) (lf 801722100888158228) (lf 3162371) (lf 3162371))) (node (node (lf 3959660571) (lf 981890282822516800) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601592) (lf 8043681221830785957916) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8121016393) (lf 105015306608690) (lf 8121016393) (lf 8121016393)) (node (lf 3359035) (lf 97860561813540) (lf 3359035) (lf 3359035))) (node (node (lf 15100813469) (lf 1135030264486920288) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 819754093865517108) (lf 1663051) (lf 1663051)) (node (lf 7584194641) (lf 1098987168514752575) (lf 7584194641) (lf 7584194641)) (node (lf 3539297) (lf 101160438923302) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 14496170022) (lf 1106053)) (node (lf 466983) (lf 1134986279256260624) (lf 466983) (lf 466983)) (node (lf 1941701) (lf 9298059832039456702516) (lf 1941701) (lf 1941701)) (node (lf 68727597867123) (lf 666607514057605128) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13624254603) (lf 117658683621400) (lf 1098993765584617532) (lf 13624254603)) (node (lf 64325255864371) (lf 1134986279257047056) (lf 64325255864371) (lf 64325255864371)) (node (lf 12617996332616565440534) (lf 9298239979323086733370) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 17249050861) (lf 7231790286609372577804) (lf 17249050861) (lf 17249050861))) (node (node (lf 14161191059) (lf 98966986227764) (lf 14161191059) (lf 14161191059)) (node (lf 12886417590) (lf 117655797940248) (lf 12886417590) (lf 12886417590)) (node (lf 1153045214564909216) (lf 8043744299713359953998) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3277077) (lf 81369229656084) (lf 3277077) (lf 3277077))) (node (node (lf 10478020867438799962132) (lf 963883583041880142) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 97926681115941660810297348) (lf 981870488727535644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16846266603) (lf 118756651819020) (lf 16846266603) (lf 16846266603)) (node (lf 3227975) (lf 115454224334884) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 3441023) (lf 972885283060613162) (lf 1409359877)) (node (lf 12550758539) (lf 7084360451406527102992) (lf 12550758539) (lf 12550758539)) (node (lf 113813078204559) (lf 1008905280631341108) (lf 113813078204559) (lf 113813078204559)) (node (lf 138554908754148) (lf 891787497707962376) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731940485) (lf 819744752848519196) (lf 8707809066472044118084) (lf 9731940485)) (node (lf 64324987297813) (lf 1080959575597105176) (lf 64324987297813) (lf 64324987297813)) (node (lf 15034163414) (lf 981890277923520576) (lf 15034163414) (lf 15034163414)) (node (lf 2105567) (lf 909804095509151756) (lf 2105567) (lf 2105567))) (node (node (lf 99516339626117) (lf 1080971125167358006) (lf 99516339626117) (lf 99516339626117)) (node (lf 855786745484361882) (lf 7084360458003596869660) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925315) (lf 1080983764853276756) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 945837291111841812) (lf 3440927) (lf 3440927))) (node (node (lf 778267) (lf 131948912214083) (lf 778267) (lf 778267)) (node (lf 113812943986823) (lf 7084387489496965791790) (lf 113812943986823) (lf 113812943986823)) (node (lf 16980484331) (lf 14967046180) (lf 16980484331) (lf 16980484331)) (node (lf 3342673) (lf 1098989367538040868) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1105927) (lf 837759150552727568) (lf 882806686598266936) (lf 1105927)) (node (lf 16040452267) (lf 864770298930003984) (lf 16040452267) (lf 16040452267)) (node (lf 62127843385361) (lf 963870381587464246) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577781943) (lf 7231889363602151653384) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731956875) (lf 1080971123422527516) (lf 9002956974950468698186) (lf 9731956875)) (node (lf 101717107957911) (lf 864793387331960856) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698504347) (lf 9298239982621621616704) (lf 14698504347) (lf 14698504347)) (node (lf 8658034785) (lf 765693303332306964) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429642899) (lf 102265521111098) (lf 14429642899) (lf 14429642899)) (node (lf 11658900736126696767540) (lf 837755300651417628) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 16443613413) (lf 9298239994716249522262) (lf 16443613413) (lf 16443613413)) (node (lf 3457327) (lf 129749620146212) (lf 3457327) (lf 3457327))) (node (node (lf 2214830105) (lf 1080983770423492698) (lf 2214830105) (lf 2214830105)) (node (lf 5436416069) (lf 95665565368366) (lf 5436416069) (lf 5436416069)) (node (lf 7449731119) (lf 101161445752888) (lf 7449731119) (lf 7449731119)) (node (lf 3391835) (lf 1062942977795899430) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4899151881) (lf 89619862323216) (lf 118759604486200) (lf 4899151881)) (node (lf 102816619602099) (lf 9298086833846011674640) (lf 102816619602099) (lf 102816619602099)) (node (lf 133605092909203) (lf 8265006138411358617658) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846250203) (lf 118756383096840) (lf 16846250203) (lf 16846250203))) (node (node (lf 10035389081661512728584) (lf 1008913530592428078) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 3825655833) (lf 1080973869248479256) (lf 3825655833) (lf 3825655833)) (node (lf 794719) (lf 8855401035659521736776) (lf 794719) (lf 794719)) (node (lf 3260675) (lf 81369229475860) (lf 3260675) (lf 3260675))) (node (node (lf 10537361555) (lf 1080969474624847936) (lf 10537361555) (lf 10537361555)) (node (lf 12953526433) (lf 9298059818845317169180) (lf 12953526433) (lf 12953526433)) (node (lf 8121000009) (lf 630578720997998600) (lf 8121000009) (lf 8121000009)) (node (lf 3309885) (lf 118759201587236) (lf 3309885) (lf 3309885))) (node (node (lf 1008911880453062800) (lf 1135039060579942512) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12175256455500754599946) (lf 7084387492795500675124) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140753663541484) (lf 1062960569982378058) (lf 140753663541484) (lf 140753663541484)) (node (lf 3211625) (lf 107756703416358) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 129756868476966) (lf 1597573)) (node (lf 303113) (lf 7379400270195359711248) (lf 303113) (lf 303113)) (node (lf 129755929673868) (lf 927840487338524724) (lf 129755929673868) (lf 129755929673868)) (node (lf 68727597867093) (lf 7453151213295266594824) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624369291) (lf 123158389325848) (lf 7748524331441874059332) (lf 13624369291)) (node (lf 29140480991253) (lf 900805692213133336) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415303) (lf 8043681241621995257920) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056887) (lf 76969840771084) (lf 1056887) (lf 1056887))) (node (node (lf 14161240211) (lf 837769597188259894) (lf 14161240211) (lf 14161240211)) (node (lf 67624059232307) (lf 1080987063388209176) (lf 67624059232307) (lf 67624059232307)) (node (lf 942187) (lf 981897976518230094) (lf 942187) (lf 942187)) (node (lf 3408153) (lf 7453367392674450538516) (lf 3408153) (lf 3408153))) (node (node (lf 10537361557) (lf 1080977171206242382) (lf 10537361557) (lf 10537361557)) (node (lf 125907571875973) (lf 1080949680529866780) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040943787) (lf 909808494965243924) (lf 16040943787) (lf 16040943787)) (node (lf 3162443) (lf 891820483057057828) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483134469) (lf 89619861889040) (lf 828760191998033970) (lf 2483134469)) (node (lf 1400973) (lf 8264952072126085890064) (lf 1400973) (lf 1400973)) (node (lf 999912930287337614) (lf 1135006070466347060) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1135041812513980596) (lf 118756382900232) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537246853) (lf 878307490923020316) (lf 9003074065242245660740) (lf 10537246853)) (node (lf 134702591025301) (lf 900818886352863256) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794139) (lf 1135012667535818816) (lf 1794139) (lf 1794139)) (node (lf 2056383) (lf 801717703512834060) (lf 2056383) (lf 2056383))) (node (node (lf 98966046916740) (lf 864793393975787578) (lf 98966046916740) (lf 98966046916740)) (node (lf 9224227823600260169882) (lf 8264952078723155656732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 1135030259721961556) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 972892978165727252) (lf 3227941) (lf 3227941))) (node (node (lf 1319067) (lf 138549404860500) (lf 1319067) (lf 1319067)) (node (lf 118211393151111) (lf 7600959373956556062766) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980517101) (lf 105015708942374) (lf 16980517101) (lf 16980517101)) (node (lf 3293523) (lf 118761349333028) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13355786375) (lf 900809545336029200) (lf 118759604322360) (lf 13355786375)) (node (lf 1974447) (lf 9298023783451228373008) (lf 1974447) (lf 1974447)) (node (lf 12396716465226540187664) (lf 1135007169977679926) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056315) (lf 7453286321284087955464) (lf 2056315) (lf 2056315))) (node (node (lf 13892706443) (lf 1135014318951071772) (lf 1098993765584617552) (lf 13892706443)) (node (lf 1107989974287311026) (lf 900825483422728216) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9224371956382669815962) (lf 8043708267617806041160) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657838145) (lf 882786895388770324) (lf 8657838145) (lf 8657838145))) (node (node (lf 963870385950048390) (lf 900825489529700416) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516151) (lf 864776895999770652) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 1080983765390327898) (lf 1892455) (lf 1892455)) (node (lf 3227955) (lf 882798990016725028) (lf 3227955) (lf 3227955))) (node (node (lf 2214797329) (lf 119859854639194) (lf 2214797329) (lf 2214797329)) (node (lf 119310502125765) (lf 8265123225404600696878) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194287) (lf 909834883244310596) (lf 16175194287) (lf 16175194287)) (node (lf 3539291) (lf 909824986230177830) (lf 3539291) (lf 3539291)))) (node (node (node (lf 900799099506311300) (lf 89620666875928) (lf 1062968271664152632) (lf 900799099506311300)) (node (lf 133603213615283) (lf 79172890951696) (lf 133603213615283) (lf 133603213615283)) (node (lf 1089990970752647314) (lf 8265042167208377647162) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926889492541) (lf 7748515291257270468616) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10805715081) (lf 107214061633582) (lf 10805715081) (lf 10805715081)) (node (lf 35737953542169) (lf 981897974504865816) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843423) (lf 9298140907827865796680) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 1098959680723795988) (lf 3326211) (lf 3326211))) (node (node (lf 12550627475) (lf 105561169879104) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 8855364982673246896156) (lf 565315) (lf 565315)) (node (lf 925769) (lf 891787499385962504) (lf 925769) (lf 925769)) (node (lf 3440961) (lf 882806686598234148) (lf 3440961) (lf 3440961))) (node (node (lf 352291) (lf 810727101253746704) (lf 352291) (lf 352291)) (node (lf 14698537163) (lf 9297996781644673400884) (lf 14698537163) (lf 14698537163)) (node (lf 7718199347) (lf 1062964968028889170) (lf 7718199347) (lf 7718199347)) (node (lf 3244397) (lf 129749620326438) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 9002812842170206535722) (lf 1597575)) (node (lf 32438747488267) (lf 8855139796094808195088) (lf 32438747488267) (lf 32438747488267)) (node (lf 61028331806791) (lf 98964100251700) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727329169461) (lf 8707529810309797806088) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15944059559947) (lf 131954482479128) (lf 909834882237677636) (lf 15944059559947)) (node (lf 33538930286613) (lf 85769960259608) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061571270) (lf 9298059838636526469184) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007727) (lf 76971182948364) (lf 1007727) (lf 1007727))) (node (node (lf 15944596496389) (lf 927848737836482614) (lf 15944596496389) (lf 15944596496389)) (node (lf 67623924949035) (lf 1135039055815114776) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990885) (lf 9298167932724164952142) (lf 1990885) (lf 1990885)) (node (lf 3522841) (lf 9002893894868871446548) (lf 3522841) (lf 3522841))) (node (node (lf 10537312397) (lf 1135020366734786638) (lf 10537312397) (lf 10537312397)) (node (lf 56630151028807) (lf 7379508373079091216430) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224444023324234301610) (lf 12818104356) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293515) (lf 118760409694244) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630814725) (lf 138551552344099) (lf 118759201669170) (lf 4630814725)) (node (lf 1433647) (lf 7379517363785671557136) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 7379562420672666271798) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147495) (lf 828737101985267720) (lf 8121147495) (lf 8121147495))) (node (node (lf 1171471) (lf 89620667334684) (lf 945864778902536262) (lf 1171471)) (node (lf 134152566751380) (lf 98964099989528) (lf 134152566751380) (lf 134152566751380)) (node (lf 12765570287405265141786) (lf 963875881427320896) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1958079) (lf 882782498147827724) (lf 1958079) (lf 1958079))) (node (node (lf 1677910023) (lf 107214866645050) (lf 1677910023) (lf 1677910023)) (node (lf 33539064504349) (lf 819740899725983772) (lf 33539064504349) (lf 33539064504349)) (node (lf 827461) (lf 8265123247394833252438) (lf 827461) (lf 827461)) (node (lf 3424553) (lf 93461307244580) (lf 3424553) (lf 3424553))) (node (node (lf 1269911) (lf 1080981571400237142) (lf 1269911) (lf 1269911)) (node (lf 8486466154191170060422) (lf 8855337970971087274030) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2072813) (lf 860288695306485802) (lf 2072813) (lf 2072813)) (node (lf 3424597) (lf 134154915053604) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1122313) (lf 107212048072720) (lf 882806687403638840) (lf 1122313)) (node (lf 1974417) (lf 8265042144118633463824) (lf 1974417) (lf 1974417)) (node (lf 50033618231379) (lf 8855419040162426601526) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255266907) (lf 9002812823478508863496) (lf 8255266907) (lf 8255266907))) (node (node (lf 7600842263877932630150) (lf 864786796906020910) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1515577) (lf 1008911876090232856) (lf 1515577) (lf 1515577)) (node (lf 2072795) (lf 9298086864632337252424) (lf 2072795) (lf 2072795)) (node (lf 17248952545) (lf 945837291111481364) (lf 17248952545) (lf 17248952545))) (node (node (lf 10330428896601853558792) (lf 105564055699520) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564855) (lf 9298023790048298139676) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 1135030259722158176) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 118758664650788) (lf 3424567) (lf 3424567))) (node (node (lf 6509830161) (lf 1080987068958376032) (lf 6509830161) (lf 6509830161)) (node (lf 118760746303684) (lf 1080959576134516782) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911023) (lf 1098986069003329604) (lf 16040911023) (lf 16040911023)) (node (lf 3440993) (lf 101159096746022) (lf 3440993) (lf 3440993)))) (node (node (node (lf 109960827576452) (lf 107214463729688) (lf 107757508788284) (lf 109960827576452)) (node (lf 8929061901273753084066) (lf 9298122862643030704144) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135158293) (lf 1080966172667183162) (lf 64327135158293) (lf 64327135158293)) (node (lf 14020102025499227619388) (lf 909801896888844296) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1812111379) (lf 864790095440904244) (lf 1812111379) (lf 1812111379)) (node (lf 66524279119897) (lf 1135020364117164056) (lf 66524279119897) (lf 66524279119897)) (node (lf 1843297) (lf 1080973869785677896) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 972875385979420692) (lf 3293453) (lf 3293453))) (node (node (lf 14698373275) (lf 927851485340483656) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 85769960718364) (lf 1614019) (lf 1614019)) (node (lf 7449976939) (lf 1098953083654496264) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 945857082320945188) (lf 3547567) (lf 3547567))) (node (node (lf 10773348927598900822020) (lf 900799095143333904) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14698504331) (lf 8855301945472603127860) (lf 14698504331) (lf 14698504331)) (node (lf 16443662515) (lf 134154915053663) (lf 16443662515) (lf 16443662515)) (node (lf 3285391) (lf 945863679390810150) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p29597 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x119e1be8466a38313bc282450189de1402281c4ef0a0546ce0f091b2a34b0d748d2439986fe0e62287c4f70a1d0dce1ad8372a31b07ec8c6517f86ba45fa8c5c3852315141e0ef8506a37f1b5c89d516d8b1645b2889c377222546f62a381fe87530de41d4425186c2094221ec4fd0879100e1c18402886f13f421b443589fa10d221dc4fd08750b5e1af82d685b70d7c16d42dd86be0b72238c38508e10cde1ae833686630d74198432f86ba0cba13ec1fd04f90a060fe828088f30e1423c4473870a11ca1dfc381077d129e27d84a6894b13ec25244a389f6128a16ac35f05a90b661af82d8850b07f4142427f83fa09fa141c1fd050508d60fd823487830e041e043bd87020ef21dcc38107710eee1c083ba88ef0e1423b449f89f6127a250c4fb094146ee2ea863889af13e426b510d89f6443289bc1fd226d44661af9118a37305748dbc7df0e33205438c51b58bce3df2396c72d03691cfe40a873e8f931f943e4475f902a1d7a847c229065d3bc60b981a08c4b18941c7878710150366778908e81ab036406a8028871f0ddc1c751b389de1b5c28250ed82f643b28d8c475095e3cda8bdc33b23213cde79b847f08f63c7279bcf37090242b261fcc3f060245ea61fcad705de30fa23ac38508e93bc68d88ef109023ffa8d8c47f08f63bb28d7c1d30676059c0c751ad82fa033c0e651ab8d9e13cc8d3845f0f9a1f3c41588230fb61f1428281a5092146a6367919d03aa1f9c0c787298efe1ca28c8c1e12321469e0b6866108be13028d2c669066114262778508873301141cc51a39de63fd40c48eb2a343174c2e88536a33f1f7c409c8151025467627781d50a09466e18382f106062b028ccc04300e931063aa878088eb182423a4acb98822b2a8cbc6d90b6e1a4a847cef7202a11f480250859e26423c23e908488eb046423a5195914201a4438519395e201a4531519189de1b5c282913f06d5463e0b4845f097d46361c1859d0a6d0cce1ae83328e931dc43a44c4186020bbc6204acb95960ba4571518b821e11da8c4c017003e01d28c3c0430266461600d8074a30713ec27b84ae84d707e41354c8196fe320419d8cb4a3030e140878474a2ff19a419943738dba0dca8bec38508e945ee56182e915ad45e6021807aa13b4274852841b215545de062824a866b0d7419a517595662f928b9c1f7010e088a5f6c5df0bb614da1c5c37707152f960fb8087044d143e36f850e9567441437c42eb85c22acc1758be5060a2fb2175c2eb05e63002559c2e1157e2acc1768ab4a2e31b1c33f50f986f6162c87c916ca2d700e48b5516f86ba17ec2ff8330a2db07dc0458226a2d715141c847878fb21e1a388c7d90e211c4e3c487710e2545a629285270ce5459e094818e8d6f1adc35a86b305ba071c128516586b61b8c0f68372a2c717148b0c359018a09228afc6cb06d1141e27786d308a2141a8aec3770a8a0e328adc5430cf216a28acd1050e6945563719154a2af022c112475590361d528aac4f703da143a8a9c0d301f142de8a9854b0a8e42da8a9cfa10a863e8a8a8c5430a8a42aa165c357059544ee1a9913aa29f00cc1c6514d8702016406e83c0a2971dcc3a5c82b0e9506f60de81cb01f145263ee872390461c8a331c6650cc614da8a3c5950bc545161ad8372a28705a4261443989fa037421c514189de078489d8507227f1dec3f1c7e50fc544f61ab82e9227707841b6513986ae08042e2824b03620b3289bc60902320a02897c519225e16a21d4c55d00a20ea289ac0950a5614a4292823502ee00a282bcf8120ae41e2899c7f70e6d44c63e1882b0e29399673282171f0144be3f9881b0fd107fe0f9803703fd44b62f3912b8b061692894c1f3224f0aac0ff51258b0a1692891c6790b4d44861c685a9223f1e143fbc80d0fed447615591158cf2189a3a0d1150e81446e7c08fe984163fa2378c6f11012189a82bc2ab20ad4466328815505b1445e0f981fe8f2f1e5c88ac81b0f01444e2a4803d09020e42888c47f020604aa887c54b055e07fa886c65102aa128a387c1d5036a1414395882b0fb504ee09587390ffe1c3a09ac71d0fca205a03fc13b002604d203ec07f001e01f22d5c4f70a1d169e2d585110b4d442e2c185a8a213042c08481cc8873178421c50ff89fa10e23c9c7d90f251e2e40d87968dd31ba43c54005800a000c14a90fe9f5b08ec7d651078b0a160c7ac510590361d02881c78d0f31440600280010b0a08923dac6f10f691fbe2ac83a68dd71bac3f750ff862a17d413647598de21d623c6c6eb0f1943f63cd880d0f6543ee1bf8398a1f30fc487bc6f50e8d43d62d490f38f2e206c3f9479f821a04e237ac6f50f3d43c636686548e871d5c4068742a1df1f84384c8030e1143a60a781530051439e0a8814d0051439606280ee8c7313e41fb843886d70d4c1b546338c72147c31942e185c2439417f82e7158143961708c4105ca2b8a170c2f905c20bdc56546af8d5e1ab41c0838308790a2e87390e521d23e541459040a1db1ac4354822f0669439e87382a105120a747b950eb8d621aa40b98332a1d30a3c1528f66a1cb4394873d0e7052a0aac7b250e79f0a0a4481d50e59eea40dc14c905aa0b3179c82c50e3808e04e2870d0e121c600b40188e88a1c7438470780371c05438601780350076381286fc1e106d1) (ReplayFast.packedGroup 6 0x309c09191d3028648343e852778086495688481368e1b1c3412d8c0124aa1394386825b183e300459d8abf062201fc18081231e0d49d628e852d0c6949ce12d8c00a4e30ebc21d526787560f7a932ce330416391a900c12303191c3638684e92401495661786d724cd48de3e787dca40330dc3869201246e30043659266a46f0974129870d24aa48062728c2e974b075c3eac06901dd1c3651d8b3b03a21c346009201186e1f5404e92651866095c5d2923d0e121f8491b86d70a1149be1b5926d832249ae393877aa4cb1c3490087d524ca30dc59d92371476074404e8a3b081a141c21c87e1182e1c248eec0c701d91f569008c370e1a300451d8b3b03a216fc2718c2f23ba0cec5fa87d524d308a411e5267a4be20ca3ead201186e1c346008b3b147607442718c2f23ba0cec36b8ba5018a142441984df0fb61f84615874b0f9a1c240b487d5041a208c122869f0b9e20ac26152658bca098a900c70d18022cec51d81d124061dec3f19239185e1dd440491cf8e4e1dc4365834924011c3659d825d04a630cc5d2870d186e473c91bc4e3185d473e51d81d124a11c3651d8253174a031412e8c33167607448e79237181a48e4617915509522afc26c8c1f184e01a461591d30e1a03ba931d227071d498602f83e0a46b1f0c3ed850882e3059c91a416f82de05c40145235868648d292fc301157d49768db8162a4b7154c31a52598e021ff292bc235047949566198a3b174a494e0ef9251a46e141a927c6490d81109e2e78426a49b180c360524b8b9e0922924c7e30a11491e37a8730a48b00e4053524380ae01da920c59b046948fe0b3833b0321480e1a49202a4230d0c908523d818a03b291dc6b904a148e63648508a46f1f8438487db0e9603142e28823042203ba91ac65d064948ce365923186d648be340922d90121dd2915c06b01dd48a628491b702c1489e39e8788a44b43bc28452238e961c0a910c369243f47540b0521da1ce0b6a90dc0cd0851486633884d6a42f048c0ae52158b6614da909c14b0925484632e816706aa1b240ea84ef0fb61f743b3872310120c94191818f03221a0433f90e5010e16142fa81010b4a1fcc88287550a32089413586450b9a1fa2907c36b23c603b2906c71902b91cb6391872ca4171a04904c729104d481e0b684c28baf175c2f7520582860582901c6cb06d5480626c8c2b183e05a432d84c1031e11fc33f51ff8e2e056a8fec06d01dd47ee0e080f8a3f3196c26151f78ee220928fac547237a44cc2d451f387f6026a8f8c3f7087147be091818ea3db0eac21d86b9094947ae0ad871f0fad47a60e991e78daa0daa8f2c069157d478e385877aa3c31b5c1b551df8fc61d428eec6d706d6476e89f8508a3b31c2407748078efa201a38bc7230e2d475e1808364a3ab1c743bd51d382d2196c8e8c45f098120163f188048e1b1c343eb51cf84ba15dc61951cd84b601f28e5c5cf049547263848724a38f196c26051c5901220a28e1c8090fb946b628391aba1de03ba8d3c1e70b55466e3c38730a31f105c1fb84eaa2ef1fa43ed515f80a601540e651578de61cc28a7c1b50fd9450e2ea843aa283096c51d46258a92189289ec5d50bdd44a61d584a4a243196c406511d818e03ba887c6c9238143e608c86090505439633f85430d011c3e277870ea1bf0ddc890508f8c8246aa565c4f1231d14163678504906b152c88e483386a64502418c35d211d13e627c91ac905f13c48d3482b811643e2411c35922ed20868cd8aca903b0d4c8af481b86ee453a40ac58b22ad203627891428fdf0de43f748038076443a3f2c54b22511f6636b913c86db0d4c1b6424986b20922113c1f7044d08960fb822487eb0dec1fa47d583ba43921d1c37907450b361ab82cc84970d64125424586b209121f8c37b07e10b261ab82c886430d54190424786b2091a111c1f7044509b60fc826c8eff0d4c86f436986a60da21b3c35306cd0d961a98364871b0ddc1c6438986ee0e221c8c377072111961be8464874b0de41d243a786f20e9a231c37d08c511a61be8468897f13c425f44c389e2130a213c4f5084d12f627884bc8e5f1dfc397477d8efe1df23b2c77f0ec91d4e3bf87528e3f1dfc38f470d8efe1c320dac7e503691c9e3f287268f471f943d147718fca1f52385c7e50e151c763f2871c801b1dc4006473d8ee21cf2380c7710e011d6e3b8875a8de71f6437947ad8fb21eb237fc7d90dfd1ede3ec87b69003200c400474f90061d3a3dfc8150f7d1f1e40a87c69013208c41047cf90461f3a3dec8230f791fa641587e88def20ac37b47cd90561f323e1c82b0f851e8641587a08ecf20ac3b3475d90561d723ffc7ff10111db63ff876c8f5320343d4479b901a1e6a37ec80d0df91e9e40e87a68a33206c28c46e790361b9a3d8c81b0f611a9e41886a6905b20d43534829905a1a9a3f6c8330d4d1fae41786a68fd320a435345198fd21462399c7ed0a311cc63f58518836b1cc40da472f8e6606d2395c72f03691bde39581b4801b1bdc00646f38de60032377c6ef00191bb6376800c8dcf1b9c006512783e6150c893432386aa0c8a192c3550649131627884c4898313c4260448d89e61232248c4f30921123e279848e892713cc249442589ea1092215c4f5085510a627a842887df0dec1f743f386f60fca1f6c37b07d9)) (q (ReplayFast.packedGroup 6 0x11149afc6d30a06201640285e8a6bb15040ff535b8bfe043415a8282a6b3204c3f54ced99da1114677535780a215741d346ef8f6a1bba9aac18300fd4d4e0a181db0d9246e48e053518d9e1c3a9a7c0990b3a100a9a6c5ff05054d2e00c8402a497033492553498dfa1bb29a3c10f08e54d1602b83ba8d071b2434153438ce205fc19a534186920d0c56752318d96196c91853058a8a4c12952c4ef0c2e14148cf8654a5474a949518b60a3f706dc8fd52db8112160c96d413b827646f299fc6b90bdd4cf60f98802a67717bc36f84aea6730224051533782ea135a88ac0890b060fc2405c2ad222a0624405871122214cd63348692a66717cc08181f310061cd43d88465091212c2998c6b30d564cbe3168692a65b025c04c8334a53b194494e532b87720f0402b83e4a1eb02242c190f507e1382e01b80311c154ca6117817b065d4c9e083829104da4c7c88b532580760c5408082270e8a44143ac873504da144c88b52b5856e4ad28c5c4c723154c8e1a18626a643153401f9116a63f1d5439a531da4061bdc3b9526f83a649ba98dd2e10fd94c66004826ca5bb153401f92dca62f16142d453158efa2062989c26d0eb61cca3b5c26d0eaa1daa988c6d1261f1954986c8190efa0db2985c6d106d94c2628e852d0c5d4c1e16f82ba98db0d0c63653058722447c2d2511588fe17cc88a53038416367a899d1330b494c062dc82628f971cbc3e592a6a5ff02d41314003862a000a881d10307e14bf61b0835b037a098a97dc41b10554be62fe917c8f2714b411a47918f261cc2378c6f10f214bde3af872aa5eb050c94c92f3826a0572978c54f0d2218ba977c6f901414bb6007801b026d4bae20c83a6a5d3021c05152e786ba0d84972c59d013208d2971c7c90fd949262c583f08ec749243b152e189ea03340da52df87b20e6296ec391256e1e2296dc7350e761cdc3c586ff0fee0fc405184490b494b6639d86ff014d0e8e2ac83a2a5af179c2d252d5892a4b4e02b83be87e7022c2c583f29b6f02240534c8386760d24641471d8ec61c740ae4d9fa59e367a310c7390ffe18826cfcd9f042a36da968c5fd0c5d4b3e1af835b061d4b3608c86090509168e3fb85a28007000400182270e8609b2965c73b0dfe028a5fbc33b17ed4b2604380a6a58f0c542c28be4a58b1bf439b50e3833e438a59ec6910c652cb65978b2d067a2cf2961c55307314b0624a9180a57f043c09b52bd8aa64aee1ee8398a573032412552b78e7a445a95ac35f06b60c2a959c5c50bd1483e1a3881ca0f30d5432e87e899b706ec0e0907899b307749074a5999b6296466c844914bd2966228844514b1336e5308cdb088e33e25f8cb31181e0d0c5f8524d8c0e4932958c65d0d0130de0df84d6884f033421340938126023420b40d18d9230da067c0cf01a200a28f1d1e306d94abe0b3865d06454ab632782dca55707ac2d551dd83be111c8ee52a983be113428452a782861904248528b84ca183415f4c1f8686307a3b2c7650fcd3376945844b088a3372952c44b087e2dda951c44516d54a5e1799296a5430bcc0a0864305994a7e0d28490a53b0554253529b83b6058294cc6410ca94a5e0a09292a52b045c08981cca5271b3c914c1db24514a4632d91708f8307641a386cb05ee0da23ddc4850f761f043e6871f098206ac0ad528f86ba05cc0e6527181b617549384d2182e60cd2536ca6d1a4233fc2248cdc9a43110c2278d2094db2a2c536844114c54a36685844714ed4a2e67f843f1a414a269448d5b1516111c6905289a51211442248d1ca5132a1c2228a6ca50f178406e843aa3e7035c8f94c2f829630ba942c45119f54a0e0258136a503452c12451e183c2478293dc17322fd49ce3b9836ca4a3077c912c45124a143be87780eca417077c91280eea3cb1cac38c8158a363071c16e51418242073c0c7513b808601da876c14d05a941e605e81a09ccf05542524c37a38230ce8e1867e985f191c1654c2ba412064260fc1670cba482c0c84c178e321caa606d2090cfd30060b484c097eb00e459dc38d157f028c51dc7010f11244636c9278921f02c48a9470d967613942748c2f186e1c343648abf03b647043f3877d227649ca386d14116761394617870d147611442238c33182e175461585b90bde1c342728c2f08a230cc2748c3718020cf45fa80bd0b72111c60b85d5089a30343198c1f21d643b448781bb033643fc21d8abf062210141d58301236212bc83c490f98020cf45fa817306ba13f4488890f0342043473491e51ccd39a6021915f0051399e1888e690cf238e410a8e669cd338ec10a8e6898572cec38684e5185e28ec2288c2aa2832cec2728c2f2282464460051419676139461791411855497e8af8074a2831c342289140a39f470c8e04b3b967649ea613c7190eee0db259dcc2718021b548e784e3185e2cec6138c0103a647043f3877d2277497c89d527b9866097c8e78a3b0e1a138c617845118661b6493d51cf986e4a046178b3b184e30040e992030eea20248e7877aa5032cec6138c0103a6480c93fc77b0fc646ca93ec3af086d1c5e38b818ca4bb0754091925d2339309e12d8b3b184e28ea93dc70d088e305c93cc5d5241b16d42f74c27984e30ae12e8c32984f07443868451089e30bc606916522aa138c26c82df095230dc6158c1f157e) (ReplayFast.packedGroup 6 0x49b60e9834524da51faa50d4a116720cec5f954a1868a0ce45a6546d8a5251b2a4fc00f0022037aa4eca9b02522aeaa4dc26f22fe52660df82d8a8a30554a284e0d87a63832a4bc021026552561799488a9270c14a395477a8ee1c52054c4ef01524672a48c1690e1d523e1798b9ca91b45249c2548b8f921deaa44c6c5039e048c30b9470a42f073c90b51c58cb64712573c44515cd4ede13b93b6a353048c8d4548791120bcc48e45db8d7205542ed929d07022fb42efc1fd05b9176e2ed85df0d725146a2882dca6574cac1ef54858f461deaa41c47d091d520600e83bca8ff074c1a28368a8fb11ac305547b83be111c28453f785f24fdaa3cc1d30692207498a945ca8ef05a437b54758a4e14b42f153e1839e4f841b45473824607641a4881d27c31ddc3bd87190e4e4f82a38c1410c864bca9efd3df0e5551be3ef91c0a8db14bc2f1546b83f24de28b3c167067e459a8dbd1b7238151a60ed92a4a8cf05cc1378332a8cb07f416b53e1a7c20572a31c81f0cfd518627991d30cb620a63e78828a72317749c8545f84ee0ccaa2ec6c50c2e1952a2dc1230a0646dc0ad54598d7e1af48848132a8af049c30e92f2a8ab011c0995453870a0e0424f45658aca1462a28c1fd070a182429b544f855a3efaa26c1db024646e48ce544ba1d21292a24c5fd0c69511e19e865d288b185c33f544381be0732a20c20101b1505e2529417093d50fe6818ceb0c3a303a860d0a9078e4302a1ec4d7037e129a9cdc141273550ee898929aa873196c0b494378cfe4826904818ea86b187c38651cfa39e4ac2a19c347277541a683483c720bd50c622f90d6a6934d2405352f3a5e61952a17c0210036037aa16c26f223150ae1e9902ca853055416e542782961242a12d427284a2ce2a13c12102463072a12c12716f945268a491c0a847015c21b54218da650529c9c1212725507e13782bea83b44c40b0541b86924eeaa0cc4a91ccd505e0a78476a82b0504914541384de45faa08c26f22fe503e0df82dca81b050453447638d9e1d8aa05c39d28131904249476383b61d8aa03c6d30a1150160a0815ca8071b4c28053eba7d61c52a00c75f05991d8e3b192a0a7ff38cc1e98f9aa7fb110465253fb8756178a60bcc1702b94fe608a81cc826b04d40b053f7868a4eea9fac17f02ee11da9f9c6cf27e3058409a8654a7df055416d503188f640c22d1c5a30e6d4fb60dc84a4a7d71d7416653e983a64f9e1a4881ca7cb1f3c3ba53e382ee13f20cac45f21b9064e0c981a303294cbe35a86ad265d058e38c814102b1057e0b181a502bd4f860d5818ea7bf1d7c53453dd982a28e42238c2ca4431b449104a2da7ba28b44fb82e713f128b617982ff14594f76522870d05ca28329edd3db0e1a2fac1798abca7b74f6c17f82e715914f6e63382e516394f661838ae0a443076491053d780aa129a653cca7087e331a9ead31506d14f4e6538447198d4f4630e81271e794f3e0a1814118b54dde30c9376a79b190c95253cb8d8a186432a53c98022006403d53c78c8605048a753c580aa0b729e1c6cf03b61422017c02f1c594f068dc8508a77f0e7424953bd821a0a029ddd1b3227e1dfa054c66122ed029605480010149466e8cd9112a773467c28453b782e60cca9dac1e303414ece02b83bca76304ac00480a6a70304049c0537986fa4de2993c5f7264d04ee01b813aa64b0a4c99250df8a8a437a1b2c1dd06c944b62a3912ca54b1b14952480b8a86202a96bc53b25ad43be0ef90eea75f00e41c853ad8a8a442a9d5c53b22594b861ac92e0a47b077491e450589de14129d3c54d274d382e01f8e0aa55f0d0c957520383a6480a9d4c1d5247145ae1bb916a902b07dc40a477f8dae1dfa9d3c03f07194e969d293a712a60cec46a53a7867a0d2445953a5926e25ec1a188b4a747021c2c28224a7430fec06b8436a73f015c1ed91789ccf1944733539d8bfe0acc31a4a698c860b2a533ca6719e229742238cd694b329a452c4a6794ce11342218d1494cf2a0421f8a66a73701bc177929a8777016c1dd4a69a73629a4221844f1a3529a69cd8a6908822a129cdc44d089610fc535539989c211da77fc55f077939f602c81cc9ceb32942218c989ce739cc77f82911dc139ce15482931edd0d961b2914b10450f3673983cd1ce639f41e48e749ce74e6473e8e72a7330f4c1ea90949cfb0f3c1e38e7ca72f493414144fd89fa034c0e6489183b20572447c88f112214da9cac1d303ba07644fa4d4989de13cc6a45393953e049c5bf4b2f965e4e4c5fd812115b54e4e094812315692cbe54a8b2f024e2d5a72dce371cb60a4473753918bb214da877c0c508a243bc28348338dae20ca214c0c70892170c214538f8bfe18ba487c1e3121d4e360f29144a71705a49c2538983aa063a9c3c1df088e48e29c2c1d5032148fe0e9923ea7071b3c94c53818bea09aa91ac6cf03b648d4953537f9a1234cc2238a74900707cc401915910294df61e190faa3070f0c03d4dbba30636ea9bdc0f500e94de608385f726254dde30e8d3a8263060c0985375813a08f29b9c2ab26b94dc620d9356a6470cfc991536f88361fcc9b6c78b22294dae0219185026d0b162fb82c504d54da6962935ca4ff078436b927f06d928ee51d838ca6cf1c540b05365982e056a905c447018e482a9b1c5c326c3))) (q (q (ReplayFast.packedGroup 6 0x1cc99784e9080a31c4208837f04aa02bc03883c32a1e19d407086bf0d7a097c11e853101e603dc2cb85370aae44d40e6813d20de54fc83b554186020c0c5835527a002081c7cf546d8d6a1ab42df86930c564cbc66e952704be08f412a81fb0b2e51b41ef953d8abe14da66ed52100e203dc07983dd0b7e02bc03986b50d5a1ae412f82550d2651b431584e309d253a4257932d27de337415c5525a23e0e227f3cf7d04163f9a7f6cfed04163e12057c25f015d3c26009801b00f502be35a86ad0b7e1a4c159825b1e12548435c93c9061e4f1403d80af28220954a7ad4ab04793c262df8f090bc251b4a9094f501ea41a60fd823c9e13548403883c30b7e549416f867501c21ad435686b920d2096c3498f09061e04f40df815529660f7c2088255047a4ed42cb85e30aae54f43ab953f8a76179c2d387fb0fea1eb4375845b0af649fc3678cb316b65134570553d9f7a082c80b50698b7e1ad435686b904b61a4c2719068aa7726fc4e7845f136154e67fb820b1f255146a28910caa6f025419381150301403e00a801d00f51d5e7d9820b201d1bf637e8756aa670eac7334ff59fea082c7c854a583122cfaa2ccff304163e32996c04328b13eee2af842d2765134e04b84d303012cfe59f82011649337635a94a5265a337276fd52903123bb206cc0d92a663b7c1058fbaaa6b05ec19a4edf84163b7aa99c0d904165402a98cedf1f773eec7724edf88f6120476f552f9ff2082c7ca552d9fde082c7c3552b84164012776ced704163bb27fecf9b04163ff2a94cead04163a62a93c0f52a41549635a86ad056e1a4a37dc7a70df5548e1818b18a44f085c913540383d6454a402c6d3100a500aa90c5bf0d6a1ab4349825b016a1ae46458f091c51547e35c82daaa3b3f7c73082091ee941a61599068900f201ca60551b84de4692a8cd29d095d41a61879429095d3c2615990689c97160c2c290249c9339241058e369c733c2471c820b1c953c2610b8f08aa2f201c8f3551595ce2bbaa89c5790aee34e2a88c5790aee2c72403c807188d492604592489c8f00547234f63862a4c9a7aecf631eae11ec7ae550f83d20dca931c05122ad381e1058e06a44f08447485075a642153401f92629e1308447a74f059e0a3c3423d8f08a0cf08447a45061a642489c9d34e3f858253bc15d4e29a0c238fc711820f1c5138fe10a8e3ea0c3086410b82111e8538fe1058e3e893b127426b4e779cee120423e90749cef419c23f90609cb317cc2fa8e589c4304040818e589c3739dc70a8e1b08f6388273bce77090211f47424e779cf611fc73b4fbb88fa3eeaa86c4a7095d542e16d8820aa13011ca5b55079e8e08447165505aa0a38ac1058e40aa0b085c1088f44aa07084406c55019f3a3b5c23f8fa2a9ff117c0918f2ea0d30b741874e47804a07f4719c133057d084e19d9068841b08347238e32841b08341098f4aa4cb394c9324e47840e391aa15c211042e3cfa729c211042e3d2a727d42b1c9e0f3c729542b87aa50aa735d4ff1cd60f3c73654ff87aa0f4c83f5147885a451aa52c1fd2949189601e84810c4904663048118a9fb00ec70a54fb8a8a42daa7cc33b129153de3168554a9eb1ad43568693265e18ac9c8506982ce49ba82ed069079e0f2482e54f385e651c282cd05920a953c635f86bd252a11caa76c1e127fb076444a4ca7994e3264a768c9a994f329c22593fca9831b541b65487a9820c14a434c478daa17a2621cc471892111462151dba3b646faa77c10d026553b62228c92a9d70fdc21b4c8b8372071c07c448d8c8212325a5cc8b067a0d245a54c8b99160cec5ca54e9816a105aa73c65d02ce48229fcc65b18014826904868099bb4fe41424c9199ba356c68e844119f52e6e5cd833d06922d3a5cdcb9b067632429fdc55f27f54ee636793b9270553965098a56a9771afc35e8597046a52ec04881cca9c729a40d5832281a3185c06854e1946610fc51854df888e324a517ca57069628ba09ac143026a4a62523c6c52381284e5098a150686291aa6ec3ab094d536e31582be96bf0cfc1a08b5ea97f1b44a5f47618e9e1d82509c33d0692284aa6cd47528fe18d298ad3152531535e1548f34a9ab07640e78a14a06f3c0c81b82971ee9534e2dd8536a9a3202433d54a5a7f200a28e4c6b5294a16dc99791a081d347240744119823211daa67d4cf29a2295417f89fca9a30bdc17c8a0ca99f1c34517830513ed5266137949906654fb69f685aaa99b010403b4a3d947a0d1c1a48a10947b288c1a28a3ca9970edc02e54c98d6a1ab434954c7887e29ba73ace7514a15316139860aa98704b40d0543d8d6a1ae4a1e54c1a90e0bb444054bf8d8a332a573d4bf15ce2bb2a5fc44b08822be2a5ec26f26514fe635f86bd02224fe2a5dc09529554fce0ed93f28a6314ac29885e2a9731b441b4546d870251b2637cb5918de0d0c66554b7821e04ca5a3c33d168d52d624a83e0a967157c1e054b1875612baa50c5ff050151b61c1946d18e3034c21b4bffa9422ffc638833f16b552be36786d1198d52b635a83332955316e320864318b539be84183d31cdd52ae2cb82349d073a0c1e990a8a8ff146ca3f503b852640eaa54cccf16b60d0c63854a7a0b63c0c14d9036a94b18ac8cb544ba8a6512a5a8c339068a0d1c5a854a38ab6401aa3fc51d0bc5) (ReplayFast.packedGroup 6 0x11fc1f6479d8092102c6c7807919c2361c6eb8db30f3a1e643da878d0f4e118c3c78dd91aea044c6ea8d8587920e8a670c40b1b1e01e429e83cf07121e0437487b10746118c6c48ce11b0a362a670c3cf07121e0c3d387810f1613cc6cb8d911bd60f6c6704d899b12365c6f0411387b6044a6c7c04900f208ec205853d1bb6363c6f683cf1b2d012620780489b231e3c6d98d788f1f13d427783d51b2501266fe800b257635f41ea8dd31b22012420490fb1bde0f5c6f283a30f1e1e6c6ce4dd3801637f495d8d7d07aa13d427780e508aa1e943c58db3080a37ba6cec3f51b3936ae1a492329adf37fc6b747a98f521e3a6c9c0e508a936361f38d928a6308ec29e8d9709ea13c46c2838d1036444c1c4800108f60fbc6c687990a621e341d14d858f021e2c1fa82391b09365e01c8db30f2e0e322b5c23b0ad6362a6c0d555071915ae29e8039071a1e2439e8da726e6374a29ccd8d0a6336046c48d6f0a4e363c1ed92d4895b362c6f593d71b2d0fd627a84f10116162c1fa41ff8db64aaa089c0571ad64b5424a8527268a11c48be81790026044c03b84ad03d613f2005c0791bbe15440ff800b07920f546f28d7d00ae01148c1400b878614e41e483d5080a36ac0058d791b4e37846f68531273e365a005c5f306fa13c42798583074a1e7437a87b508d2002c2b587309b57146c6d58fbb27660e943c587f322594ece6bc8ded25aa37827ddcdeb1be7558c1d24dab9ae636946d692d51b55372e27a84ef074a114c6d8c7a70f3107fe03c8ddf082207fa6c1c3a30f1e1ea422947f580ae37ca3f8c01b026507fe0ff83932ac907fe2a884f509de07fc6d88d830bce114c3d2878b1b6610146d341ff8aa2146c0ff8d910bce13d427884ef0fe2114c3d286e90f160e8c1d282171b12362c6b793b31f760fdc6788cf30dbe17ba3f8c7f1042e35ba3f8c3dd1b1d07fe2a885390f5e13d427781ff0e6a1cec37487ad074611546f280e101ca35f402283d9248507fe29c87af0aa214e40ff8287055e0a646cd95671b951ebe27a84ef0bce114c3d787a70f5a1cf43fa87f1237a16942d385150c3215eaab3c04b0f3d559627884ef09c2139467855618fe6442aa6ac2b100fd4df62068dd6a247448c6e8536d802201d2960c4f509de38062f384529bff085c6c14dfb8f1e1ba43cd878107de00041c64de989b234a26efc5bd0aa9371625491549b6713d42788dfa9b0336346c08d892582363a6cec2371b89364e6c8840d1bdd118e27884f30be6118a6bfcf090265023e047802887db45e46ca408d811a023c87f407980f235fc10b8db2874b13d4278858307d901e603c8d9d0f4a1ba41d28d931bbe01141d18de91be70f6403d43a389ea13cc1d14d9d80f213bc27a84531b26377c02285e71c02543c1ee8dfe99c312546704d9380f213d42778d9d0f021e0c3c587a708a6364c2f38e009b2713d4278840b082a37cc6c98dfb81120fba6ced37d1b3a01e401e87ab8a7e0e3203cc079079e377a03cc07907aa35fa03cc0790822364a22cc45901c2490a03cd37d1b3a0f0c022950f1c0213d427884f321f6146c1e485e71bd237fc02b92d3092a37ec08180790f6a11a428b92d7080a1fcc9b68df280f313d427787ab08b2038403c537da9aa377cab08df32ace1e9427a84ef2ad238042f3956526fa114aab4d4d51bbe55846f995670f4a13d427884f309de1544209937d1b26115404480e507de35fc3cc92df0f1a0e8c6f4556789ea13c43c583ed07de160c0448e010826364a9bed4d51bbe012c9be5565aac237cca6a8ddf09ea13c42a88e010b060fb4ab1c78b0fe64eaaab0d4d5080a377aaafc6df227953566d994d5042e35faa6ad4d5008636cc27a84ef274e1e043c186e90f4e11540708075074b13d4279804f00ae0e946f4555789ea13bcaab54d5878a37fc9cf8de8a87f17dc13553df819a535207fc4510892304a07ec0ff01fa04049ef52158b5a4852252c64d094933a6a1f9435180e1864674555d80d22a5aaadd55b137227cc30e8914aab750d44da8619120150d630b9434aab3181430086c0aaaf4e9c22995558f521e12aa9c5fb0bf21b0298ac1dd0da24c541b655518cb619ea8fec1dd088647f2aa7c12d025e0352619c6c90c3e19746198500a39703348e551db8daa078422591daa3ab0c048ea54d38b5e534aaa4c1dd2a9155361d59129038e10eaaa5c1dd00d255268f180eea3ab01a494d91d5237d551e0a186410da20db43bb87190f8e204c44892a708fe1952a04c143281155168ea94c0aa871a5c1b6553f87564a1aa9ec305237d54d61a4926eaa431584360550f8aa243eaa84c1dd2a2d48ee91d82dca9f707741b554d58b9e109c823824aa90314aca4054c399d215d467354bf8376070405893b5298604bc06754af8d6a1aa42f7546d82360afa823c7a30ea131be0818101208d31ae1c0953c96ab2d54635834319552e6619e8b9896972d2c637540d890241d29f7ccfd19320d245b4480b806a202a117c22f2a694f5e0cf9508a76f1684a7d53338d9e52fa997c1d729a94c4e36694aea4370bcca0651358b9e486a83bc66d276d41be32893ee8a6311fc99941f983f24c4a057c0af0a6233762ab911a8a6314c435ec4e30969165e02b93d68a6333742988557842a083c7a64531aa4251b41ec86b50d5a16fc349862b19ba)) (q (ReplayFast.packedGroup 6 0x4492102c20507ee10d41d5811309be13640e584ed0016554c31784b50d7d081635c8113038e10cc253846d001617f41c2843101b6035c97884df07da18bc01485530176105a089c113040a0eaca7543ef860e4fc2102c3ef040a12d2234c3cf07aa35d21f6c5230a6a18ba170c3d527e10b1660691ee840b1364089c2e107de002c2788205022643fc21b85d90baa0e041d582c508d20fb467a89d31aae31ac227854f29d22a0a234c55321f6005429b43ed87da0cb6278832c87db13c41e783d50ae635d4589850d09ca4cb45c681231b290b162ea85d9001613c427789c719e23544635844f0aa6153ca748a80822708141f7800b0c1a1a9427881a903661a6c2778383022612a41d5849f138e354c588843b02324e442a983e100be0fb49f841138016081417084fd09e20b140898cf5065b2bac19683f585be0c143378c96865b13c467a800b0c1a1a940d481b30d361272170c5dd076a10ea089c113085a0f3c1e48dd482270b841f7843b092e13b41af86c10b320b14102800b0a1a044c97886870ce60cb4206823c85c30fbc162850d07de10ec24b84ed079e35ac36085990932081400584f102264bc434385ef1bba19cc2f3928f06562c4c6ab8b8d18be35641709488874b065c09942c5896a0fba102c3ef0016183435284f10d3613bc2fe83a5093e13bc34d81b3035213c4352800b07ea17f42ff85f109da13cc2b789d113aa2c542b3955306c20d7c1ae8d9f25ce35b46b38d65058a2f646308c89040a041c2348125043e1bba2b3c4f10baa15dc6ab42e1860e159a162c5fd0bfe17c427884f306b60d7c6cf8d6d1ace358c0838469256a1ee46b4875b05c20b122b7c4ef0d3606cc0d484f10d4a002c2bc83f48acf0b7c88c82f11589127e25483ab1622354c9439143253a2f5c6a88c5d05e61954407874b0eba44e21fac5ff0c1a0fd21d2c00b0bfe0fbc30686a509e206a40d9869b09de43fc21b85d507560e941faccf115d633d41fa849da5e6048c2728b6687eb0b7c179911918890e9600585f109e2127c4e589cd1aae0f3c1ea856f0ace0fd424e83a51bad12762f892bd1af20e962c1924707490fd600583d5079e127400585fd0bfe17c41e783f4893f002c2fe85ff0be2179c1e783d5093a0fd62078dc707ea104e27884f31bae37646c3810708d243f46d943f589e213cc11b84131bae37646e0810708d243f41fa449d9bba4af46be43ef801613d427884f3093a1e3435c85e10c7217c42ff85fd093e128c21681bf1bda37d46e4810708d21ecc3cd83f507de370c04094ac8c731ae4a2985d90016505c1d583b70c72154c87d801518d518e62ea800b09e218e49c8854f1bfa1e642f38cf28f1b127400584f109da13bc87f843b03920eac1da84fd0f3233c48d384e30f191e661e78dda8f1b45542788aeb192e2d9c67b949319e918e627884ef002a260c4e38d29255601da27ec3830aa643ec00a8ce0893b127431c41c9aaa617f42fc81c90945127624e83f70f19127600584fd0bfa1ae4a2985d90bba127429b478d80161afe2a986bf1bb60f3c3c683a51b4e179caab478d8f321e9c96046bf8016153c6fe44fd8d7230dc24f449d8d6a13f40df83f7093a10da27ec0150baa1afc35a86b909de128c89490fb09b226144ee844f10ca1e3426584fc8f1b13bc26c84e1119207f40fd81b709be0cdc44a89e50f1a251a6b8c6ad0d5655326b7c5270a560ed4252417982f200a2252d391086a10ec20081c7094a14da694cddb07a235ea61bc6b5085a30dc25144a1838210bc26b449f8942127c0e386b9087514e629c8ce299c30fe429b47b5886a10dc35c87af838e129a3c6c1230f191eb696d91bc8f4b05fc90c478d835e06a40d98343031e1e348ff479d89e213bc696478f89e613bc694478d87a23742337c1ed228919ae21a90ff092a0ed40e0853109ad15aea1e84348a7329c42278d2e8a6319ac3378536895b034c21d4463809643ea22cc6b9085a129a1f6c2df07470bcc88c8c5c8227126421781cc80f30054012813280930044a4b400b801601e402481130746361c6f9937c8747002c03c8049022614f41d187af1b450e8e005846300f201240898da302260f546ba805707860fb408983d51aea0e8c1e185e709ea13bc99e873b0f5a11621d1c1130bce010c6ca933d0e6e1fdc891400b88c60e8c02480790a7a002c1eb92df082243ec202802b009635bc25683d51af235c46b992db267912b62f3853d1b961ebc6d34463874601e402481130016118c1e483d51baa4aec6bb4463874601e402481130a7a002c2568dd508c61ebc6d244ad8092179c27a84ef1b05118e95d84111add0e8e02483a308c6179c27a84ef08a61e943748d851bc5118e1e48de2874701e402481131bb6002c1d192df1af50e8e10b8dac8227179c29e83cf2582372c3d287a70dd21e0c6c291130712457440d847b007214e420684ac809301e429e8049022637741e78dfd08c6120423d8d9b1bee15ac24a8de507461ba429887811bde0e3401c8d8c8ad7043c23984c727ae105a231c53d1bba0f3c6fe84f309de0e243c086e90f6236142318de51bee12546f484f109e6349a089c23b022514c627a84f11bf5044e6c7804900f2102c3ce811300f20f3c2988079079e15aa089cd871bae36cc3cc878d0f4e1e3c6ba8d851baa0f6c02b81131bb2) (ReplayFast.packedGroup 6 0x35c42778cf90796002a0a7c113029e104c00543ef829e044c00583ef08271a3431743ef840a13cc27781130016153c2a9869b035206bc35081c90c1a0fdc270868d082e2e146a5809d0bb2351c370953519750e8e10281c902261ab435483f7086a104c24a84ae839712d425783ab03950b162a9862e840b13640e4c11307461b6c0a7800b0c5e142c08983a30dc608140e484f109e60fd416286e31ae22bac1828c96874713bc27881c9040a0e8c1818cc0874713bc2788113039208141d184a519e10e8e27884ef09e634fc16f86ad0d560eac0e58b1102320e8a102c1c9029e044c005860d0d4a13c40d481b30d3613cc27782051a7e11a467883ab0caa0fbc40c862f0efa0db436e8cc088d3081408984f109de11b42348d550db2179c6a844698392126c40c877d101e1d7410281130d5213c40d481b309de129466084692971129608984f109de1b846a8844f04b62a02236c1c909360814089800b0c1a1a8427881a903661a6c277846d0ae63542236c6d90dc235542368cc08937002c30686a50d361952236c6a9101e204440c875d10121df433e8469a41e0d2419e8c291716321c875946704ca29a462e4205839213cc08986df09e208142ba8d40840b044c36f84f1040a11a467984a91ae111a610281130db61b7c0e4814f001618bc005860d0d4a13c40d481b30d36154c234805f27e22c4a102c1130dc61b6c0e4814f0016183435284f1035206cc34d82050952195431788190aa61df42368add192e4fc402f846888db06a434d836c840b002c10283cb8a9e179c6fe420582261b6c0a7862f0015072610283cb029e044c00584f10db607246b88cf507ea18ba0e4c50b0225053e089814f0a16044c0a786e308da072424d44a18cfe48b4a5c449b89e613c46a18cb90936002c30686a503521a6c98741c98226053c36d86df08da002c2fe86ad0d56072c1d584a3221a071c87f81c9080a1e620e4c00b0c1a1a9435084f10d3633d46798cf7188a2bac17986551022179ca68414f88da002c2fe85350a66147c08986b10d5a1aac27884f309de34fc0e583ab19e2072425181bf0372071c0a78b1121fe0fec25084f109da13bc6968df51af64b7c7348ddb08fa3662250c4f109de017c0358d291502102464541c989de11b427881130d561ab400585fd09e634fc0e481ca88db044c35486ad001617f41fb8413886a128487f42e1869254120e5c7af087507261d584b48227002c277811303920b840e585fb0bfa104c3da83ab0f3a128487f85d519ca15dc69944138392044c27884ef07ee34b2200c1211835072e17081c9022613bc20984010396269c236939107ee19aa236c4ef0392044c00584130a9e44f469983f70016153c2a9860d0d4206bc0d484ef09c2137c20b8b7b1a6e02742b7834318fa08dc9a141cb85c20724089800b09de072c2a983f524ce33920e5c2e1082610040e4811309da13bc4d381ca88030e141c183810ad5072e9c88d6f094a14c429b840121fe072c23686c088270724089879c87eb002c2a9879885c30724089878e8393159c089800b09e213b42b680e1039212a426c84e30a720b841ad8412839316ac0dc81bb23da072408984f109b2338a0e4c4d90ada0f0c0708113001613c427685390baa138c0e483f48adb044c278866f255615b2337c11309e212a426c8ce30af234c2170c4f11a6212a46718b010016183435281a903661a6c657830505c115b626c8a708acf044c27884f309b2349a24dc4f109e60b1665c83051611044e08984e30589044e16284e5058a044c2b382c509b2002c24d8633058a044c27884f31a8a15b465c8b09292a316431cc30922c915b6a498b088acf13c427984d91705104e2ea955307eb0fd431742c5822613cc27785671a9613c469f849b0016183435081a90d360b142d092f10cf617c42fd85fd103e1d9c31c8b8507ee103c20a84d70f4a070464291bb0686307ca7392af1a8e104c23e8deb0ada15cc6cb463989e213bc27984e11a7d0b1608984f309de159c6a584f11a7e002c30686a1035e06a41628553227a351c2ecc3f709c2105c5c2809d0ade0d0c642849f82fe1e9423a849e8adf30ac8b842c58016159c08984f309de352c2788d3f0c1a1a840d781a90d3618bc2fe83f709c21e945c28c8506860b14585456789e213bc279811309be34fa27ec17f093f19c4199449d904e1df41b5449b8226352408984f109e613646a1432d86920b12102c4f109e6350a089c00b09e213b408981bb0396034c102832d079616ac2548cf51506113c6ab85d52aa64bc42f743cb89e213bc6a9432d89de13c40898205065a0f2c67883ab01a62a04005860d0d4a13c40d481b30d3613bc588849d18ba0bcc24d449d8c1a4a7408c911905be126a1f7c60d0aa60f8402f83ef16210f2e27884ef040a044c069832d1502002c2278d510baa0f2c1fac54f0bdd0f2e0e584ed001613c427780d31502113c6a885d52aa64834317432d80160cb41e58553080a138c96887b487970cb408981bb0b5612a410280d307ea0f2c24e83c500fa35da24ec07d1ae90f2e1e883cb1ba90fd6005860d0d4a13c40d481b30d362bac52e83f5093701a49f8432d822606ec2d584a9040a036c06981cb001613b4219842f092e554c36092f10d0e18bc2a9832d082e5334234446d8d66126c25044318fe6)))) (q (q (q (ReplayFast.packedGroup 6 0x13bc07680b112fa2564470835906fe0e0c4b8895d019a25e427488b703aa345449c841712ca027448e89610e5a222249cc9390fb621544b68889028625e4058897d09be25a48e081af12c124e6076897112f22564470895d019a21544b684ef06b224e437b4979816225f426f896902d213a445b497187020e0c63849398286222242ac0b109c625f2076c95904c602c44be837f070616d420b8855016225f4271896d12e213a445b81d112b22384062809d01da1c243f0850512f120160ef80ec816324e440285a118c225b41bf838312e22154058841692e3114422389711a32257249ccc61191e25b2058c939016222da647cd270d9213bc647895911c20d646518d1d0fd9328e6578978900b31844b686c9127222dc4028ca312f120164028c6112da1b244128d1d8fc61402402c80512e231844b68939116e0dfc1c18d1912ba111c42a8d17816616e420b480598c225b468e8d1712b223842e288049a2f0e041c184451a2d34764ac88e10b8a21540ef845126bd318649c84e5116d24e6647895911c20d641bf838312f232bc3628d271a5225b449c83431a7e1fa440f8c6103a22154a7485a10d0131864ac88e106b225e465786c5191e349c694896d1a7e20b449c81671a3a1cbc694896d123a259449c834312f213644b48c6112c134fe27884d912d124e649c81cf111124e66478385070624e43d2896902d225e43628caf12b223841ac8d2709e220b468e872f123a2594a308960923b0e041c2929d123a05044444c8f87060e1432e8c8e9a53349c4bc86c5195e2564470835907060e1427781d523821f6c3f187ed20f2323a693c95911c20e041c185c10b9e10d44ae4d1d92b223841c08383018a033468b88549a330e041c18c889a2f31c44ae495984aa256268ac5a10b6a4d8c4b84d0f85322062449c1432451221644987a511091cb639692009a0b0e041c28141028633de495929d13792136426929d10c133d60db914499e34f0c4204ce18ebe4a8266bccd713c61b4c4f54cd78d9a1b3c4ef4cc183ca0dca65dca5924c925661298958997322c494e88c2995f0e041c286430c82247494e8964994713844b489610c2e55424acc25712b1325e094861f286d25664b8837f070246242bb83e112b110f62f0843c991f24e432d87a512d110f61c0838301ba10f2644c5d50869321e8ee9223249532161c083850282050c4d14c7584ca09bc90d89209347248494e89a298c3196c8e986c50c2e1f34a31476583b6291c3b2921a97ef0d241904b5186422d445fb4c5f867a0342347c68f05562062347c68f1dca0a54768468f85260ab47b946898d1e1a243604c5d881643fa62cd55508ad31161378310986f3cd423e90d698570cf49584c27887e30b20b1c1630eed16362c6858f0d81307e0a082f3253530361d8865128a12eb6152829d21252e662de85b10a6d2e2ea128a9d02522af25c2cb7d196634cca0d8d3a97070adc1884b73898e13aa5b3d4a916ce2d341a48c8e96cf0cec5cc4b458c8e050ca0e9212891f117c2474b2d9f3e3edc23e8ee09617150429f853b1f410b961728bac891f050c0b09131091d2c261a58c74960319441864af78dba4cd2575c03907192b761e0852508052b6ea9285a6958b00f41c64a838f362b6a538c3152632089a52ec511071928ee2238afa93ab050ca0e940893a70c1c0a1943b281127462ea94b2939b1944a1449cb898e04624e3c33325c9269eaac8476930b021c8ab49838bfa209e263847685330a6415582af1df9206640c82970552410240ccf1305223c020c2c0c709ea1ddc3bd87190e1606d40acc159030a039a408c14125ee486a3e7c33b23d11f160b3834303210ede2ea83b708750c865968b5116be2d120d3c4fb249d03c610e832081d703ac0d380f08f7b0d5c0a0872e8f7306fc19947b3a382121c3de87dc8f5f1b2c0b4926e8f5b192c16d82dd04e60c423cec66d28bd1d862e282010ec2091a3cdc799160d08161a082048f3309742ba8b048ec31d84164478f860646fa3c6c201018a1714411922301dd1d6e184906e8ddf132423845398a8e14e235fce771e091ac617d83070e191a9608c929c8d430ac4188469788be4a9a33ec15f0cdf0764613466b820e50fa2ecc107263e50fa2b6c3cf0ad915be01c915c814300dc88b92c5014115b651d80a488b700e46c0845a8ad70c0c9ec4567963a0c046664539806e1eb2276c301164112960fd8250893709c416a446d82de0682209c0350312029a1fac1d903ba28221f7d4d30d250f2e0fb80870dcd0e8e0fa9262865b00649b6420585ce099c321865d040a203c9e542058eba1d9ca7141c98a0e44fca6041b3a36648dc41741af8d2e1a5422f8491098206a63e787c4822751dc0ae400b89ea072408984f1001606cc2798d0f0952335c2bc8d16801706cc8aa81130016183435084f509e206bc0d4869b0392328c1028d191a0a13945b9832d15ed081627181b2839313640d9c4ef09ea044c0e48b750366002a0bcc17d02f1023e020808e836713bc27a860d0d4a06a40d9869b1a0e347457c8123060e4bca0e4c11309ea13c427784e11a29053e615867e8227002c0d7869b09de044c0e4820507460fbc6b8814f0aa6153c1fa83cb0db21b8464c841309c2105c5b493ef08d30274937441387ee07221e5c3a3029e0fd4102811307de) (ReplayFast.packedGroup 6 0x43bc45092b2923b22dc46987e11002184c4f5891d029e335c4da85e892a3053c469861319ae27ac48e88b70fc220042f4814f13c6184c4f588d30fc21c243f3877d116e256421e899d12a221c44dac5a1131125460f094c1018e086407748b78c2627ac0a789e308a222da469c14f13c6184c66b89eb0a0e140445bc871088a25c44ce4613829e278c1bf8383070a184c3d284df12a227cc36484e111a607541a18167239e5234450c5a11141184e4eb861309d222da4c4c37f070653a245bc8b711a524c620d8d7a916f053c4f181d51a32267445b91b30a0602c4223826110e122de0b4814f13c607544da87dd0e4630042da837f07060634450c09d082d184e0a789e3136a275c68c899d0a6614841c2862f13e613ac45088710c26111c4e0845f095e4352450c37f0706345a312c37f070a429c24090d68c270e041c2929d1262196c0a789e3136a34644ce8871088e4e1c3ef87db0e321f344c484c10356228445b90d7029e278c68c899d10e2111c4da86130c3e12d41bf838507863cbc31290a69143053c4f1887103be046c450919502b5262668c899d029e278c9c387dd10121f9c22381df018e196c36489b509de0dfc1c18989033e105c2d0867b08f6427c45084bb0f79262668c899d136a0dfc1c08383131211fc23e909c931326d41bf89699e6a11ec78c414f8a66148427184d90c5e275c0a789691381053e0a784e511a634644ce89b5004e0dfc00b8383114204cc09188b71ad212a44c48d7b1afa3c6420d8f169afb11ec1e28f349af70dfc1c08f2508f63c524b4c14f09ca234c4da8d19133a117c4b48c011ad30e041c183851e523cbc20d8f2092d313944b44c6189023b140cf8f28829f3184058825b029d318663081d309c627cc1a4814f09b2275c32d837f070653a4534c5a12465053e63084d913ae05a427189f30cb635a429985210c5e13941bf838310e207440a784170b42029c286850b14d236ac0584a698b4226d48a28a692412300609188a094d30d8c4ac88f7136a009c1bf8017070a0d2c534414f98c221c40e884d913ae05a427189f31ad214cc290862f09ca26d4013837f002e0e1404e80a70a1a142ca9a8959016223dc0a7834b228a29a6386830902665104498414f813a318426c89d702d2138c4f9865b1ad226d41bf8191029e1c843e6952d08f630023f7c1db278110964338d1509e234fc3ae86f70fde29a40b6826524f625221cec7db0f421f7c3e3940b073a06c42124d798d9e46723f7c8cb1a7e219c0b48d150ded01de03b89388de314f437887ee9aef073c0eb88449aab0e041c286411aa935d61a382f90efd349e1c183850fd241e432d8d269ae714cc290852f0a520e041c286410c86223c94e88809adf09840584d6d816235ae370938c99ef0e041c286410c8633da6b4c6c70d8a27aa4ddc4f309e226ea6b3c30527d1345606380c51a2922161c1838511093596184826f0579247e1c08385123e4a744c7484d87020e144264d6387020e140a181410e5935663678381070a19549c18d558c861cb2474c381070a236c94e88e899730e041c286410c8632e26a5c5cf263535261c0838525ea51c46a2c9bb253a249a6a1c3490f5d3506a7c88ca8e8717dc3a14d3f86a60d644ac88ee9a53087411e4d2793921e944a44d1d8b86171468ac995087a23ba657c0c710bd328e1a4914124d61f02647c4e91195318627288d297ef26fc130886096a317144cc4a5d83a605a40c7497d8cb61b2c33f497984c2510a0e2c1c50d8125b615b813692cb25644734743820e0c54136874322d92586224912a8f2f0f1420d8aeb0f2e4452480c173065d10c6882843083270f3c86040e98326074407440a7814e0f0c49c801f002e01ea37ac2ab05523cf21f8c25d016104c65fb8b50814f029c4b0837f0262420c9d387890f0a1cf43fb83f1070642241bf90830a66148431b8675275a16fc84843f1804e005c849933d026e3c42098c0a712c204c437a82ab05220aa41f893a70f0a1fdc48082a9055614cc0138521002e04e431b8f3c9203009c00b83830cea04e479e8f2b0d224eb479d46f58a66009c2908017120204e431a88b687e30dfc00b90490f3e3c72098c0a712c214cc0138521002e04c427489010c6e04dc45b413185560aa429980270a42005c2748637026e3cf2053c9610dea3d7c4b28f9107023e941c18fab06fe3e7c013801712da3a8404483f10826029c0988ee087e31be4380878b0f120e34288808907e125b637a82371ebd25961bf8f9f007208dc75046f587063eac4b08533004e1bd43a3916d06260a0c7b783151f211bd61c18fab0b16022c1c08fa50dea0fc61f8841b1f6525864b0828720c225924b4c027002e04ca4b2c3811f4a0e0c7d58fb3083625844b280e1016a3a8401c808901461be4380878b0f1229741f84965a31224e24b0c37f1f3e0a1c49c89610e6a259488b80371d8203d48c4496586fe15047cf496186fe3e7c2a0837f0706428c4b08f9f03e60e14856838121320dd480095270aba418c28c85f30bee42d4159904892c3160c2c590b3047240ba4aec26f05ae0b5435987b89273392410b82111e9924762e285c3133a10f447b48e186fe0e0c1c290a308f6433245bc37f070a222679b90b51e7a11f486e48558d661a4a396c935253a2712076c35706b2236a058c85512da)) (q (ReplayFast.packedGroup 6 0x229449a86cf03b653ca1d4c6af029e0e041c183850c2e186c470847b2176139434d83c513ce2bac45284af0f02122494e81af0dd224d43ef83a919c11abe013801707060e14357847b090204cc79446af8a6614843178027002e0e0c1c290cf08fa04cc796469b87060e1423d8c608c271b3c28042ed86fe0e0c1c2909f08f6431a0c7c383219502a61c0838512824a7448c402385da13940a7818f0d8a008c4608cb9015202c419e8879060a07649ea945c8153009c00b813300460d8c4ac88a9118214cc29080a90c5e0dfc1c28613288222c2309c02310f214cc29080a90c5e2304309814f06fe0e1418483070d7d184e0c7814f0046230430b85330a4202a4317802706fe005c1c28139115a0d0484242ed85da008c0a7818f119623043578959115202c412e825b119e494442243f185e651a2176c14f031e1b1432e835506360fc442089a9124213bc17684d712b202c44c688e70b9e1fb43f191c103b61e621f8c4e1014e0c6c0a7818f0d8a0d541c083850d3613bc357895901620fc431d86430c26129c46d816d027a35cc0ed91c10fb6097437b892f018a096c46943f187e213bc30b86c50cba0d541bf83830fd2207c33d85a10e3f02f420b43f18d5e25641c08383070a0fc43da88a116a2238a1f8c3f10d5f19740f08c5e85db0cf417693ba8d37063c0a78617063619742998521015218bc1aa838119ee272449584f102da1a6c8fc86af13be34644ca871f08421074861471f8d8a19741aa87eb0fd2204c40f945d288e0b7c6b646af99ee1b1468e87eb1026517417988968d3733dc362865d06aa1f343b8881f0fda511c68e80b104ba277a0d4c99d035220ba26bc43d12e23464473885f1362141c2e2917686370e041c2929d014f12bc053418f804602a40a78381070a26e446b818f253a271427289e7211e13844ed418f8152008c46b818f062f13944f3418f815224d401188d7031e053c6aa89b906aa0e041c184ef0d9e0c5c4ed816d035e1f6c3e687e9240e13042e0831b086a268218dc4610b0e06bc3ef8813107e0dd41bf83810b9e170c2e5842111f627bc4ac82ed1ab216e430d847b225e426a18bc0a90046138446b41af8a0a076c452418f87060e1432b8661266e276a011c5330a4202a43178313029e009c011852f06fe0e140b3885b137206bc4f386cf03aa47043ed87dd0fce1c8c3be869b0e3e256411a88fb09ae0a1449a8317031e046ca20431786fe0e1418d83172036407c23d901c89af216c054871f12b223ec058814f035e279c0ea86cf137247043ed87e70efa1a6c32b8383070a19844ed84d7038206dc3ee872322ce24543a583090efe0c6c8a286af249626823bfc85b0152053c4dc81af13ce059c8d488a48e3f053c054885b035e279c0ea86cf23821f9c3be833b06061dfa34dc1d50d9e13bc6aa83550fd21a6c47d895906760daa34dc5cf0b8a07b64d08d1913dd06be0a783550152216c4dc816703060c4c013802307020e1427b88290e3e1a6c36686d113de25640588d1911f607b44d084d9019a06044ed81af138a4a7449a88a505e6358c0e78123182d06be1ad801f004606bc09e89789053198426c89da8e3f053c1aa80a910b626e46aa838107060e1438f89a1087a346426c88fb13de1ed44dd89db0b8a20a44e2471f829e02a442d89b91aaa1c7c4f784d913b620b412b88fa905b13d40b3835507020e142e780cd105a1fb43b8882f138a4a7449a88a5039e1ef238fc4f5029e0d54054885b137235541c083850b8620b43f6871f0ee213644ed882f138a4a7449a88a505e6358c90b485b90b6223442d8841029e1b1432e816706aa073c64288e911ce23cc4c6870f12e2031442f470f87020e0c1c2870f135213643da8435137617048a748f389ea352a474cc85039e053c21e8959131a359c27a877b036a095465748b7931a25c442f485b8686053c0c185330a4202a4317802706fe005c1c2861702664212054c4df015120a6414882e908f0764a604841829e0e041c2891c8153138c47980a904be27240a783f10d9e218c68c899128f61f9c3be878e815323cc0a780a90b6a05b4189837f0706105c64784e9013a0fc43688d4124dd02a62da814f06fe0e0c05484e9118235e43ee8723082e027491f83f0815313a40a7908f0d9e346433084f106aa0e041c280a9197222f4461929d116225444ac88a90b9e1fa43ed850503b621e2054c0a922f62562054c14f211e346405388b703aa053c367816d0cc213c41aa80a904c22102054c14f1af21f9c0ea816d09e202a447188e9018e1ef443e40a9829e1b3c1aa8381070a0314a48813d108e247c2e780a90c765432423cd790fce0754367816d09e20d5432187bd0152173c445484190b6211c42680cd0b9e4f1c42048f3829e0e041c1838519ae23dc4d889df139e423c4df929d125e26d44d1895911e6173c3da899893470bb49dd833b134526d61c08385211e26fc94e892f0c860d5405489a389d2233a4cec45f284d2546176927e923b190432189a291ef15d40a748d38cc213c41aa814f07020e0c1c2885f211e2184426864311a61fa43ed8cf1088a1ed442d48d38b86171442d843d108d22de8bd80b09143170c2e788f290e30bb48df461387020e1432086431a89053e0a789e306fe0e0c30989eb19ae234c3f08801116e254447b891d10e2) (ReplayFast.packedGroup 6 0xdfc00b83852156435c23e896909ca04ca05fc023029e0e0c1c28841127e26e43d286c5134a13c432d81ed01d2263468c84d7136226a42b980be81d326e41c28383004624fc3d289a509e2041407480bf930202fc13040e9873a06bc1c1838101d20f1c85c40e9873a06bc0a789b9070a0e0c011893f0f4a2694082883d0a661484317837507d20e7c30a860f078e1394460841d0b86172c2e78423136214641d488e704b21e044ac885f07224ebc1a4803301d110760f683850706008c49f87a5134a196c278814f0d8a21043f687e90f461dcc89a88e712b2359c446439f87020f1c861439d835e053c4dc86c5070a0e0c011893f0f4a269432d810503da13c442085330a4218bc1bf8381073a0fa484a84210fd61d7c27288c1017e26041cf888d213a0dfc1c281af214e26e4011893f107a053c30c86152ab64de463a9044873b0dfc1c1909e820b0e0c0d7837f083a427c20e81af029e26e41c28383004624fc3d289a51352184c3ed87cd23f2196c25e810509e21b1442081ed0fd2172c2e3883d06ea1a6c30a860f0a321cc43c087b707120e74232469b835e14cc290862f031d10764d4814f035e26e41c28383004624fc3d289a50c2613c436287db0cb621040f687e90b96171c29985210c5e0e04210841d2186053c41e83750c2a183c28c87810af20e2220ec37f070242521d4c6150c1e466a0f6c35306b225920d7c023029e0e0c1c2800b035e210449f89b90f4a1b144d2865b03da26a420e898d075213aa20ec43d09ae0d6447343a987060dfc223844510be345c4d8426189ca23020f6c1af1372002c1c0838309ca230405f898103da263468c8c711362113c42f41ed801602fc4c083850706008c49f87a5134a196c0a786c51082110422189b110be096447383590b9e1fa43b992031add02fe1c28383004624fc3d289a502d2196c0a786c510820dfc1c0888d190a073c05f898d03da239c4ac8349060a498491041ed86b2352a05fc1cf190a0e041c1843d086e239c05f83590e1d06be29985210c5e053c1d4869b035e1074130847d0efe1364396841b0d5e1e6436686c503d91e66011814f07020e0c3cc8991110a31c46bb83071a911e660138017026614cc290862f0046053c297852907020e0c22f89c51282263c461888f18e2524ca4a8d770162248ca1c8d650696240a396c47d004e005c1c0872c8eff1a6c130847d083a06bc1d485330a4218bc0118027002e0e041c1838509d61e944a48829127a106c396c1331e49098620e81af075214cc290862f00460e041c18385218a106c13084eb0f4a252449e8d1918e21e62130c14f04c21a6c1c0841d0a6614843178385218a0ea420d81af0d5e0e14013801702663ce401e814f0d8a0e0486283c5083637e4011837f070613643bf865b0e5a13043e6881f2aa216848ae84170f021e2c924823720691dfe463812311091cb6362800b07020e0c0b4865b117a21e465c88c3086a4a9c2e092e284c30e0420e85330a4218bc1c290c50752106c0d78023029e0e0c4aa88d70f4a276c0b48260883b06bc0a7861711ae0e141c1802312aa1e944ed81690d36120423d8027002e09840998d6884c3235c005838107061abc4d089c5087a31c421b88fb10ea02fc1ac81d1114a358c3e541af8d36053c27281af0c2e11ec24089e7114a35541c0838503b6358c28287df0e321f1c0ae849105e61cb20d7c4e5075214cc290862f029e0e041c18385035e4374862841b095e12243da883e835f1384272869b075214cc290862f029e11f40d7882d08be1dfa0d7c4e506fe0e041c1841b1bce3c940cf84170b4206bc4e484450b72273a0d7c41d001612e422f82611aaa279c3679177035d09860058381070a1b14aa88825103e1f8c3f4864319ee111c22291b3109a02c41308bf7253a24ba34dc69b09c21a6c1d4814f06fe0e041c288510c2e276c27289e710b6425c20d89a112e2346443a845113dd216e30b847f08be107c4e248518a661484317837f070a42c434d838307024274416845f029e13943bfc77f1a3220fa3bfc14f0efe20fe4d0891f132a0fc4445477f87020e0c1c289710f6a21843bf89bc905b0e041c18385132213944b88d190f6a2724431877f88a254ea34dc5330a4218bc0a7802706fe005c1c2869b2162185c46b8133114a048c78d469b8a661484317802306fe0e041c183850d3642743bf84eb0f4a24f44a4882992e234643ccc85108a225323bfc37f0a661484317869b07060e0484e8023029e009c00b84d90d5e1e6422f88c702661dfc442479986fe14cc01385210a5e14a400b88c30266223c3bfc1231e3d1abe1c08383070a12243da891f134222f4a4a888a8d370ea429985210c5e008c0a78027002e0e041c183850c2e11fc4aa87a513b6117c4e287b5134204cc49843a98a6614843178023029e009c1bf801707060e141d490a1214a185c23f89551e2e1e944ed845f138a04cc20fc381070a4a7449a84e513ce22940d781db1ac60bcc8dc43a98d5e138435784e50a661484317838307521abc1c290cf08fa3cb40cf8381217a37c4869837f082e1684005814f07020e0c1c284af253a1ed434d86c50efe33dc4e4841f13291dfe0a786c50efe220449381db2aa2470c282477f829e1b1400580230c860fc44458885083f107c8e2955087e3190c1f8469b93ce))) (q (q (ReplayFast.packedGroup 6 0x236418b838104b223741c288df11b20d140e988f10daa0bdc1c7c3690ef61c9c8d74381873e0e1446f88f90702229c1a4838f11b20ea43bd87730e4e1d9c1f488eb020a237495783c705db046c14d82ec87d30e1446f8169194621ea1c7c8f9070a237c1c088a70692074c1cf81fd071e4f9c3bd8727057e046c1e388dd020a297447543c7870a46bc46f438f873e07f49834381873e07f41c782df07020bde1c288df05ee21ea1c7c8f90746237432e838511be0cf447886d5071e21ec0ec922f10390e7e1cf83ec87530e1446f87c110f50e8e0fe81fb12010e7e0fd839f016a0e721d0c5bf017a41a21cfc38504c50e762df823c871f07ec2d080bd04790e1647a825d0aea23c21c1ccc100f10e0615d88d886ff096c1bac01d002a0c6e03a9504862f048443d42ed83fa20647ca42619ff23e541048e70820b05fc082425983fa07ec8d241f983aa291a0f6c6b30d5633d4199415d8c86050438c875f1026057490d865502364a2a0f4cc1b08a228d20d7c6d72a91063e72c8e5f0bee3a120b5c55d0745053e01990de82270d0c601410583fa07ec338833681db074c0e8885281d303a41a38345170103a66108349166902fe0ec9545112102c62a4838e8153179c78540a7aa06386a03bc1b92289009e3c59248804706fc418401f86a605a498e4017814e0e14011801f00ee076c0a786cf01d2009c1bf8017070202a409988c1197214143ef87190ebe204c32a8f37095e4a7445892a10422307a054c4e9017d008e0a780770d9e007c05f8023016224fc8ce84df0fbe25143e380ed289a0bcc34b80a881db007c0118141028602a2058c0b1029e007c182927f00ed02c61c283830f4a053c03b86cf003e256405380b103da269464288e72922031406688b68163053c03b86cf003e03a41bf838124ba017c49c83e10969029e00f8307029d01de00f80e9017e008c0a789a9129234fc68284df139201dc43381d71a2a03b405886dd020a029c16f82f305fe45144958907036e504a082c0e9191e02fa076c0e900ee219c68a801f03ae02fc26f89c9004625243348d05029e33dc69f89a90da20c14a2b8907014e232ca33892b084a49ca053c4f101d901de07480bf09be2724278801f1a0a34fc4d4814f12e213a44ca88cb039e048c0b48077060a305c066825511dd01de07480bf09be272427488cb02d2007c4d48123039e25c44ca84f11a0a34fc4ac80b111de1b740f480cd228a0b7c60b401f803e01dc05f814f06fe0e041c183e10aea227c2da80f5082d01de05f84e901d2053c03b88970d9e14148ce81df108901de3ef881301d2053c29980270a4214bc294801707020e1403b88970d9e223c6b98133253a220405382f10ca9029e446814f0c1a187443f82c1061e22041bf838506c62564a20887c80ef122407480a6803f007c05f85bf1311007e074801f002e12d403b40ed8246044a074c4e3017f03a407688d704b202fc0d785330a4218bc013837f002e2294099812312d235a2076c0ed062e03a60a785330a4218bc0d780bf0c2e03a408280bf029e185c36280ed04b213d40d785330a4218bc011838107060e144a48d3f19ee1e944e495512186207c69384212195041605f814f0c2e1b14076825909ea06bc29985210c5e0e041c1810502d634fc67b892b112e0bcca2e880f2196430c2108d2682d702fc0a7861702d602c48b285330a4218bc0d7818f0b0602fc011802706fe005c1c083852156430c86b9151202211f40fa855d1e6a04dc158828726f241320b5c105017e053c30b81af0a6614843178363290e0c3c839410582d60e041c2929d020905ae1c08385253a02fc0a7861701da06bc29985210c5e008c1c18949137a1e94a1889c881db03b427f831a81db053c0d780bf04c2184c3ef8813004603b40b5891881db053c0d780bf04c2184c3ef881301da05ae32182f128b903b61c283830f4a053c0d782610c261f7440481f90d9e0dfc493865b2aa219fc2d080ed12b20d2438f88b081db14cc290862f03f2053c3678261017e06bc30987dd1012554432d87db0f421f7c3df87e30fce096427a837507020e1407688db0b9e033421391350fda0fac1f4863b0c8218f431f8923094e220409e81db0e5e12ec0b58483090a40542a2803d074509860fc814f035e02fc1c28383004625543d289db0c261f7c4098d590a661484317838105e224d494e9431138907e60a786cf09fe096427a80bf035e008c1bf838107060e1430b861d0c361844aad89551aaa1e944ed86130fbe1f8c3e382ed07d207e449a8357133a2714130847b0972425421087ec84c30e141c1802312aa1e9405f81af0a661484317814f0c4a107c27541f9870a0e0c4aa87a513b60dd41c0929d04de271422f90bf0922412c1d0814703f1096612c80bf035e14cc290862f0046053c1bf8383070a098485590d721b611f44b4839d0d8a0e7c49e89950f4a184c4c884eb0fba067c40484170b4255421cfc38107060e143da84ae873b0e041c1838512aa26843d287b513b6117c4e2426184b202fc0d7814f07020e0c30b861b05da26844f3843d12e2346421a88fb10ea27bc2e090ef03be43d49af4259817e053c08284e50d5d041605f81af0046053c013801707060e14082861712aa271445287a509ca276c09994ff11ad041605f81af0a66148431780e9804e) (ReplayFast.packedGroup 6 0x7f40fd83310d6a0cbc0b9815d116a1b2c1f381c1035e00941b687730e96472c87f88ba804b077405a884280070d1c0d782010476103408283130a6a07f401281fb201a3d247e58fd70a8e16140018477201102860ae81fd03f60cbc0b982e305ee0c2c18b88b505d206bc082820102ca0cc432b8313047a102c45a8347115607f40fd80a11d223a9c7528eaf09ea3aa42c5808b0e8a441499287590e6a3a2c15b8eb5000a1f92050c8b5068e06bc46281fd03f612f429080370a463f2c7eb808717ca14442e493270142131441187530fad148e01b81fb22da02242078fc925b24c82290c1fb1e7e45b47a444bd881e1d1c37f84bd0a3300dc26b44bd83f63cfc7a3803925910c5e0d7815d03fa07ec197817305c60bdc185820106260d2c18b84bd047a102c28c8f3f1e923a448b68747081e1bfc7a3803909ad14661a5851909ea441439a9321081e3ab228cc34b006e4da426b44f583f63a948b68eae89af06bc11f81fb0b72098c07092e9014602247e544bd8476129618981fb1e9e3f3c206900d22da441439a84112642400a18bc15d06920d2c17b81fd03f60cbc0b9830b0b4208f425d84a5062d12ee08283130a6a07f401281fb1e7e3f0c2a384111f9200fc99384771f990c5e0ae81fb0b4208f4189831708223d1c2a2840d1e9245b4415910529d21fcc7a5896110a50c5e2c281fb0b4208f404e831303fa151c18b84111faa4c8439a910522da10347eb4317820a05744b384f103fa07ec19781650662195c18981af000613043eb8729031a4c9406487bd110d000e2fb8003264d0c2e48d8349115d0b8e0ae81af06160804171430b83fa07ec19781730662195c17b81051236249425d88ae85c70bdc0ae8317050e0b8c1858fde8977074c3d7842124650c5e0ae8313020a07f40fd832f02e63f1c0b281af062e22d446286cb05d20d9c3bd87730ee21d2c8e5882b23f10c5e7a281fb1f8e0c4c18b8ff70816103c7f88fef22da4564990431782ba04140fe81fb065e168411e809d02ca0c5c4b386cb2a690c5e0ae81fd03f60cbc2d0823d062e02740b28191094b02d40764317813a1ebc0fd81fd065e070419886b5035e1c843a587cd239644844ad83e721fd057612d815c85ef07f40fd8331065e1acca07415d835e0c5c17b825d02ba21cc92889ec82bb0e7c12e831705ee129443581df0d9207f40fd95051c52057448583410696252c48088cc82bb0b7c18489e9113624b40ae946e894b0c5c17b8385870a49440d744218b424dd21e3c1fb1f8e08247aa437580d2228a18bc31706e90e162ba886e862f097400a853503fa009429183170c620f1c48583258aea1c3218bc4e507da391a17bc25d13c215d44ee420d939a12ba0d7c2f704ae06ba103ceb104163a7a0d7c2f704a6129419282f7062e0834103886b132e27744b788cd088e031c36b8421035e252c2df833b20d2027466c4207841a129419282f7062e108410393a50b7e41a404e83a3070a25ac25cc8c90676251a1c2c38512b6477438487e10a0d0e1622886d309720cec45d80c7070a21da25cc4510da624ec063838511050e8e429884f0676210a103c2f7062e0e8c103845109710e8e19282f7062e264c432844928b10836252832505ee0c5c0fd80bd074608f42d085bf035e08344b58993128e279443284490b860cf4a84420d841a2164429884f10e6170c22281e1067a545a106c01d002a11440ef84bb097a01d410644bd897a135c4ad85c326bd135e403833d0b86267a25ec93b126e170c40344bb88a2081e00e80151f1a3fcc10480751cd906be19282f7062e21ac4cb89dd12de252c4f68447018e0cf47c68ff30412081c0d744b9888a2162252c25505ed12267f5820b1f05108e0f09360864b0bdc12a832487d70774a604337939a12c2192c1fd07d61aa40fd82f70d5a09440e083370dc61b6c27293a503fa0fac35481fb05ee1ab412881c1066e1b8c36d86c304ae108c21e8325135a15d44d9443d919a15d4468432585ee095c192842793da15d44f8432585ee0c5c1928427086315d44ba442783a247a43bd87750e162024213899b0892394c88e4427a88e185c4be842589b2250a211c86b10a6210c439885d10de213c8f4922d288d10860fe81fb065e0cc40e086b509490fae17b83eb073e007418b852b084212a41e083e10822103c8344421862e14d4012801d0a5616ac1f184d9037206ec1e08477094a1ae4251441f80d2221a192d3a505ee095c4b788cd13da0c944a5441d89b2100a1f5c3172902095c291801521f60e7c1e6897f10ae261c224926487d3489c7038e04878f04dc347439f803a005403a43858602552a18bc0dd0bc212920d4c64703510bde1cf88a7070a237c18b88f906920bdc00e801504be0c6a18bc31709c623b218bc39f114e0bdc1c288df03f61b5c18b88f904b216dc46e8213842608f218bc38511be1b5c1cf88a703a607f40fd8349062e2374082833111d6195c3d79233013a16848344317870a237c1cf88a703a60c5c109c09d04250ea6034815e864b19740b386cb03a6480c10992330ee61dd43b38809064a439421893a2873f0bdc1c0c0bd0b7241a218bc2f7070a237c83485a10b6e23e419e865d24650bde17b88a709d20e0217bc38104b223741cf838511be23c436a81fd03a60bdc19d82bf0576046c16f838e85ef)) (q (ReplayFast.packedGroup 6 0x7ec00191a5128e059c2df823d013a02d443281910ef653ec36889e083231c9c0c8429983fa07ec00191a505320bdc459816d09be231217bc1fd03f6000c8d2816702d2137c4a142ed926e059c45a42e39e8a07f47e980030cea07c40fd85bf047a3fdc04e80b50b0a151c0c588370b52040401d87f70dd90a661bf81fd03f6000c8d28299116624dc36b85bf08d208f214cc37f03fa273400181af047e07ec14c82630b6e08f404e82e303aa0644391877523c2258c26f897512ce423c4af42e3a32222d214cc0030b7e07ec17b415d800607f41c182b8820b041412d801d002a01d40fd815d044f38f41058e2482bb07eca154105820a25ac0768003035e097c42981fb0b6e08f404e8c871222256a082c10503fa07ec00191a5035e057419d88c901da1b6412f85b7074608f404e8c8724f222ea076c0ed000505760fd8f5504163f1a082c1fd03f6000c8d2894703fa07ec00191a5020a24dc0d7823f04c607f40fd8003234a06bc42780c5116607542db823d013a05740d9c77b0e16039c034888282bb1e3c4a741058006097c076c5bf062d028610081ae804b1de4400877b0e1606bc0fd8c47084248f2002d1e129f62192001c0ed000605740028183274a009412f80a1086225ba050c1050142252a082c5750142253a012c02501d90016076800507ce000c0ae810512f6254c46a825f062e138427289ed0b4227644f289b703c206bc2e2842326be267c2258c7113160eac0d989c2820b03b400283e70006057408293a509c2139412f83170b42089c4b5896712be0b8c0d7896f0b8a4d7c222844b12b6255c4878c7100be221c1cd83db0756258c2ab848e844f0cf41018946820b03b4001815d04be0c5c2d0822709c2139414c89371286251c32d81048533097c14c82e3a9da25ac0ed88868533197418b85a1053225bc4b586c7239d0a665348316844f057412f83170b4222d445982990cba2324082c1e1246503b6001815d035e08fc0fd8263070216e49d2823d013a03b445a88d510861b2c06281dd06d61dec385810481db06bc1138873018a000c4a9815d12f603b411f826303f616e411e809d05c6039c3828723247d0b8e113837510e5089e0ae8003044e214c20f81af10a6031449b80ed047e07ec13185b9047a027407387050e461f12113c15d01da000c0d7823f04c60e040fd85b9047a02749d2800524061ebc3bd870b0142213c06280e7078e162c04583f321ee089a03cc20b1d2d00160018079000a0b8c0ae84e527490b8e14c84e511a90a6627288d107da0b8c45f410581ce01a443b400580060014082829913ca0cf44a34299820a05749d284e104060cf44ec86d703c2198490387cd0fb64702101c883060249fa082c15d274a06bc0fe81fb12f624dc4b5865d06821b2447f80bd047a1684082825f12de17142708967240e1f443e987cd0e32200440f85e90cf61114306895b057e0aec487811b05be017c0af8886820b06bc11f9300800b01e4001815d000a22d449b896b02ba25ec364865d03f602f411e85a1256220943b8920709c2259a002c079020a235405e81fb000a08f2082c6cb04061dd4404810484070dac8f093fc820b1b2c03c800303f6041434085a1047a464405e88c8820b196c32e894309c222ca03cc00302ba060c9d2810500f2059c49b9191128d01e60ae800303064e9403c810504061dec412920312d60a6436481d52291080e0ae800303064e9403c81050e4e080c3b38773103e480c14cc1fb126e25ac32e86c9270a108434042038ee21c9c3f1815d0006060c9d28079020a06bc11f81f1053220ec49b896b255e05c49d49385043e4e24890830b006a04044b3826312de038422292e912b61be41fb86e704063fc214cc72703fa07ec9018775101202844a393852712027408d823d0b421a0c30682bf11fa0a641768f66820b01e4001810502ba060c9d2815d062e001620580051fe10c5e0d7823f03f64bfc11e42f7847a03d4a82410582ba060c9d28105126e480c3bd877122421092082c15d01420bdc082830b83f602742dc823c85ef057412f80ec85c7185ca97410582ce1f1439087cd23f213644b340a1a4061dd440486cb02ce07ec615842124dd01e60ae800303064e940c1802510e60e7c4518069136e01e40918e12804b097c213400584163e2a001c15d03fa07ec0828331065e0bdc32b816502e6000c4bd893313b2235417481d3000a130c3eb877d06da1b444f84005835e000c17b8933040205744bd81fd03f60cbc0b988d506260f9c002823d01420d1425280250a4244143f993ad08223d1a012c4a50626009425d40a183f63f1c7a28ff7004b45b42a391052ac10016189800305ee24cc0fd83e7035e08040ae823b000a3f1c7a28eab22da2acc28c400580060bdc49981fd03f60cbc0b988d504760f9c0d7820102ba25ec1a280051e7e3a9428c86ff081e1cec9908fc8800b000c0ae897b03fa07ec197817311aa0d14489831305ee24cc11d83e7035e0804174916d0b16022c3a386ff000a009428c8ea71d523ad499282b71d1500967488f431ea2062415b8ecc800b0c4c8b691050e6a1d143ac87470dfe000c0ae81fd05ee24cc11d83e7035e08040128f411d22001426b402583fa1f9400280371d4d000e0fe81fb065e05cc17b815d035e0b8c1858201062e22d417480a10006) (q (ReplayFast.packedGroup 6 0xd5c0a0936480ef09bc03b4593a31a164c20b464581aa094231fc445141118f683784748c63008409b4627812a0732312c1e51de1130e157940c884f130c213461b8986497a247c4c3091d0e7e261839e8b1b130c2c646158986269a309c4c30d11180626192548bd3130c93b45cb89864e5a2e3c4c32ab116d626195528ae7130c926455d89864a3a29bc4c325290c2e261830a8a6b130c8af453389864422298c4c30d81073626181cc8a5f1b14a22438f83a60cec1c7452b80824dea291c60105b9130e29184c28a53179c8924523841636ea290c20127bd14666a384411a2113ee965935c804f009c39a44f7a37a00dc96544f584be28c2277c3031735135e0348a34898b149c31a41f9a42207e2261c4f709f612bc6d744bd8eaa19aa17dc2fb05ea2b5a1c5c103025700f40958713071512ee313851722b50b6616c8b6e8973111c65044a58892341a24dc1430fdd0a66981829885b32d1c5a941eda6822a4c19e8a9480ef0c240f6949905b21aa403b448f8082497a236d343050911a6872911521e644aa21ec6f9259110c606283e2884f016c73e40cba8ce09bc17480ca884b1f9c3be953c85373e5414d8f668847036c014442183620582068c1df01a1107e1c2823126620b221fac0b701560b8a1f9c0b327690fbe2fe93f522fd0fb60b491c727ca4fa21f1c45103be46b21e3c25725c90ede3c883a68747199c34943a180964afa1cfc55f2a410e76320845f253e141200bc01717310e1600b94d2811f005c0474383802e0fba1c0c0170a6105e600b817886ff005c236416f802e05ba1bac017297d0ce600b954e863f005c90e431d802e485218dc01723910c6600b9390819f005c0674317802e2fb2185c0171cd10bde00b91a085db005c33142e9802e439a171c01721d100a600b80288593005c29b42c784163b4a113d42b044d001600284168533367c1078da084d3082c7e2426784163aa20e2c1c30389092e25783e284870d244be42418a8a1e5a0f0c04312d904c61b18130839307840e44221818e47f210fc6050ddd084e06d83b6840707841fa41f1829a126a0d9c00b1b7106b60058dce8323002c6d440d5802e08fc0d780d482bb073ca2d4105839e47ba076c1cf148d034e19c8b5e81971acc16e400589c2100a001c0050742000a064c0d321fd028603480e6804b097418740159dd6082c76a4007847e098a002c00309c607f40fd8003234a06bc1ac8105000a001c012825b002a251c464886506320c540e88201018a36d44f0881111290056050830b09de009412d8015000e001408281fd03f6000c8d281af06b2252c4358319062a03144f4881111350286012825b07090096012800503fa07ec00191a512d600544b781af0b7e08f404e80b521de0e8a012c1fb00060e740fe81fb0006469400284b9002a001c0d780a10676252c2e280b5074611440128871129d02860fe81fb0006469400284b9002a001c08288b3119a028418a81af03fa08047ec4015800e001408281fd03f6000c8d281af04ba16dc12f823d0746027400a84b9019222cc18a820105d21f643bb87730ebe1d2c16486a3104503260ee81af018a0cec0d987d8802b07ec00185b7047a09742f28007000a04140fe91a50cea06bc45a8937062a0cfc1008fdb1e82169c3fe873d264210447ea400783fa07ec00191a5035e0d6400380c9002a097412f891b116a0bb442989cd018a258c443897502864d42064c007000a07f40fd8003234a251c464892912d60cfc0648904802b001c00281fd03f6000c8d2843d002a252c496896f067e242c064c30902b90056076843d061600140fe81fb000646940d7825b002a48944254015803a005403a80c9109e0cfc71483091091032622892648143114405a83a2800f07f40fd8003234a001425c800724fe0c0c468400783f6000c00281fd234a0cec101400583fa07ec00191a503220a640028917115e001c48d86d701da16dc1094007861606bc12d825d10964894496400585320c2c08281fd03f6000c8d281af000e22cc00280a1126e096c12e884f129611443c68201042e3d12050c1af040206bc8f083750ef606b406280cb01921c9c171400583fa07ec00191a511660a6408281af0d3217142e78241129624ec12e85b704be24dc11e8005013a1dec393882b27163fc41fb8942800f0a6418584ef020a000c33a81af06b207f40f8822101423f4c7a2831d04d2099c10f85c50b9a090c12591e10ef606d40a0889b0b6e3fdc2a385a9225e1ff400392b68497007400a824b12de096c18d424b9e8a000c33a81f104ba16dc41d83171fed087e0fe80a11fa6099c082831f063a06bc1108299061613bc1ac821f06fe092c3a882c7036a0bdc0a0825d110d0b1e3a8874f036a0b1c353437f800616fc0d78105019a3d14001867503f608f47fb85470b521fcc3fe878b0e7a49249908ff108123fba10fc1fd01423f4c1348105063e0c740d7821f04420a6427783590dae47841ba877b0ee6031406587270fd219141bf8ff71e8a151c14c830b020a000c33a81f1225e0b8c41c437f8b7e000a1bad1e12296092a18bc547225d0c2e0f081df03aa22d412d884285ef1b3c36989e88533064449481af05320bdc00e801504023d1410b937b1c810bde0d782011d550a6600181fb013a0e720c8c37f053225ac46481fd03a6) (ReplayFast.packedGroup 6 0x22de0af81db236d0bee17d88b717f103269a292d30bba032247ed23119c518fe505863f140123ee21b8435250e06ec0e394ba91df00fc47748f98af215dc66647eb86be1faa47bd4b72539116622c84ae8f270c9c3c982848b27149428e852d0b2523d6257911913964a722b3c56b0acd23ce58c82ef18c923c632786510f520fe41e044ed89da334242ec03910b923be01b803b1d1d23b60b988969023204497248eba122421c75d8457211123a6321814127e5239e35c86b50c160c62377c1890ddd204627e934e8f831f0420b41c383c606840e1861310211a6e9518b690d362e42471c34918d1238684190611f21237e5a48b81067a2d5a252d37f11be114425248df949e49fc53948dd8aee15e45cb48db96ee287c2238b9091b342a48308fb291af0c6421d48d58eda0d32469c26f06662346359885289f700d427d48cfa0c254c2466c6c51a75232e3d4831e919315d453b84491a15231e0099184863b15cc18e48c585564182350c32d008601d418f86a1278922960dc81a08a5314ec294401f83a6007a1bfc00306fd1e960ec9546878b0f1404542ff85fe1e923ccd4810f31148e30485228cdb19b4452454d8d9a1532461c1d5221d06160eb8184803f13c400f48c18696325a07ec35701f915b66068e66868314fc2b6419d868230ca0ccc19d0332123a18ec5b300060c7417b8562917f0c1c52a423185520aac786417782ee08c245ed02f2146400484c808b2151107620e84168e8b3d7c3a28fb291773e647a38f971f36022c7ab459f8006167a424c849082d22be9e2886e915b22b4457834706922cda45bc301156d22d699986c919a122ce1818301156122c6181830115f920de41b8301060e3322457cbfd06962d62456cb9519960d1461848ab996e0d2c5ab44a18d8a128218fd465063d08c60018231066922a608a81cc914f413c82a83c520a1229613b833091474ce492c912a86d34a041b448a18006033a44fccfd15da339464c947316d10a5e7398f111f220a5c81f427b9a6e31f419e8cb0846308c413d83328227044c5f740d381a62c223ced2e50f3a463244dc33b18f5167e17b859e912f025411a489596622fe41a48c0e911f14dc30a41a7834e14c2446cf6b1f623e9c7ad87431f19222e2fe82be910f3e4496e9082902305d440848858232148c23b4811838607140b988108167078c05980f891075474440c215043238aa2b6c0390ad921de43b8f75041e3d1243bc21510ed0d9e368836690ff09bc0c0487d806e13ea43dc0431afd168e2d19116907f20fc56b830315e121e6429830e83d707ac07c487784163f7a0bdc52702f61344014817722d121d60df809b05d121ce0df817b0c0e0b72438c2bf02fb11d4444417b82fa05ec339486f86be0ba401481cd022a0b72435c1570399219e15f8ef105091fbe6568cb115064d4c65b41bda3f606f48a987ee90cb14cc09943c98b6a18ba0c9d0c103260f2484c4863807e3a5242ec03d1d110bd6358885d05ea0bf4571485d90ba1c323fac0450fe9193632685628faf19343eb48619fc2082c7bb485f841e08547a3485d860e0c0c55a426784ce3a5242dc20b1f9121661ae81cc90af1aac99f478d87a21e32429c2db188a0b72428c53328a9213e174830e909b419c718407980f23aaa425c51b0a4e18ba424c4cf080505e604b81790805211662c915c9087310433547459e9a3e940458faa88374dc420d874490833fac835808b20d920fe18383011939022e2c5808b0836440c9b8483d904220ee83784b09073000c014416b86f205aa22bc41b222a36c422b4837aa462b7a416c095005120ae10c8e3690530554328826f05b920960f68aa0903f16d42b982be8e3b050438e92a0903b13649a747058f520b72172c705103a0bfc172481d903a2ac22cfc59f0591153636786c51ab915262a4854d276e3f0240cc6b3103120761738aa49033167c3d448118b1a19ca400c5630591055e00c81568fdf109c1e043fb87f643fa3f6d42517162c123f5c7a90a61163e2c7866d0591069e0d3864d05911f9655d82f317d11f6650d8a4f14e6506c53c47d78762158a068c1df01a21a7495247cb83b627f23e2c38128f91f06263934e8f7b137c9a747b796e6105a3d7c39f07791ea6327864b059116662cc853082af00840ab47a5824e057a3d1c09101bd1e6617183ba8f2f3834760479187c212641f240b19d1a3ae475e8eb72702120462080b08f1b151462c881a8eff39d421f8a4c8eb34ffc1e783d51c591d4e0ce8199039907a60f48c1c8e8f09d401447458f52115a396d05b055e3c0a13dc27b05911b06360908c8e531eb41874721854e3e5238fc05328451c4e389871f13ee04a44fa471f8246049c5084713940628d40908a1a8e1f45d497447058e1a523c55144b7889612da377c0350e221bfc9d844b7887e3132233c5170afa119c25b84028ddb538451b46c3864e08f2360c2af1e1d1abe157909283eb15cc14041f383e607d47a546a7888210fc6ae469b88822dd233fc67f0d361104613469b8cfe30542258c128d2f166420144d589aa0712344d4df14951a0e3418d1f08862a22341c44d298d1a060bc83ff013519fe6058c05088a302233dc177005119c62268832884b10949e14667a6860462331ce7101ca423214dcd0f05363b52330c06903ae0c0490f83ea8caf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f1493883dd295e465c23a827b211622a486c427b875a09ec7fa43ad875a12e213dd27f075a09ea1e3c23d057e09bc1e349018aaa0c3c42b86a10006247c36f85ef05ee09cc15f45b384ae06622d6c19902de041c18ec5ed0bd60c3c00185ad0b661ea4350831d057d21fea9895008483090446c474588161d120ccc10702de098c18788c7065a000c4938198875b0eb47fa820b2032404c80b8ef310163aca0ccc16f117a1554480810707be2494187819910fe035613188c7065a000c020823705d203543d6831704a121fe083816f04c64a1c40e823c8333231c19684170a1a066426c848f10fe0afa45ec10702de22f4187490184c60c3c00186a1120208b43d4492582de098c18788c7065a000c0838925124f01141c982e901aa1eb4400c31704a208b43d48800924b041c48fc4af07bd2406463832d0006010c15882e9119f035491d48bd84c6000c2de85b10f521a8415f8273062e158c00b4241917a41847d58fbd1f4a090475048bd9f3e428c760853921650c6e2db831b0bdd1d1645e90610e8922a67648f3121b6202c86a4803919e540237cd061100512e652784b9196119ae454866b1512112468f466b888a114453745218282313a27cd18709ef010c0cd81970c3512f6222883288ff31445e585211a0d0eb67db8ee108fe3efa0b7c311075a000c0b7807300e203dc07980f5020e19ac0148095039a13e41bf82b1061e0b0c0aa80f50132020414380e1097a139425784f6897b03d4039807101ee0dfc0c180e10786138420b934707ba106c052887d0df23edc25e8f6e88373b2c7638ec308363aca27cc0f701e60eb4039807109f113de86c8fb309ee3b2247bc6d10cf90eb607a823d02df08e40398071000603dc07980f5075a0dfc299802902de102c04d48f18dd24d5a416d0611f6211ec7da43ad84720eb227cc003061e0c44416866b1c650eb6001807300e203dc0798107061e0c443358029075a055430a88f709f2046415f43ad80e601c400180f301ee0c443358029061e04cc15f82cf039a025c23a826f050e041c1e185bf12020f744788873075a3e32478c0f504be2d9c49288cf11e121ce439906120f641f47f7808b20552406083840f07bd21ce7c48f551f0e3d141e28f8a90873bbc1058edc8db727442f7468f80e60dfc29981e08d1741847fe466b8a66044415f43ada0c254b214dc68f053505f682490ad21461d0c817410787b61fd402b830f020e05f41d680f501e603dc03992ab0d56105c001868b04790eb60be8107123e015c1318075008208f4116822909c61fd41ed830f062221cc02b8075008246644638b0b050e0b0c1e1841709ca207426383ad0db60acc3358b2d12023e4c7b38e971f1e3e1c421916a8cd7176483087350eaa19ac5b388f19dbe23c236dc555057e09cc8c6466ba07a19ac84045bb9a562c144ea8d3882fb041c48f8311061e0f6c3fa8057047608e400185bb01e603dc03984e525561aac36d886f297a16f42d8840b009215b443a87ad05ba18bc0be45bb800608e4083891f06220c3c1ed87f500ae098c8cc89270b5e16ec09d87a9062e184a493c00306220c3c2de85b109ca1ea42b6892104a207040e388d30f5a0b74978817d82fa24047fa49258aea3202480cc810aea2d9a478c5750f7b2e6c5ae468b813221ba2ecc8ef222d041e48f8311061e1fd402b868b020e53dc00185d901ea095411e841725ca23c4a0845d98622000c3fa94f7061e015c13180752332010411e822d02760b241d687bd082d04ee13994da820f1a2c18787f500ae041c07a80f301ee01cc12a8003047a20b420b881125ca026417493e30051041e48f86e50fea1a2c5858311050e0c3c16183db00ae0f0c0018263065a231c03a91990056010411e822d049e207c439841712020eb48f882c908f2155427582b30306041c5969061222e42b42ec9048820f041c8598eed2a523e7c637813a820f41d47b78ee11f6e041c0954923a0c2082c8004873939a24542b6468b923e0c4418783db00ae08ec11c8003124603cc07b80730b7a16fc2d887a90ada1b9443794bd0d1606fc43a91f307fe0f048b4839e8d170c3c3d487ad05ba31ac43946858d161a143f54873859e044416881cd005216344398530924708e448f830f07b6015c13185bd0b7e16c42b6892300060c3c3d4805723320c443fa82df0382071c66d88d305ba0acc0be87570fb23fd45c284511695248e12889218bc252ca416c2cf022220b40e64803a156427c81688031e31247e02b825f00ea0104188830f0fea095c2dc841710ae52bc48f82b305ba08f40df89c6923f1fd402b825f00ea01042dc841704ae4664188830f057e08f413792e4923b05a425f48a5837e229220dc5e70835246e7708f1d1e7a231478849198c7e114451d488f83d2223a48bc2a92641206635c88188d4b1a9425748a9951a35742238d228faf0b8c25183db094d044608888a88c2b44341ed929c87031f5c30a83810a6124561598554911f1e6c60d8be72842307226ac4d5111d2166a5085ff04ff0454088885904fd244e38685790aea302a488cae9180e04845b1490fa8ea16d22ccc5950b31242e5be8a1b08a22dea483d51515ce2bec21f8b16920b04840af4903983649fc5fd44c7898e11ca480c3df15ba4cac266839e81ff4f7407f8a33088a28da47fc1e31de1) (ReplayFast.packedGroup 6 0xc7a3ded02120a63f7c82a808b20a11ee68c6823c8e8b151c89991168e5b55045418307196911c62e384708ddf1bbc18088be8ddf27f41818a0c8ce722c456c43698afe0da20f6c1ed104a2b9419d8ad488372e6c20d459b8b3619ca2ebc6df0bad17b62f690568d831b8489e46a99c62022c71245e1a422230a2b0cf8120c2418a26ac4d503990eee3d482da877341bc1dc83bb0ac20b6a06ec5e101b91a9e74183d5079e39e2350ce650d37085441540dd81ba094234bc531073e194a347c00f0fe11a2e3d482d68d0b2bbc2ba8af08c530444142462385e22b1a289c6290a26188a2f6cbad1f220a847df45eb8e5a3dd22edc111050516de76f952c8b670c6421a459f8dde1dbc1a64389871241843c08f4511e23e2227dcea303123b8a268c1cf02c21c543ae87cd04f6486c62b834318710f1625e84d103123bb476d8ed9078a3b3a268ce9d2a523a4c1e28e9a897b3a440c48ecc87fb2d9c1fe8575083512b6a60836d2626356a20dc7bd18e60d0c66844098c2a12ba1e3c155110a1852074c0e911562fea1ccc4fb193e0d2c5a9438388363392064c0c906be0c3a120d083209240bc7608f1d010e4c920ffd00104163e7a0e1c155253a0734265847681ab105c2668696819732742ba8c9a8193032406a92c3062203241598287061e035403e825501ea4f2406581c3047a07fc292864f1096504411a41ff80fa03d44e684b125a64aac0c986ad048212b440e41c3850e01f480782390a9e070c2a7862f0a4e273425892d303261d12065c31101920acc5c1830f01aa01f412a80f5201e032c11e81ff0c5a02bca74868d0d0e16743f541ffa9d24b9440883f711fe13aa065c0c906220c3c06a900f00fa153c06581c3815e1022065c0c90a9e035403e825f061e0c441598255139a18bc3728527121e4b4c2058c7081930c4418780d500fa03dc07993c9201e0b7c06480430562213c45789cd0f5a4ab435586b307064f248078f09008600a402b811b00fa095407a887b0962032c8d381ff0386064a0ffc07d04be017c0ff8ff481930c4415f8311061e035416f82d1059e507c03e825501ea4f24064804503870e64a87851d24ad032603e941f04aa03d4064823d25ca53a2064c07d01e603dc0e68273283e097c78493c90b3e070c27281810996133c88688890192064ca6141c38b7e01f412f80f301ea3c249e4900f0dca163414380170386060426884cb078e0e7ca7541c3802e16f412f81c3273217746358889032612f21d6c3ad11be31b465b459f896a136425a807d01e603dc0e68f09279213940c044fb868e0d145b744bd99ca339c64a84bd19a50f1e444825f110e1d5c1e384fa8a77207c43344fb913e036420dd27f19290f1e653869b06921a9c69191db1a3d07fe0ff8ad71936327c64c86c7116d07fe93f8c77067a33f2083cc9519d60d245b140d583fe097c06a8107061e0c4415983c7047213ec1ef8045083513ee11c831105660c3c12b825f065a215ca5789cd095e1b7c2f794ab0f720b721e3c0d503fe0c44159830f04be0f1c11e8041083701d442b93c4878f153c2db85eb0bda0f22106c81d082d07fe06a83c7061e0c442d9823901e603d407b80710d1e0acc1438b8300e6041c12a820d083613ec95581ff0d561aa4a0783330a750ff61fe8b668a773fd42ed8b6689f7041c1e380f301ee01cc18780d506220acc2d98255083608e41ee94e88837000c4088099095a1ae4457420d841a03d40798287000608e412a83df0aa601cc03880f701c20f0c2cf862b015e235c40886870d1a1fac2be84fb0bb614ec2d287fb0ffa1bfc39e841b11d6422a20dc0e10eae106c05291bd0cdb062477045db81c213ec2f3875689f743447658f3b1f7a022427d459f8dca18bc325859f121d16ce1e380f5047a03542ed800306220acc18783c700e603cc07a85b325561aac205887505b916ce1e38255020e03cc07b807100e60c3c06a80030b66176c2a785bf0c5e142c48745db878e03d411e8107078e03cc07b807100e60c3c06a80030b6609542a785bf0dca243c31745b3895a1ae42cfd3a110dd0f1e06a810700060cb44638263061e0c4415985b3078e167c12683df008a154c400884f0f59167e001832d118e098c18882b3061e0f7c022859e8b670c3c02082370b3f213c46743c787ba0354083826306220acc5c1830f250e0cb41e183c70952167c11c822d083916be83085d9258a54a477684130112082c7fd459f918e4be41438263250e000c11e859f0c561eb433681bf0372102c0d085af10e62234830907e8b5f2d9c1fe8b5529ca11242d6c68b1119167e2a783170c5e10262d7868487fb15d45cd43c786220e06159831d841a0c3a06ac0d50621066615594d682df1b047c640d582de041c0cc830f1cce19440aa861507ba0c7406a94af0aaa1a8446380030a4611dc17b8381046e158c16483fd0b3d0e061e3841681ab0c3c73383dd0aaa194435086152832231c001826301aa0e04372813b047a0934400438182aa194416e865104e6176c1c0431d82de041c18e88bc875b320c46f427b9a7a2dfc8908d3083330664187816f065a000c08385ad0b6609ec02082e90f5a0eb411b8409295e215c001839305ee158c2cf43ad80060f7c2aa82f7267509ee18782df1202215c0228075065a000c1748853047a52ac2f786df0d42)) (q (ReplayFast.packedGroup 6 0x98c11f8361087212940de811b03c618142c741bd850e0afc37c81191dba3e6c1c58fb081f3022c001823b01f20c3c04583370b7e16b40de41e3832e04bc19c809b10e902ce1ba80b281f3078c1ba80f88137026c17147439d02082480446219f323d747ce87431ed1152e2a58621222d22b65718b2106922a7a19bc3371137022c49c48758336065c19c81cc8e830f3c1e98e7e866f1d040458239066e226c43a84b091370cdc15f889b059e0b4425a84b1094e136408c489b870a036219bc2b1066e0c3a3a0c7411117022c1f24741802e1d04445888f89ca12ba445c08b07c221d624a80a68e83000c11c823b0336065c097830f06be0ce40e6840b10e90ce61ba833904c51ade29f86b70e820e32416c8ad105a2234822907f214e382c2a08f62903714fc35b92490f161e04575881a8d6f3ea423d8fae86fb492483e90431ec642820f5cfd51fde3ffc7b18fc8819f0ddc1be90a6802f16fc045830f06be005c15f827304e208ec026800304720f8406782630c8a16f418b40cf800608ec12a80cf03d612bc37283c4802f0c3c04582b10d1e06f413183e1000608e400b84a90a1624842de85b10d6e1faa00bc4af002e13aa0dec08b000608ec44584a90a1a0f840de8c8b2559222e25784eb002e0f82303c6071a410cae0e6832b0bb50ba617482dc88e31254238487396fa113c50d47c594ca34042248cde802f16f424b83b10f8a005a403c449100d21c6a0180dd04c516b615885ad061d219ea45940890070ff4a8247ef958601a451f46bb9136327a359c25104c5181693f87ee8bfb4d0c08c8331065e18149fa45ada83e0eb4a82458f996234dc5398b030d96135e034867c89a73e8c73d8209200911ce239811883f330b459c890d186a2fcc48481f888e74d0c87c43c58b620ec49fd8573002d078669e85751a75045e08b84d28353223c26b879a82eb38ec1088f508117022c2a78175047208ec064852704b60f0c463939d03c24bc42058b3d22de17f4143830909b213948aa83db095216b423983c504ee15d45a68b8d170e06a45a04473878a2dfc5a18b89169e06a45c743c590e616dc83083c487133edc7af8fab0e863dba045c0c902ea45540ba80c90a4e12a41ed825b071218e49b588c7078608e411d84e509b2102c239808b0e1a163c40184f98aea3072045c16f01b21e6c13b808b024200521c4c0c902ea4554064825b06b6149c0ba83db061a13e411c8253078608ec272840b0711199ea3a881e87130afc1c282870b1e200c3338389078a09da045c3c505560aa477c8f251e5a022c77b466d8eda0d422cfc1890b3d199e4398f8c8b1f4184a95952d0a9616ba0bdc00306620cbc0bd858e8c93082c773458b80723a7a2b6c8db143a11245ba417582ea032213fc6b30d721aec0d3419984fe0a020bac175078647320bac52702ea06641e3c30901910666064825b02ea4dac463823b0b7e16f42d883c70c6615b448d858b0e1a23640f4888908e613843898b8b03321144618458b9fea1bd4a2743c7847212bc1e38615268643e44e64527a39a03220bac0c902ea47321c2c667259909de5bf82418aea2df20bac1750191066647081ff0332149c830861725a23efa0bac24102ea0c3414388d8848305d412d82412332015c1ef424182ea096c463830d04a60dc412d835b047208ec1ef838504ee060c29d8287048207fc8308ee107163eda1c2c0030472180c9a192cd057e153c2fe92d125f20ec41c2427787be08e411d82770a770ec400185b1002e4fec40f4527917a066213bc28711c20664120c871165a0acc830840b048240bc2c590a28333242c0ff90610cda3a820bac25b06de0d6c00183db118e0cb40cc827702e911ae5e78575179905d612d88c7061a12bc1b8836f06b608ec23581a102ea06fc30184a70d721924978853a88d70c3412d88c7095e08e42938603268611ac96692f1057d180e08c888b08ed149e11d8253061a0a1c1c48ffd10864184268c47d1f610e267fe884328b241d47a594a51d3d066625783db06e20e240cc84d10a9e16fc96844d18a9e094c1ad85bf0c5e243c20587b48713096c19688c706de0d6c00182778616065c8c34199861a0afc12d88c706e20dbc02f823904760b7c0cc886708da16fc2754199857e0994143825306b608ec293852d04ee180c40f86090bc6129c3da813d037e068406c83e70832096c11d879b121616fc1fb85b709a214fc1c4416f833205ba45ed061165906660cc8fb5055a3b7226ac1550ca2135494e48b18d4a4462339c8b119520c1c3394885910a1692153cb69088e2d82147c8bd054e0a3c77e48bd9e260a3482042ed85da1a4a456d02d206240ca44ac8ad089a2252277c4ef10f5189e0488626915f09cc345481b9d32206c70246f18be61bc244fccdf14ca111c67e459b8652166a0a9c153113d22ae0ef910e915316143a2489f81b6532a44aca3d145e28521ccc3991129221e01c93048d131614982412b8d12326207ec0fd0255221688f838c8637000c36c831a8b230b5c16a87a9038e164443a487b888e2d523a0c74122d9214e83784ae90570a541568efa904b1acc2b1481d83a228223a3c1df03aa27d219aca21088e2de213acf791ea63df47a1808b1ef508be117874706610176117833104ea0cd401481bf038201723fdce63042e3dda3f8c0b70156) (ReplayFast.packedGroup 6 0x37407f42318472001c145807f01fb214c08680fc83f33df4830905e81fb4ef4303827c81a7001c2df83c3047203a407e916505ea13940698f7520c2413a07ec00701d21c3411d8239078608c4129854d0d62130c003870d0a9a1ac40d685bf078638a42ba8a39185a2e8c61a81d7018a07e45f5887704ce0fc4100871d031203f47f041f99472075c2df8c35185a0f6c02f80ff0e1a0e441c481f901da4d0c3ef88b10e3248146124391914a547c1c8454d8aea2af2118c00707860bd413184c3046203fa026c0bb009914ee0ed874689f3192c16b4231aa7e12ba074c23101d213e43908ed489f30a8414f8ee4846317ac1188f85055a3b4a13fc6ab04fd134e1ef83e500ae4662152cf7520ea413a074c2a3053a0a9478940d381a603a42fe86be851f0a3ca5344c39e0e41cc7be84c320bd111622286f5289e3b8222cc45908751296a728a1314920cec5114251a29a0942239c40f000d111678886af1f21078622281e1181511c644a839888ab009c21d4445888a28e42268c2c888b113c2258a3686bb0d7413e43fb8052009c1fd41e383c6294a047c027011e10da211c1bb0b550f4e13788d106610f1678c83d31c310ed66b084491a490ec697288fa83c7078c52843ad80b2037a1c8ccdb18b90e2e03489d287132cdc508845116710e0e367865486fb0ac427e433782861982195c033007a383a05bc17b0d1d02ae05580b700510c86487863485b34ca417441c5859e0b4419581c5039909de16c86bb11c60c4c1a182d8844b0aac098c21704163932089c20b1c21034e08983210262034a0f1c44508a22932089c13102260c820bec4491949035e31f8af908922c5a045c54d0d921b4c6b0402781ae108a003c007011608e401385bf0a9e18cc14392d1273a1a9c20588e1071241840be4027800e153c9ce808b047208ec13b863325a218bc14382b7066e0df41b882530612089425a841909fe139420581e30eb2393c01385b711b9009e3a0802726410df619b8007047209dc045854f0c5e45bc25a84e510050cde045800704ee0f841e1823b0c660adc02682390a9e18bc14392d1273a4bf419b85b507060dbc1298309044a14ec20c83af085a12bc1bf84ff03c70df4446950503c638b41f481e31c1e388c71a818908fa2cfa1bec37d2a090e0e003854f04ee18bc045884b07c208ec9ce8239063a12a4438830f078205443d6437d8a8216ba1bac44514310cde1b8850b0dc909de3488006844b0d6c129890e8447316c63386471a99087e1da864c83c328c42288c0881633d041088e26800f02c4003830c816302c444d419784a60c420bdc19b032e0732058c17b096205ec1618007011608e411d821f03c2096c2df84e500fe02c41e6849524ca029c43983cf0b6d02c667480b12a0a029c6038ceb06962d8a058d0e10bfa11cc14d8a3117e202c210fc4b502f705ec12981e1800e0c420bdc17b111502c633180b0837b0044318417b800e0c440de808b07c20dc4001950502f608242df84e504ee0d2c0f0420989f21c320bdc35f02f506f60458239000e0c441b8836f000606f425481eb014e11cc10f85bd0b6213643d487eb236253c20f5c4e500fd06f604583e106be000c0bdc4af078a2732059c9cd08e64a72003c08b000e24e204dce551faa08247b44007800e02cc143808b0476026c3cd94c30eb201bc7058541222e1cec3c3839101cb082c721409b800e02cc25880e5092a12d412d8287011608e411d926507d20364158809b0eb2393c7058541222e021c39a873b0f161bfc20580a308860df4924874081374994a8284ff0b7e102c11284190f8a026c53640e58166022c1e694c30166001c25a808b079a0c2412d8239047616fc20584e52a0a49941f4817b23261fbc0728a1714ca52544ff417b8446082c0bd40b3811602cc1f2417b9c5e1aa411140b38786001c184825304b6022c11c823b05be0f841cd80b309fe12a42df85bd0b62102c27284d902f61e6c13b950524ca073c0de81e300d210644648a74837b088c2dd8575179e080462a417b89fe001c129830906e20dbc1ad808b000605ec35c86b518d606f4a3a417b847208ec2388337050e541493280d905621a3c1128419078245a4189817b00560dd42a09061041607aa1bacf5d0d6e188219bc287073e1a5c40f85730d1e20b41e084192a0a08960f1822304163d7440d86208447393472188c51c45078e913942b005a039422a86fb25d106f621994f10c160ac406c40b3800e094c04583e107860dc412d835b050e000c11c823b095e125c24a83ab076216342f1861308160f14059926501f323249bf40b3905a19ac944809b8c2e05d483084d2802f065c097809b0399001e04582390476168419b8017081603e4003828705be098c11f8439016632546738cd314b607742e18806816739bc3cb87591c9e382c2a092dd222e021c39a873b0e72441437f87ff102a089411192c9214a145c99140078476022c00180b301f216fc19b82870472168400340f99116005e19b808b047208ec2d080170b7e102c1438003000e13940598263087232ea003c2df01f21d647358e4f1c16150488b92dd075a1cd439d8313220a1bfc0de9529000e45ca0dec0e125d254a207ccb63192a0e0c675810703a6136447e4017866e08e411d83c301f2005c2df840b09ca13840c1800305be))) (q (q (ReplayFast.packedGroup 6 0x404c80030aa21644057807100be000c12f825504b604dc04280a5175e2a9c5d381d902c6211a052c2010aea30f2042cbb1040230ea041c087006a04040c483cb25dd000600083dd015e446a014c20b1ec900261058f78800302bc07a8267015e026407b80f300e201cc07083c3010607ec04280010102022401481790a7e0e343c48701014a07f4299800920b20624054400981ee03cc04181fb010a0204014808903fa14dc2998001001214fc1c687850fee1e043d880e1046606b47be8f830cc63dfc96b88450832119a0d6c0e10a7e0e343c48701014a1e143fb9061091206b42d342339fca082c7bd41fda5ce37320d6c34b206d05e60578860810b038422f886081070384041845f20be419481c90230a521fcc88292c7209d020e0d6825f01c200040408089010a020c0438dbf204e3f146de86bb204640a429f855b071a0d042f386130f06116c422857d0b0215fc00186eb03aa10640bc80290af6073487686cf027a0b8c62d914e81472fd4430409981ee03cc07080f5015e02643fa807300e20a640fe811100520f6c04083c304ce218422b8f80813308cc057807100e60f0c2038fe701e603dc07a80e103fa0a6413381110052020404c848905ae00dc05187010ffa082c8968fe4880f08e4119c0af00e201cc1e1823309da0f742768fe9080e09d2276c86101e603dc07a80e1053204440fe802904ce020422fc0390a7e2cea22bc039157e4e9a20dc5e709110dfe2c28612815302a478342d79f063a547bc8f7b0bce115a057c25b015d03c62ba8ae2815f000c17a882105be01c403981f1005252f405780f106020c1c63940f195a60c0c56740af84be159c2ba80af09da095441082f500e60b7c0f88071000600a4a5e80af20de03d407b84f901e20b5c20d837f23021cb465f84e109ca3314257845f0d910b5e16f887681e322cc12f85670b8a0cf418086c700e60b7c41082f503e201c4001802901ea03cc39680f10f9e478454f84e5106d03c68378b0f09e619743bd87730ee21d9c83c882f0c762c5416b868104ca03c2057c00305ea208416f80af0a5a147c45740af8b7e02bc119c0f5047902be03982df10420bd40f88071005202bc07a809909d208e411984170fea1bd42b182c90c5a38fa37ad3310f5113e613984f88d9308547db415782ae189a0fac6ab05a207d235fc44d0d7d176e0a181cf0bb6048c8f546bf8d9e01b48d592a88d773d6435f82150d751afe10b8e508d7717f481246b78aa24aea359cfdd04163dca1e8c54507a22212357c545079e179c56d46a981124eb492c92448d1720ac81d8f0c8cf7128c1fac00307ea2292331ced31eee11f47bf463f862218fa330c2370d65195635588548c9b097418846478db217ba31fc2f50c7b12bc88d41c587724a720ccc1c50331184e2f383cf1109108e30984228bb705a48e840218bb60a0c01085ec8c6b097c03e46318fc206c48ec462f86020db2310c1d90c820c14988442389520eac6b884230875184e1d586ad0d7212a49f6460b99f249fc64d46079dc6167c751460591de21722fec25b019117e629b8982870b18f41c245ed80a6037a2f5c5592945178e2bb8d608b5b0504621412f99da3352096c12d025e16b22efc81905b9170e54b834915ad16eea398d5e8783179c77143bd877a12a41e0443f887e344a2afc55f228d16be25794b50969166e2b9859b0a61078ea6481e28b5b22840bd45ab8bce3ef22d0c405109916664e692ad0781163e46e8b6d0aea2daa2a4d5132985146e2a490b688c7154c23144c58a3613122c6c553273915b613f84a68ac3177c437454f8a4a14b432985988a9b318c2208c4a819723e4065435d839a044404a420384060d72176c20305da075c52844c3839e2072250c69d094111ce522820114550bb6101835d15bd078e349882505d905f60f193d308a205f21aec1df0f9507d61ae81f483530a6c06c81a8883f4e5454a440b8cd6185c07c4177804205dc11a43b78d8a04d2197c1dd23c6039a09bc32f265219ea048c235112e024443540fd826e4afc07e43a987520ebe2dc847283db07b403484a48753103c2d885b90b7e0ebc2a783a9047218bc968938f0bf245bc15c83b722ca134c2578e290086165c03a43b78a9e4e3c15c8287076e13948c383fd11050ede2a7862f0bf24e3c96883c300061a2c4108561095e38a419680430fad0ebe2dc8016875316e42df8633002d0e961ee8e2887232bd4582844914050dd66858a77089234e2085c10b0749025604a879286c30c143d240db81b649f210fc5dd043d022e27f808a86730de41db425984b2107a00bc017081e001c19c83c30bda1c342b086b10a990ce626982c0851709f41fd40d3817a515200bc0d3002e11cc16091871c51005e272801684fb0ebc22a423b8a761412118c6cf116d04ce18383a8802f11cc00b83db1c51005e00b80d308e60b0415d810d0266461c1ca83e08337236c2b6845111b60dd42b6401788e6034c00b82c106b613dc714401781a612bc2058473017a0b040cd80030472098c19c8361002d07e61d583e081a7103c06940fd8212129a069c0d303d6034c00383c3046203f4386854d0d6207e407f807f000e000c9c686ad0476231c9cf804308a908ee0038e2881fb034c03f8007051608e407e80d2846308e406980070462098c17a83c303f2) (ReplayFast.packedGroup 6 0x1e143fb87830dd61e043aa800b08fa3db47c78fb9020209b2059d4591ffa081c421906109a2167a047c9c7122a1e72045c07d0752105c1f38309065a0dc41b782df00be10fc2f687c1269e204426f82b306ba036409e879b01f211fc04592288043194c16940098192096c001807d07b6002401083dd0752231c185830d011e02cc257841709c6131c31980d88167231c059807c811f0324001836f06e201f41ed83dd0752002401080d506160684186913d118e023c059c61502aa148c4138416811f1e6c25784e3041218cc0598575011d0356001807d07b6002401083a9250e070421b843b0b2a0354476823c81ab002403e83db038210dc21d86b9065a133c0df800300420ea44638181061a1b0c16e40b39a7a2dfc9c9834b0029023ea12937702f10086463807d011e103406d400980fa0f741d483db01920dc41b7800301aa123c0df81c10042103411b8009061a13542ef84af0aaa01d6271863280431ad435c80c906de035424781c1037e059404e807d07ba0f6c463830b05be017c290825304ba08dca3a947f00424d0c1988281273a02cc23c80d90f3608240b783750482048448281cf0e2d008606a804100ea03241b7848f038206fc290825d04a601f41ee832d118e0c2c16f802103024f1426f84cb09b218dc0d440838106130a2a7c0830c511536041886482af020c0ab45458106189a010c083004104b6041812c8013020c0044537810617e229ac08310a10c8604183208a67020c2cd435d81060d72048c083012102de04180b68a63020c33344d5810613520bdc08302f5148604187528a33020c34b44f7810613da088c0830221069e04181a68793020c1e4451581061eba213c083084d1446041861a891f020c247439f81060e7a27cc0830bd113d604185ca89e7020c2da44ed810614da199c0830a690b4e0418530839b020c0e640d58192094c04180d50d6a03241b784ed0a6a0cb403e83a901be073418682cf066653d206ac07d075208f404180c906de13b430d832d00fa0f7427981cd01060ea41b8830d05a6035429844f3849a527a278c3a9047913b603e83dd07520cb442484170b3a08f2185c083008603241b7800309da3c249e4810b061513b604180430002042c261412b89da1dfc09544ed8256113473a448b9a5e34ec6598d4316f9119604194750b8d116e0418627046910f60eb922a883f010c3cf43cb81064bb406f860086f70a4c14a81788513073ca0242438c5618b416441d3879610f2003c0070751052614e8289053e3b4200fd2030eea20243bd87710e4e1dcc36581d306a613c4918865b14ba44849fc824321ca00d41bd8089225617cc08188a30fe61e2c3d8911508ca031c00f848b02921fa437385cf11c9106e64a844319410e0e12e8bb486b73f248b68ffa853319bc44841c383864cbc20f42398c860e0a041c083259e38a2041c35b01920a62028c0f501c221847f3826700720f3c3d587890e02106c11c80510416020a20dc3cf0a7e00e407084890836211422d841909fe03ca013c027086d130e064836f0c3512ee2c1808922b64964209426d8bce184c2d385150a2e15fc2c086770af609b4135864328ba0d549ac44b782861482256ca750aea29da233c76b0699117e33c854309750f560008074878b557450b400784be001a119c3c507aa08ca22bc6790a86161498b87f3220a1d542fa8a70887f105c1ad9155083a12a42a74433a8021d32203c76304224a5a1dcc7ff106909f632594c4803b007413e41f58d7207d21bfc3870c090bb6176820389fe080a08ac1d50985025608a809480bb000c02e4379a37e12b21afc0031001023e020808e85b3000c16c42e38a8a2212117c003045d09f6007827c85af3024602867f088e13d216ac1db221d071631892928387073c0e881d313f904be0aa830e81e70004097852701ee03cc78482d506be05541dc81c50a46070a16ac00104be096c65389070602076402f82d505ae15340a0921f04be12b216bc301237e12dc3bb871927350b56000825f04b6329c483830103b2017c16a87770e3216b40b0412f825e000412d825f120e329c1828c90825f000412f812f120e017c12d8ca703b2481438c8777237e017c12f8001120e04bc12d8ca703b2481438c8777108e017c12f8001120e04bc12d8ca705ae076490287190eee1c543e181431a36550c9df42d78002097c12d8ca700be241c0ec812f240a1c643bb82d5908e46fc67c412f825e1464225843e84670f3c70a41fd95da27fc2288aee83f707ec36786d1193107ee67d86d7193906b62528b4b089a09da0ccc6df0db505e6772820b1ded058e12e80c8826f0a1c18840af8dda110c2268c1281530b8c2b640a5a0e2210481440a382a20b5204cc0010751021621983de80e7217c4304071807a0dfa014c4bd1e8900062fe8000801315cc0cc4001815e00a403880010fea0022000c0af01ea099c00080af01c20f0c0398f77007214fc1c687890e0208e4041d2e91ea501ce10580718052000405780f501c20f0c7548fe30fea08e402840298002026405780f501c200a47548f431fa208e47ef8fc50522021c43e40519e863f140438541014500a605780f504ce02640578029000208e4057805104163d4a028c877010e01441bc80af01c20f0c18a808300e2218401c8bf50a221c3a038c07301ea)) (q (ReplayFast.packedGroup 6 0x40400f8b0509d22df40e7825b22ca0dcc53a8d33037203140348d39060e1b3c35f911b2416339c28f8d090ca24464a6e84df0231040608082531965040612c8c7f160a0c0411f810114ea13a45be8b05050e0cec0348e6100fa119c1e182a48b7b2c140ec91d68b6f05940b3941318fd16d665985b386022c122d8cd330ce2339a2d6c36f03dd0a8633a82a08b3f01fc38982c68b3b084470744338866298a08fc11f21ca228a2cdc1d910ce4c2a1e6c3e316290ea61e183cd00fa064e1e685fd04b641744108193078620ea13cc52d04f208d2003c007075116562ca844d089e2c5a2caca0b08962822049c093082d001e0008e29081e001a2c8c2f5223512b60869282853f1f94386428f853e0a3a232c4ad08c9162e1b880c887c7480c9f2912082bb11440ae81b107c516062f18d028af72084187911a8ae74a648cf85048adb3bb4154952c88af1aac8a24295852a115a2b1c6d71169081e10387e686ff0bcc47442f78baa0bda005c1b900150a7e14f868a812f0dfc04b43ef8daa0fba018c03f006115862a99448803b006c00e4551856e01fc2a7c4e90c65152e45387bc83c7000c0f143d380ee0f4a29bc07711a5122629f861286f30d8c1bc407180e212221e8c03307a104b609693b48a6300040d04523841e02642408072862b0624014420f9fda085418a4099858e08541078ecc811f1adc04c807d0a4e023c039451fa2ca12ba288d1b51f050966a4d951b0c9e192c12c44edaa221a12082d203069249ac082433386660f520b9c17304de20c226ac04b0a99134616182e70fc9131e0aa86510ac1130e1cd842915fd12de0ee81d715c10dae1b591e707dd053e2c1814e88ef0e4c1ef430b861600fc01b8ebe8617162c7cd40278006009a016c30b1c1638b40168e98812f23bc74c80351dad024e0498097039911962328476895b50bc276449d8d9612744be448f8a3e1c1223fc2bf062110d621a8027021a239a23cc04507a9119e23383dd1fe911b60cd812301ad11ae1fc85b288cf149c43b445f801221da05bc0b707a910fe00a903705460a347b343d587aa01ea21bc253046a13c2219d28519fd0bee17d8910880312d488d43fb80fe2cbc16342a18c6650d40bc429f85420a7c0bc432b8a2e152a06bc91901ad00f601f832a805f00f401d802e87ef50941f9c07f00290fbe36886cb1ac10fae07a848e850b0dc4372411185820afc08882cf05090f0615482ab02f10ec61d4800112710e0e94383b0858f0b1c774435d84124d9a166c20110461a8c166430b807200cc01f8e0485f70bec1858a9686b7111c33941b58d0e1a34169415980d2073c3bb877b0e321c2c0ac81b486330c1c3218c1f028208049f54317a6de4eaa18ac20f1ea10c2e0918129156d0bee0918127166102de0298055016d0bde00183fa806300c4a7e40af815e0b5a16ec11907dd0a9e1538a168503000c17b41af847e06bc18b41918322195a136c19123c9099e0c890788483064439541b5832206d2104c1910ded081e0c8872e836706443f441a98c5618b418c41918322082c0d941a189ee461a0b7c433104504861f594850851039e8b28262803f11ac1c1816f08d617940908bcf020228940ee86d103422f2c36f8aab06da01a43bb877b0e321c2c9028bc7084612a45e191a7018e2c9407384e309b22f445e48349003d068693f816f88d60e0c1818bce82432ee42bc8bce8203095412f846a81b32c0c2008b7a81ab30749bb8d3881674a3469a409594362dc42238b7a811f00049e48009070e0144001825b0b7a16c42df8877011e30fc17d83bb119625740df804307e609da047c009079e022e0458fe6805300a4133408b842a083c7a54071842a01c2014c215005101c61078f4e8053083c748400b837e1442004c5fd01920dbc005848f038208dc004830900fa0f741d48b0b07860a1c185802920c254b4776803b222e1cd4882885b00e21034105835a80e30a1c585803b222e1cdc3fb87390ffe1cec3888313062a01c415992cd0a9e54ac06c85f108be4c8c88890ae80e3082c7ea40298bfa03241b7800b091e070411b80090612094c12e807d07ba0ea458583db07860cb4463830b06e200a418980bd030253ac298846d011e01c47ab8ecf1ec200f4206808a80e301c418a952d2a7200542c285e7007a0b8a038cb0b1da23dc40388f68811f51647ad83151ed500a600582370bfa01f41ee83a907b60f0c1858029011e103445d803d1db63b6497d8ece811f103458588bb071a1e04882808b1ec245b47d6408ba20e184a014cb0b1ffa210c7ad8ac50f0244148b6840d1f4d002e064800904a609742fe807d07ba0ea41ed83c3118e0a1c185836300be08f420b92e50626022c20c83f7011e070400586030165002e1b1828707860ea458592e50626035431280290c0621fc159917f001613fc275402986c60a1c1e183a916164b9418980d50c4a0c2401485e70c0e54e2014cb7d179a314c1008028811f0d8c14383c307522c2c20b92e5062603541fb84190c4a0f9c184836f05be10ec35c86b50bba023c0df8095057e183429b94dd095e13fc27180b300161e6c25b84ad03ae058438a87cd04f615d462d88cd27e10356477911720c21ce4a9685b711a9002e58582df001654b477685b718de3e747b485f708cd002e1bf838d0f061e9c22983c1071a) (ReplayFast.packedGroup 6 0xb6c3f888a4841b06e46b5857a837306e402a84ae837341bc2dc825f0c6a0f6c42b88c7041a0fd40dc84a720ee4e62106c25f09ed06e61fa84a7259a0ae20c8ca5519920644654416f8b72215a0a5c14b02dd015631a820d04ba1b7c2dc81b900820f5402a88212a3e17ba0dcc1b90646097c19686df0b7210742e885ee841b097c1968323037208341a18531058e1b7c2dc85ef0ba20f0c20e80a5881a00ee13a854b00760aa42dc85e504ea0294725874486871b7c2dc85ef0ba2097c19683230372015c1ea8041083908362dc8323037208dc10641b984ba1b7c00185b90c6a0e4c1ee850f0bde06e42e883bb1042446a191c6df04c316e489e424180fa096c12084b120de20840284241854a096c120832304c21002191c4d902322224396805084830af4147891283a30c8c61b418b8082062a0c8c5632415056689381590e72145c1dc418b8786490c1d440b7808602da0c3c4d900f301e42718d0080f333cc03c84e516d501e667f825b14c2074403c8187181618e4577825318922efc1ab814104024a840628240830f074432d86c51182035203cc16919e601e40c391cd2a0901e61a1818b02ce31e49a1823700f1062e1a9825b14c2031406a834303a20644605812903161c9438480ed15dd064612d8a6103a218e45778c49024601a40c8434389b634041a18c792686473411b83e886a7094c5df433f837a0f2a063c0c5018e2eda0fec59503f90cd619a8b92867729e467584431a190a4e341889e829310fc0a482c705520a4c7b242bb8576118c15c40058b260012120c75f04810c8e240847b1e5d056633c815885e7011419942b58c2e4a420d9c2cf10b1036603f82c703660362136c4e904d906662548198855f38fc03f42ab8a4e00049b542a5a4ca022c004875684db0ad4319426780ae0f52130c567106e112c41f423180861a3c1ea42218062445a0f3c1e7044205e41558e0e84430aa41568e3a83cf005413082af1c55004600c801107a9073e58d8069151106cea4e8123024e2cda0c2ce0f1c06385c29c8e1e82e3389c72e8e090a72395a0acc5470b4500be0178ed68203035c183928881db075c05040e18a1a16b206ac10101da30740c280e114ea34e417e8b0501aa1fb403484db046234ca080c0ed183a34e417e81cf02021b740c28b7d1a5e05a40708a7503a22c143f6811f00d20ebc18683f7067e31fc3348af704a649d416e801f06b2031413681431a562c0494e82d327f615e46734101830a2df40768c1d1a760d2c1fb8b0481db03b40ac8d2b029634e4178864306ae040469d86c5050e038453a818516fa07444d58b0500d22d140b892050ab215c463f87150eba1f0c3e68c2f09220994a3584fd0cb234bc0d9858722410566582822101c2056465981e722a908860708159196629d403480ed020234ec69c818516fa34cc110860d06fd079e254854881db040469d8d39030a2df40708a751356314c582815919660c2403b8c7f0686059c32e81711a56446413283230ed21f8c07691651a6505c60b38355060e01a436281d10c82050c90289d5026a0d7438a85790ad215c430780c3018e1d9c13383390b1205c2080cd3901c229d4582815900d232cc0808c5309c634cc18c8253003d0406184810081ab061406a863300fe1fb40bc41858a922c1407082f3054a34cc0708a7503ae06148b2825300d20b7c00f80c501de1c1c38c816103ce050431c8c5283cf038453a81d7054a34cc3718069030a094c00f80c501de1c1c38c916505be079c0af9205023634ac26e84a908462c04232867a85e7056465941cf839e32ca152c0e114ea075c0c281cf196613a469d92390fc21c24129801f051303143ea418581c20a240c28cb28513038453a828919ce11342728d328513094c2748d3b01c229d400f82891a6637145828d2b1a72075c0a186c5060e45940349205026a1c5406a874b0eba0c241668c52851313a469d80e109fe03e42708d2f160a038453a806903be22ac3ef87db0e321f3469c8307183e05849028c53027a06ac695865129ba11748e3425987360e2a110c287160a34e44d589af1a6617840768c7f0fbe01dc38c8c530eca0bcc144826528d9073e0708184823f01fc3f682c681c3096c5828cb303b2038469d84e31a661b5c2748b7d233a1f9c3be862e81c3073c697865b19661b2c33a8b0503b203842da836d0eea20241108b7d09160d241f19231023e4f82110ccb309ca49fc69941cf996616cc27084df09b22e120c2cb0502b329d40ac8d3323aa0c0453a81590b6207740348d33237e1dec385825906c60a920acc30106c613945be81cf030a0564384877927d106161808a7503ba0d8c0ac86cb06924fa43ba8809030a136469783e30cb611a4918418586024fa40348353030a04f40a0814318a634ac3288220839f29d419d818306c6138c0e7433b80d20c0469986d7065e06c48ea415994ea01a465983011a7607741a984e31a6616c48df877b0e16096441980e302b20a960a18d2b2a7e098a12cca751a1203e488e42218442339c25484a308ba0fb426c8d2e839f136424540a1818a0282080c101039e0a9465941cf86c62c14274825916fa31fc19d85bd0eee1dec3e3881319660cec00f81cf0b6e0a1c33a82631a720c04368854907860004730806320de34ac0a19409254e4a6497086f0854b)))) (q (q (q (ReplayFast.packedGroup 6 0x732014d11b074a097488d81ef04ae16e4a57885703220a942f283c31c52017c1ed8231008600ec01480728087158c9998043066a2c642dd80b2807738a411882c70a560fac11b8597070a0cc408b803a80532c2c16382ed012e00a41c6847d0f1201f439e82870bb21edc7bf4029891612e400f8095005201cc03880e30312221c344836885eb0c5443b426984d23d4a0f8cee104163bca0c8c5b90baa00740c886c109de14bc88d857b05ea07c41ca82f68a5f13bc2ea801d1c5206e429585b92abe1754323918e89df06442dc86c10397032449c419183220f5c2028c88832316e4360955f10ae175432384af03960eac2d78c89019206e45b9403d95e601a41dc4031969613bc252402f807a00c4017404380860642153c043054d07f602181fc866b010c19a429380860a4a236c04308d90cee021833a867f010c19f418b8086062a219c0430865073e02181ce8203010c08043ad80860eb2070c04301c1147e02185ac8a2f010c2cf424380861652001c003048510d6001843488d7000c235448f8006123a21bc043086d039e02180e68723010c1c840ab800602aa278c04309e1002e021800a8353000c0d440b3808602ca04ac0430129070e02181c28257010c095450f80061c12041c04301050f1602183c4835b010c0d640a9800602a227ec0430cc10ba600182e88817010c20542ed80860bb2101c04304050456021811483db010c0f64473808611ca00bc043002d05f6021817c8517000c145437580860dd2269c04309a508ee021823a8713010c1c441e180860782238c04308e1035e02180d684ff000c13f44f780861e8a273c0430a75137602186ee894b010c25244b9808612e226dc0430cd503fe02180fe8337010c0cd44b18086231a07cc04301f1069e00181a68947000c42741e9808607a224ec0030f51122e02187d88903010ca6744698086527a232c0032895118e0218a2c88ab010c9b544418086296221fc0432511037e02180de84c7010c13141ef808607ba207c04314150fee0218a3087ef010c51b43f5808627ea164c00305910fce0218a2687db010c53543e38086283a1eac043150d0f2e0218a5a8777010c52543b9808629921c7c04313fd0e2e0218a5e86ff010c53e4367808629da1b0c043149d0d760218a7a86af010c54243558086294a1a9c04314710d160218a408687010c531432d808629ca18fc04314550c6e0218a0485f7010c4fc42f380862832175c043151d0b5e02189f4857b010c510428f80862872133c043142d097e0218a8a84b7010c5214255808628a2120c04310d908ce021886883f7010c4fe41c5808629520d0c04314fd064e0218a56830f010c54040b5940e010e05a804280a30d846a79493170d010e021825b00a20c420b2d0eb271901f603e83fa81b334a4123407da4fe0362000c00100f90416304918a81e701a407940af8822041402085b9015e0f0c12f840d0636191c11b825d025a068400583db0012547c04c82eb007504b6020826707bd041618d80f78c9a38a2057c4e301ee1b6412f81050036104413082a50636062c3ac80af21c654141548232820b03dc36c85b908220984a578515075103de274809d0db2097c26f8261054a0c6c53382a705ae09740b4812b107e07ec93640f586360c42079c1c52785028e694924a80f333fc0518c9b0da203cc5b5807901aa2bbc41f812306c2047c14c8cef02823124a16838f18f1028e0518cff060e2bba051c187014503ce67f8aef060e33fc06a807915de13a46808617223612c425a91651936076498880f30c860cf41a38c4918f250b460540f381aa185c577836703b24c443ba869d101214ba03cc0791a02138c16f80a38c1612d48e6893880f32bbc03c82df014633e40ed910f0fbe182c38c825b0612298467f8c4900d2307a051c2df15de139406a8b6b28e6061c64d407995de01e464d80a316d603cc605407981462dac07a84b509ba01e207ac0a316d6302c57780f5193603ce07b80f31a0103de16f84e70c1503ce0ec80d50c3e0d1c8c880f319f103d607a80d518162bbc0518b6b04b603dc976913b09d2340430f825b14c201a474340f781aa4f4467f40f58146153c5b540f389ba139c679849d1a01028e60580a3068a326c0798187096903ce60580a3068a326c12d8a6101aa04a40c180f329aa2bbc8e680691c3903ce60580a326aa39ca051c0d5181604a40c183f280a3010c02883af047a000412a825b191647ec187853725ca00048fd8c8b061e14dc1d7812d04be541420b83fd09be24e418e84b507ae1a92028c00104b6322c8fd812d04be5414187853709c60ff2021ce290003097c000831f0bfa028c028819300ae010c1ea4051800217f405191cd107e0142021c0430481028e20280f705e6059400085fd081e01141ea8f090022473407a831f054a097c38f80f309c6139426c823103021b0c05182bd051e0bac08f83fb058e0bec2208c1918222ae40828b32863f0c7c00091cd065a17f441e431f8bfa0c7c028432d8bfa337218fc001258508369618416837308340dc825d0b21083631a81b900aa097c00185b907ba0f6c42b825d09d2231c10685d51912115417a80430c66072c47a9137051e148c481420d84be18d42dc832d07ba02f400284f0837335ac0dc820d0086097c196857b02de0c7a106c20d02de) (ReplayFast.packedGroup 6 0x446007811080a3003c0284079801e01e20fec00f03f90f16007846c8773003c2194101801e040206ac00f01a9047e007811e8487003c12143b5801e16021b5c00f06d50e6600784b68723003c1f740e7801e039a1c7c00f0fd90a1600782848713003c1c84385801e13f21bcc00f29b10c86007832086eb003c2c74369801e102a065c00f019505f6007817c86cb003c1ba435d801e0ed21adc00f0711078600781e086af003c2af4223801e088a06bc00f01ad0d5600784ec86a7003c1bc4347801e0ff219dc00f09b503fe00780fe8337003c0cd40f9801e03e20f4c00f03d10cc6007856a865f003c5ff4323801e4c4a18ac00f279d0bae00793da85c7003c21f42e1801e103a16cc00f16710b0e0078bea854f003c5684293801e3232140c00f155d09f60078c4c84ef003c5e2426b801e0fb2131c00f163909860078b9084bf003c6a8425d801e318a12dc00f17a5095e007835c84ab003c1ab4241801e0d52119c00f06a508c60078b5a845f003c55e4213801e30920f7c00f199907b60078c2c83a7003c66341d1801e2c320dcc00f159106b60078a9c8333003c6614193801e2f7a0c8c00f04bd0616007825a82ff003c12a4175801e30d20b8c00f1a9905be0078bda82c7003c594415f801e2c4a09fc00f113104c60078baa825f003c6ab412b801e2272087c00f1ab5042e0078c66820f003c12040f7801e08ca07ac00f15c1037e0078cbc818f003c5cb40c3801e2c7a052c00f199d028e0078be080ab003c6b04039801e098a018c00f0acd00a67fe85af03a10096013810f0869003e007802904ba03d2007ce290b7200c40b180250052110429f86750786003c2f28039071a1e143fb85a700e100c6012802904ba138c052402984ba00c401480551c5100c601280290dbe0e142e88191001e16e4064803107ca10741f08019033100c60128029061e0c4436f83850ba2174c1b480c3072a0e4c1648273006209f4a5b82be806300940148311061e1b7c1c285d30ba20e4c1648273072a05bc174808105b2003c2dc819101462e0c96885f105860a1c06480c3054a031c1f481ed030a05c471084130dfa09aa014c0c303de16e400780250062105c27584cf005203241f0842707ca0ffc0c884af0f22037c0e640298186009407b80290c7903de01280a589160a92018c0c3004a13ac20283950062127c0bf80a502de38a409788788063031c01280c3054a06440188b4b094a49fc43d40c788ce5412061c4e5004a030c1c380c7054a064412e835b0881031e12e80c3004a072c1eb84e5061e546427081190639030e01285b9001e105c0c884e1006b4d3c11e40258186009401a84008187097441f803508fa0a92057c4b50d350096057802480d701ac71c40af806a02bc25a83c7127102be00080f68147003c2dc8257102208f2035c67900b304c40ba40358dbe098401a403d85be542a01ac2a509ca00d401e80590af20af202cc4430af22de201ec03504ba000415284e3007a0c54170833a807b00f4221805900d6048c0518d25066232aa051c0a30af232a2051c67328e500f601e80598af2016201ec123007a0bac0c9806f066100f626e94730af2071201ac25d09ca138c01a834307960eec1c7826729260ee201ac25d07d6139401e80c7107e070c1e28b53152e2db45b18b6111722c8c368930b0cfa0cbc3bb8773006a047438c874b02c2492c09f81d2807b097441f86df070a17041f584e509c6028c01e80690b862b5c1b28aa88147097427281c300020fac27180a3020e5412051c83f01462b5c5798af128f2185c1a484a08147048c0af80a31a0651cc64e40a38e321ddc38a874b001e16e49858c9301462eca052c1ef0665023606180ee801f003c000800f011a06e402a8191078614ac02b825d046e0a941ad80a504620b1a052c441070e0292046c163001d0176168853280b32bf422182f2801f24e4714816f0822016436f8323070a174c02e83bd001e006402d825d0b720c3c18887ad05d20acc2aa828080bb10441d483e100b208dc2728369015e097405d845f04ee01741cc40599c52097411b813700b210441f0822704ae38a42dc8e3903220f0c20885e5017a02b428f83ad011a14d4017408d8b0a0b8c454950680b338a415280af00b21754130808d0dc20c3c18884b304262734414950504e206b405c883880b30da415280af00b202f4a82825d017608dc247822f08e101662088059075202f415280af05260a9c12e82e10255016600c800f054a02bc1498e290b7238e420885e500b21e6412e812b001e0b7c29080e124fe08dc0e682270216541401793ef068e22a43ac448f835a54121bdc61d06f61aca245c19106b713741ad883688fb20dc22684dc86cb08441b242c589e60b1201cc03910c51106220807284ff09fc23244419c5211f488d407b80f61c7c220447d87ba0002099c719026511d638387030ebe1d2c166446b8d9e15ca22fc45f2a090ed61da82ea88370c142cd40178b72005a08bc51d022d0fae2dc85d6874b02cca6443858b7217ba1b4c5b9295d0d86059918e866b14b42474331860a23da18ac41b06c10bde18084d6822f14b423540df84ae037a059c007016504469ed846308a20a7a071c427077902ce1d780011c51025623a9181057d01f60f79537039901361ed928680870e54026403b8222)) (q (ReplayFast.packedGroup 6 0xb2c132830d02c902e6143807f03ca06f427f8155017214040ce87df07ea1efc2ae848508ba443494e8253096a0eac1d640b982aa194403f84ff0166035c0fe83ab29ba03f41d080b9082e462c0828334823f18740ef85050fbe204c04685750372000c3df848508ba0a1c3198179037a01fc27f811f04a604a208fc57503be187408f81d0825344343288155253a12d40bd94dd0759027e928809e823f0bf4235411da21a19440aa929d096a5374261411185f2072207fc5750359000e07386cf0c3a0a1c07f85010fbe1f843df8709090e047c27483870cea13fc05982d700fe3cc479984b5000604447938a990d52477207fc11d01fe047e0bc84e900fd047627484e681ff13fc0fe80d70d9e1ecc1c38111001d039e36784ff0c3a0a1c0c1812903aa35e403f81790f661f7431983870e4603fc0734111895e00140fc40ff8006075405984df082e02740c68169016a11440af40e7850e18cc094818300fe0a840598f311e6612d40028003078638640a78f26813f094c552408d85ce08e2039c09f011a138c073832500e5039e38680d38aea0352067c64128b9027e272808c811f04749a4408d811e1c32030c0610119023e2ba80d5019e0b0c11781410e1a027c088808f0d9e0fc4a26817509d20b62067c70d0466023c11780cf05b20e3c6bc81330fbd033e047870d01aa027c07f81e10466077c06784e902ea185c88792a508d61f7c31d82130f7e0eaca998155094e001422e85af070e120a067c6b1045d027e047870d046608bc0ef86b101e50266002800080e701fc039409780d2033a047c32503d9022e714803d000101ce1c782a102e901c60e382da80a72db45b28621152d0136119861d032101060e381b2807b001488d4027860e188a005c10b05de098a002c3c3011e0f74585800b016e025c0048073071a1e143fb87890e7a004400280e709c602640458071161610742be93090b4a148c107838906ca4cf41838510800b0f0c04783dd1616002c05b8097001201cc1c687850fee026404580710022009c080852904d2001417a819a804f023c1ee800b016e002420b83db009a047c01c400b89620f6c020800b081a009a005c00907ba01cc43b808f0962034c04c83c316162b143c4873d122e022c05e809f0a56014c020800b046e00241ed83c322ca0e1435c803d081a09d2049c0ad0125047e8b2811f087606ec66d837306c1047e8b286ad271a0d8400183a481f3179c7d040e7809a039a04fc09f01f104561b482e281f7036c2bc83b481b701e42ba8d02819f07641b687770e321084aa4407b818600fe09380d4801f000c00780db0d22105c29583e4801f138c25a800e806b113c22583d4801f00d420880030d2219d401f80bb001e24e201fcffd21923ecc86c803f0b06437c0c586a6806b000c348820d1271000e343868d0d22138c2028019050e18b403d803507f206a400181a7073e12ac1d480790eae248c2d540358d22103426f803480f71a443468687081a0064315862d080a01ec1f0839f0f7101ee2068691003218ac316807b0f71027e08083c5058d01ee346868709c6101426f8525073e0f7c257821f0022100a00cd275098a137c271807b013e033c0da8019077e125c32880fb22f21d5c0f083cb052d03ee1df849712710066346868709be49d403d809f0032138c02b8153095624e200cc40300321452067c42d26963bfa04fc4e90d22027c067840d047a094c11492652a0a38e42f3832e819f101404f83e500f6138c1ab83eb0369027e03d83db078613a4206840509be138c343868d0d22027c1ab81b509e608f49a792e5085e0eac16e8519019e271c0db84f9052e23641ad81e92346082c59640cf85a2155c31e409f881a137c2718691047a094c9a7953f0c7d01ee1f68405075213a420684df09c60f9c3438691161608f410e934f07064a1c16e809f01f6033c1ef807f095e1854186807b0291033e02f80cf04ce0d0c9fb91cd0775033e03c850708a210c43ed8ffd0616033c0f98bbb1646007c5e087cd071a2474406878108c2197c2b240fb80be0ea407d807907f610c45cf40fb8e1a0f7c11d91df00be12bc30a830d01f604542318516822b1c34367916308a22a8c1729415173903ee175811e813f08f49a79287043a0ea41f3860d013e1c346048c1b03da30a459b8ba107ee458c3a6875110261dc4565880d18461a7430a829f21e1027e11e934f250e087402f809f16f62c9c5c98261051e458c3a6871905fe2a6a04fc115047a4d3c943821d07ce183404f80d51a5a007c69a832d22c61d343a888130ee2203434e82fd21e1027e11e934f250e087402f809f1aa62f5c12f818722c61d3438c82ff1621027e943823d043a017c1d4809f00f233ec1c58bbd018a458c3a687510e321c2c17f81fd01dd027e9438419047a2c2c1d483e707be027c4e381bf0382116204fc169025208f410e805f0cea1834132841f0812025ca5080fb07de12fc40684610d2a1a7434f865f04aa027c8b08bdd175253cc556409f8e9a1d443df8727090e063486f809f1e4605ac77a425584aa0f541f9834509a21d821f7c7d10fa61c643df87090e9e121c1c687830f4e0fbc1fe82550aea0f521fec0c522c6114c07743ef97ba0bfc55643ed880a0f8427184b512710fae24b84ae87973c24a50407b89625282007c00f00f5) (ReplayFast.packedGroup 6 0x12bc347804901c20adc1d780a1078602dc14384eb06fa094c11e8235017e13dc2be84d50059030601282b1014200e400b831c81730ac418e40ab813e139405584ae805b01ac01680b31c720fa48fa90df2a0d02ae27284e9016e028401280bf056e02ac19d82a4815702cc0354091802e12a401c823d0c720242050c4b5013e01b427180db016e00941d782b700d701aca82409f816e38a2012c1eb004a01fc04f817b093212ba04fc4b500fe067c0de80b3004a52c41d6824d0479009603f80a1032e02842a8809f00720794055804b067e10141c980248157027c00283e08143027c0028e28813f01fc04bc4e5096901be267953680db01b404b857900de0a1c1e18001005215dc1aa825322ca02cc0c981910c720b7c06281d7021605041008475014210f41e78e431c72388c20285391c89025e2bc806f0786000401484e30072023c714830f0aee03eca828349067a031c0b9829280df0f0c01484e301f60f0c000950500e60d2c2728374805315e4014406d80da01bc03d4029805215dc046c035021e064c0c880c500da077c07780518e121f842814029806a15dc0878253011e00c44194017895200142718253011e0e4404f83e10736005c7fe802900a201ec26e837f06ce07641b681430eee0a643e3948280a3094c271808f07220144180809680a3094c1f0839b0052138c047839109fe2c1c131805102422bf421c83e709ca136404680ce80a302ac456888080533ff4271808f0722014405c830303ba0db43bb87c700524c54246847b01a502e6182809680a3023c03d841b0aea095a00bc253002e138c25484e50aea070c047839100624c34028401789c6094c04784a9002e13741b384e50171005e272809f09c6094c0478391000e005c25480050196033c0608349115a034469e40c1811e138c06580cf03ba0e4427f836b0ef61dc4060843907ce136413d88810119033e54f833717110236067808d01a3048c17b40cfa8e60f32065c08f01aa031c01880cf00a9030604784e301820d941ae80cb082e11241f384d9018e448409740cfa8e6098a065cb7928e62bf205cc0b900f5014606a80510186033c0e840b9857a02e40c840c1806213742248672813f005c003823d07ae094c126824f0182032c0258397013e11fc188830f04e60d7a065c24f049a094c06084e309b2142c28684e50a9a027c187805d08fd0306271850b0589016e10a87fa802f0014208801707c202b405e823709c6212c12984a90a1a13642068439077a038c128801b00b6060435c88791c51005e05e8253017610440568237002e0abc187945502121a3ca77800507c203742cc4017802e027c188830f09461ca415f82710c8a15540d740ab8156223c2ab40ab90420b7c83740a5829a054405588a4811f03440478cc90aea032a047c0cb0aea029406580df03b6501c3f087090fbe1c644b98977038a32d40308069174a03ac0d880c102ba023c0ad40df81e2032e06881ef03a6029412081df066203cc07a40a581d2029411880d103de0c8c0e98241019603d4034925d01a9032e0748030814b034407481ef02fa032c01880d103a6035412081df09d2029488787df1026033c07380de81d303a422880fc81d303442ba8cc881cf54fc01c408f824a023a068c0cb01ce090407a80690732136427180d5014a066432d81ef01a2185c254857b09ca4434118845d02461eea073c575038a15d457180e909b215d40348cc50222039c2ba865b01fd03a60748423020904462ba8cb4820b15d465f40ff8bb613945ae40fd8aea0712074c575038a32a422482a481cf138c2ba8cd081a3090405281ef0732035430b8241006203d405280df00d20eda05fc3ab2742045c0a9821f07c20e4c1ca82c9015211bc41c4027804e23ca05cc12328e602fc0a181a0806b00d4087844d032100561518014816b0ae40a48072813f03a41608072811b2c842718b1880f70b842ba82f2805315d40e840038d9e01ec00181df2381000e001831b00f600a4367861d05fa4a6440b87c9073a138405a407b8fbe204c2ba80030c3a074417e93828007000c274802981ce03fa001c00301ce0a1c046809f0fce1df40148aa1035a35d4597825324a22a42014c02900f6138408c407b8c3a023414386330006046c359837b051a03442ba807a811b00a414386330006046c1f1808d0fba202405c80e709c20b5a05cc2e1023202d41bd82b4811b0f8c07382d705c200a422e82870c66000c08d910f0346138408c80b506f6471c8fb82b480530a1c31980030236039c36784ff0c3a00a404682e70472205c3f1809f07c60b5c10293cd0a020fd417680d703fa18941d5840d0f69027e0ef8507221e030a046c2fb0372044404f8ac080534a7488684b5000a0eac1eb80d70051000e30e80030172080c28287df0fb61f9c3df88130f421df4242808d08ba03f408283e31aea07ea082c4ff020a35d456080f50ca2055494e910d073612d421494dd15b10416061811d159903f605c800301fa0414061811115c9041600180b901fa13fc257861d050e18cc10185050fce1df46ba80f508a2436a07ec28707c607ec240943281730a1c30e80030c6605e403f84ff023e02e4257831b09c202d49a381948173000c08f83e3050e1874319817900fe1b3c05c82fb08c608143218239279a0fd440781a50eba))) (q (q (ReplayFast.packedGroup 6 0x9c01e826d29a900fe10b800b01c900f60058224806b007403980318016009c1548029842e044a013c00b2a09007600d83af050e0acc158803906c60c24005851b04421ce43b687ff005e541471c806b00b20d3c18992cd014e05642ba851280370074006c00b0036003200ec03922ca00a414390610029006e01286a0801b002c039800d058e0aa444140158016016a006c29d0029002e04c800b01923372005c00b0002026400d8479009e0a9402283d9001a0a1c008801d0106082c2f583b107863acc80390170bce4d7418b80370e8a1cd4805857d047a094c3748437064e4bac408401d8132337200dc09903fe0034143800107864182006c073013212c4006928308ce0aa40f8400d88aa0032009c21501150036006856d00e5003603980010962002c1c3800d053a0aa4148808b0192162c1b78455078219240fa8041269a13c4007c09900020ca419382d3039a021412784690665003604c8ff480170004002852b00ae0282001c01f001200e400180b301364894005800d001e179c10595390bce38e475180f908aa13ec1a0400f861211ca006c00d0136007c00485c50da6087412387510fc64702006c0b30479002e04d801f0012002c2e280b3280e1f7c3ed87190e96036416f801f0166084411e821d08420922005c00900f61144929801e8013000c13180030322007c06280390012000c1ac809b09fe05c4046814300f2003416f86b1001601dc149800f018e13a402a84e1025e0b540b68206801f03141ac809b09fe059c1048703051203b404e8026801b002400181710286007c06280690166026c0b087150e361c643a587090fbe03b404e823d2382087434c8248801300340048003003e026c0c880510511003600184ff05c600d41dc83ab274202ac00184ff006a0ee41718005017d00261318003803e026c3678575001214243ef87db0fc21f9c3af88130e961c243be80b1001a01ec095813f018a01843c7880501de023c032800f01aa000c039875b001606e410082cd0472208c12281450ae215a430885c91309003e03d809b0d9e14243f08709018a03bc032880500c20f0c3ed874b03a208448e58823048a1a7c2e485cd010e0864320813f0256026c36785090fb61f343ef87c701664ee4306853d001e183c2f980c309221b741d181ab0982057a007c73106721bcc0a38492801b15d405883c30136002436785090fc21c243ed874b0fbe1f1c00f83070512041c07b800f04ae48d49dc88930936502408185f30a7a019c03182110ad2472c1d383390f2a172495c800c801f00242038575003e026c36785090fc21c241448185084a023c3ed87a10fbe1efc007875b253a035422e8073009a049c242400f873615e489a8079075609aa004c575003e13fc004807b03fa035c007801b072a0354009800305be01cc49c84b1078e00741458223037207442e082010295006e007800909fe090c2ba801f0026006c018800301a900c603983090071006e0dc830d04020a1c7a690612001004e007800900f613fc06b81fd0aea035488d803100160244a99807703a20a9c847803d02be13840d6400f89fe00240fe800501ae02fc2574009860e022c2ba857900f200fc00780090072007c27f80b30136004c1f08411047a12bc10e85050fb602fc3a5924b04d5004e1b7857900f20f5c1cd8009003e02cc71c805f0632274c0c282570026055404940138736274c12b83ab003e0c640c280430026006c1d684c680bf085c108950707a21e342bf8583019a472c823842a80870e6c004831913a6061412b8309076600940218838801f00e42ba801f1272017c18c81850612003a01fc01f0aea15e403c8039060e01a40458319088e1b3c04d8505116e1f7c3f087190e120584076813d013a00fc039830909e20c5413e836f0a8a02fc00480aa804f009c714403d88a204fc095828703a2178406184df02be423c3cd4027816600f40088101004e01c4048c0730d620bf41318451163101c6129823d00ee4b94a5590ff0376115c038402780161144013401f813e02445588069016e2f7404884e317c600e40368bc109ca136459580a3003d02de04f80910326114415240a397b2371432d85db17a9027e18f8091812215d404f40918aea024200ec00500220eac022847908ca1ae400e4091812205fc140816f0162077c18386cf241609dc0518011000a02ac12d91b7240902ae1d583df022e11dc1ca827e81470a040b7817f017e096c12c824a812300e427180ab012201cc17e80a30c3215d40bf828103ae04d412d8dc5016301b403c40a389c615d405140918072459418484e509c615d414080a302c6024409840ab8d9a1b1405140a188220f7a007c073096211540028445052e17fc0fa863324b606d40078378813f05fc03482808137077c0ed807a8123525400f4049861e12741744047816e00b420880a1033e105411b8047004a0a1ca77809f056e0f0c71c950500b2089c14a80b120c2026a005c00b060e0bc40dc402d813e02ac05080b7004a0a1c15b80e1009203041b1830906e200b4010c02106260ebc1e1806b2a0a38e402c83e90a860d3c3b7876d0f0e1ce43fc856f237a442c2d0950680430ebc00b823d09520244a5592410a4a14b4010402d815603041b8802500920adc1d780a1005a2bdc3498665086d00b601280ab0182) (ReplayFast.packedGroup 5 0xe0411e824f07d20c3c04782df24fe13a403982852a0a38e415f806b00b20b4402e81cf05a61324009400d801601cc71c80390012005c176823f011e0b7c1a987770e7e007411b8411044e2c2ca8381f70b0a0ddc006802b005e440401994b705620adc3a4821b031e156c399400d801601cc71c801d046e089c2c284112a0e54141e1800d003e0d1a006c2370019007618780390012005c28f80732a0a08f4114824d068e0e04060813b003a00ea00fc67521bd007615f84df2a6d006e2d58fb2801301cc49c83c70396094c005801f22aa0a947a685ab0402002412e401580160fa4a8290e1011236dc209859d0979004e0058e0f101638d2006c0bb015a128c1e9830e8017002c1d78012801700741e1800b0036003414390610822005200dc01d0786009c1439061003600fa013c07300861544018401b8822002e013800b0d42006c01680b4804f00741e18027050e418401f8027047a007400d800b072a0e4c1f4802904a608ac116804880530a1c0058e39237a1cdc3fb87390eda1cec37f950500720d8c1b78371006a01ac014818306a100d6143804c8053002c71c85472a0a0a1c00d82bf00d613541a785a9038e0c4c2be845a804f009c039801d00620094269402780e600741ca8393047a009c154803d24b618cc26292750bf613a4188825302ee04e4014401d803a00d4143806d20c2104401f4035803a01cc05e807f0061007600d8035006e0a1c15d801d002900de006803580da011401a828720c200fa01ac23d008a01b400d800b006a094c115822d011e009c1f4830f139a00dc30682b70aa600a42878189014a014a01bc01b00160afc035804b01b619541744035850e002c01c836306e2009c1f48e39006e46f439d87390e6e1bfc3b687f7006a013615b85530052104c0c48081069a0d44189867529560f2201ac02700f215d401a404580e600c4012800b0036085c72d4043807a009a01ac00b1c720164035832b22b5006e00d85ff006a010a00dc035003612b401a80730782009a021d25b003500d601a8411003500d6143800b006a0d8c059801305620acc8708541222e009c014806b07d21ce40c4866c806b002c00982b105660ebc01c823d004e01640148e3900d60fa440584bb00da00d427180db002e24e201ac039049e08a4005830f05a200d4274828500ba0b4c26484cd0e8500d6159800b00720934158851f061e09cc167803b00fa01bc2658742803700d40098073075e006c005950505520894014810d26b6438c9344029801600a201ac00b00260ebc58582870562088439d8787005e38e401f806d22b9007603690608037007400d803500e6)) (q (ReplayFast.packedGroup 4 0x13d41278278802b000c1438009055600142228553273a0a5a009c0c900110036258804129420b44007934c80130f0c0018287127200940048411005e00343198675001638e4a8390df0b0a0072006c2870019002649c8003050e00941e190e10012004c319800b0cea000c1438e392a0e437c2c180191099004e001828712720036012800c8013002449c8003050e009400980150b1a003200ac3d706e20a1c012829b0aa6158493a8253095e0c841ca93a10151004e143802500ea0036005950503ce016410882ad1d99002609b800380120264036800300f238e42f392648007002404c80470006104401792651c72002c2089507046e089c2c28488800701cc0048099001a011c03690e104a608f471c9265002e0acc00a84170006204420c8012802b002c9328405109a00542c187010ffa4b5a00bc00b00120264039804724ca38e415f806b003e0f84a838017014e1aba00fc07300120264006830900b2499411e837106de0d8c1eb801f095e02fc1c981e30229007e04c80730952055c010401d846e089a00bc4950c120252009cb0b00260e343c187a71c01004e0059506801b004c00680970011004e0399505001a00e4004830f00261af41a3401384de08a401183d2801b01cc01c8009002e003405e80b900e6002401c8017001a) (q (ReplayFast.packedGroup 2 0x160038009000a3372004ce29000f001c00440038012149c036800900f2000c27184b50015000e00480db00060a1c319806a8017002c00d400980120014006801502590036009837106de000c14380090556005411e800f001a0a1c1558005052d003e258801106e20dbc143829b03ea0c34167800f0506) (ReplayFast.packedGroup 0 0x28001000601b4045883f22ca02ba001c3af0005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29597 : (runProg 6 (evenMask 217) (s29597,get4 s29597 0) p29597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h52 h76 h82 h83 h84 h86 h88 h94 h102 h104 h106 h110 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29597 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3829,(R (R Z7357 u44 44) u83 83),(R u1 Z4 1)⟩,⟨(R u20 Z922 20),(R Z4743 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1911,(R Z5540 u124 124),Z1911,Z1911⟩,⟨(R u113 Z2952 113),Z6711,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z194,(R Z4072 u76 76),(R Z7691 u94 94),Z194⟩,⟨Z1285,Z4894,Z1285,Z1285⟩,⟨Z2156,(R (R Z5691 u106 106) u124 124),Z2156,Z2156⟩,⟨(R Z3201 u46 46),Z6857,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4396 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u20 Z1411 20),(R (R Z5037 u76 76) u106 106),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R (R Z2475 u44 44) u46 46),Z5787,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨Z3380,Z7106,Z3380,Z3380⟩⟩,⟨⟨Z669,(R Z4564 u106 106),Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5177 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2705 49),Z6031,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3632,(R (R Z7233 u44 44) u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3874,(R Z7423 u94 94),(R u65 Z28 65)⟩,⟨Z1038,(R Z4766 u124 124),Z1038,Z1038⟩,⟨Z1989,(R Z5571 u106 106),Z1989,Z1989⟩,⟨Z2987,Z6747,Z2987,Z2987⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4116 u76 76) u124 124),Z7742,(R Z268 u22 22)⟩,⟨Z1301,(R Z4920 u76 76),Z1301,Z1301⟩,⟨Z2237,(R Z5725 u106 106),Z2237,Z2237⟩,⟨(R u63 Z3239 63),(R (R Z6912 u44 44) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z471,(R Z4444 u106 106),Z471,Z471⟩,⟨Z1469,(R (R Z5056 u76 76) u124 124),Z1469,Z1469⟩,⟨(R u113 Z2528 113),(R Z5835 u124 124),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3451,Z7139,Z3451,Z3451⟩⟩,⟨⟨(R Z718 u94 94),Z4648,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1782,Z5427,Z1782,Z1782⟩,⟨Z2753,(R Z6186 u82 82),Z2753,Z2753⟩,⟨Z3680,(R Z7255 u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3976 u76 76),(R Z7587 u94 94),(R u65 Z62 65)⟩,⟨Z1142,Z4834,Z1142,Z1142⟩,⟨Z2036,(R Z5606 u124 124),Z2036,Z2036⟩,⟨(R u63 Z3024 63),(R (R Z6768 u83 83) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4164 u106 106),(R (R Z7777 u44 44) u104 104),(R u15 Z302 15)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4980 u76 76),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2318 u46 46),Z5743,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3263 127),(R Z6996 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4492,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1507,Z5124,Z1507,Z1507⟩,⟨(R u52 (R u49 Z2545 49) 52),Z5854,(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,⟨Z3517,(R (R Z7175 u82 82) u83 83),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z748 79),(R Z4688 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1817,(R Z5471 u124 124),Z1817,Z1817⟩,⟨Z2806,Z6311,Z2806,Z2806⟩,⟨Z3715,(R Z7292 u82 82),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4028,Z7646,(R u20 Z147 20)⟩,⟨(R u88 Z1228 88),Z4865,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2089,(R Z5645 u124 124),Z2089,Z2089⟩,⟨(R u63 Z3140 63),(R Z6818 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z353,Z4328,Z353,Z353⟩,⟨Z1395,(R Z5009 u76 76),Z1395,Z1395⟩,⟨(R u110 (R u102 Z2383 102) 110),(R Z5768 u106 106),(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u127 Z3299 127),(R (R Z7048 u44 44) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4528 u106 106),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5149,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),(R Z5872 u124 124),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3577,(R Z7200 u82 82),Z3577,Z3577⟩⟩,⟨⟨(R u15 Z768 15),(R Z4714 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5507,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u127 Z2852 127),Z6571,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3761,(R Z7333 u83 83),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3847,(R Z7371 u83 83),(R u1 Z12 1)⟩,⟨(R u20 Z973 20),(R Z4747 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u102 Z1957 102),Z5547,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2958 113),Z6718,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4080 u76 76),(R (R Z7707 u44 44) u94 94),(R u1 Z201 1)⟩,⟨Z1289,Z4900,Z1289,Z1289⟩,⟨Z2189,(R Z5700 u124 124),Z2189,Z2189⟩,⟨(R u110 Z3211 110),(R Z6884 u82 82),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u65 Z434 65),Z4409,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1421,(R Z5042 u76 76),Z1421,Z1421⟩,⟨(R Z2479 u44 44),(R Z5820 u106 106),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3395,Z7112,Z3395,Z3395⟩⟩,⟨⟨Z688,(R Z4584 u124 124),Z688,Z688⟩,⟨(R Z1733 u38 38),(R Z5181 u124 124),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2713 49),Z6067,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3641,(R (R Z7239 u82 82) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,Z7432,(R u65 Z34 65)⟩,⟨(R u86 Z1051 86),Z4810,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2002,Z5577,Z2002,Z2002⟩,⟨Z2991,(R Z6752 u82 82),Z2991,Z2991⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4132,(R (R Z7749 u44 44) u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨Z1305,(R Z4956 u76 76),Z1305,Z1305⟩,⟨Z2273,(R Z5730 u124 124),Z2273,Z2273⟩,⟨(R u127 Z3248 127),(R Z6920 u83 83),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z478,Z4454,Z478,Z478⟩,⟨Z1491,Z5099,Z1491,Z1491⟩,⟨(R u113 Z2532 113),(R Z5839 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3458,Z7146,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z730 15),(R Z4660 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1789,Z5439,Z1789,Z1789⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6207 u82 82) u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3691,(R Z7266 u82 82),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3994,(R Z7592 u44 44),(R u65 Z68 65)⟩,⟨(R Z1153 u24 24),Z4848,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2040,Z5614,Z2040,Z2040⟩,⟨(R u127 Z3056 127),(R (R Z6774 u44 44) u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4174,(R (R Z7798 u44 44) u104 104),(R u15 Z314 15)⟩,⟨Z1363,(R Z4988 u76 76),Z1363,Z1363⟩,⟨(R u110 Z2327 110),(R Z5748 u124 124),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3267 63),(R (R Z7017 u44 44) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z530 15),Z4500,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1516,(R Z5131 u106 106),Z1516,Z1516⟩,⟨(R u49 Z2549 49),(R Z5858 u124 124),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3525,(R (R Z7180 u82 82) u83 83),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z752 79),Z4696,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u52 Z1824 52),(R Z5489 u106 106),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u63 Z2821 63),(R Z6431 u44 44),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3722,(R Z7297 u83 83),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4037,(R Z7653 u104 104),(R u20 Z158 20)⟩,⟨Z1248,Z4879,Z1248,Z1248⟩,⟨Z2109,Z5653,Z2109,Z2109⟩,⟨(R u127 Z3154 127),Z6828,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z375,Z4348,Z375,Z375⟩,⟨(R u20 Z1399 20),(R (R Z5014 u76 76) u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u110 (R u102 Z2394 102) 110),(R (R Z5772 u106 106) u124 124),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨Z3318,(R Z7056 u83 83),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z622 15),Z4536,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1629,Z5153,Z1629,Z1629⟩,⟨(R u52 (R u20 Z2656 20) 52),Z5907,(R u52 (R u20 Z2656 20) 52),(R u52 (R u20 Z2656 20) 52)⟩,⟨Z3595,(R Z7217 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z792 79),(R Z4722 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1885,Z5517,Z1885,Z1885⟩,⟨(R Z2883 u24 24),Z6599,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3765,(R (R Z7338 u44 44) u83 83),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R (R Z7382 u83 83) u104 104),(R u65 Z20 65)⟩,⟨(R u52 (R u20 Z980 20) 52),Z4754,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R u110 (R u102 Z1968 102) 110),(R Z5559 u106 106),(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,⟨Z2968,(R Z6732 u83 83),Z2968,Z2968⟩⟩,⟨⟨(R u65 Z232 65),(R Z4100 u76 76),(R (R Z7725 u44 44) u94 94),(R u65 Z232 65)⟩,⟨Z1293,(R Z4906 u76 76),Z1293,Z1293⟩,⟨(R Z2212 u44 44),(R Z5707 u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u110 Z3220 110),(R (R Z6901 u82 82) u83 83),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4416 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5047 u76 76),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2510 49),Z5824,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3418,(R (R Z7123 u44 44) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R Z695 u46 46),Z4632,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1737 u38 38),Z5187,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2732 113),Z6095,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3647,(R (R (R Z7243 u44 44) u82 82) u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3884,(R Z7468 u104 104),(R u1 Z38 1)⟩,⟨(R u86 Z1058 86),Z4816,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2019,Z5583,Z2019,Z2019⟩,⟨(R Z3013 u124 124),(R Z6756 u82 82),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u86 Z287 86),Z4140,Z7758,(R u86 Z287 86)⟩,⟨Z1317,(R (R Z4964 u76 76) u124 124),Z1317,Z1317⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z5734 u106 106),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3252 127),(R (R Z6925 u83 83) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4464 u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1495 u94 94),Z5105,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2536 113),(R (R Z5845 u106 106) u124 124),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3465,(R (R Z7153 u44 44) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z735 15),(R Z4664 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1799,Z5451,Z1799,Z1799⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6227 u82 82),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3697,(R (R Z7272 u82 82) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4004,(R Z7634 u94 94),(R u1 Z104 1)⟩,⟨(R Z1181 u83 83),Z4855,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2050,(R Z5634 u106 106),Z2050,Z2050⟩,⟨(R u127 Z3063 127),Z6785,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4182 u124 124),(R Z7810 u44 44),(R u79 Z331 79)⟩,⟨Z1371,(R Z4999 u76 76),Z1371,Z1371⟩,⟨(R u110 Z2331 110),(R Z5752 u124 124),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u63 Z3271 63),(R Z7040 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4508 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1526 u22 22),Z5137,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2573 113),Z5863,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3542,(R (R Z7187 u82 82) u83 83),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z760 15),(R Z4701 u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1831,(R Z5493 u106 106),Z1831,Z1831⟩,⟨(R u127 Z2834 127),(R Z6495 u94 94),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3737,(R Z7320 u83 83),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z174,(R Z4044 u124 124),(R Z7671 u104 104),Z174⟩,⟨Z1264,(R Z4884 u106 106),Z1264,Z1264⟩,⟨(R Z2130 u106 106),Z5660,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3166 127),(R Z6838 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4358,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u20 Z1403 20),(R (R Z5019 u76 76) u124 124),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5779,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3324,(R Z7062 u83 83),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z646 79),Z4544,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u88 Z1650 88),(R Z5165 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u52 (R u20 Z2662 20) 52),Z5959,(R u52 (R u20 Z2662 20) 52),(R u52 (R u20 Z2662 20) 52)⟩,⟨Z3613,(R Z7225 u82 82),Z3613,Z3613⟩⟩,⟨⟨Z811,(R Z4730 u124 124),Z811,Z811⟩,⟨(R Z1894 u38 38),Z5522,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2912,Z6625,Z2912,Z2912⟩,⟨Z3799,(R (R Z7345 u83 83) u94 94),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R (R Z7391 u44 44) u83 83),(R u65 Z24 65)⟩,⟨(R u52 (R u20 Z990 20) 52),Z4760,(R u52 (R u20 Z990 20) 52),(R u52 (R u20 Z990 20) 52)⟩,⟨Z1977,Z5565,Z1977,Z1977⟩,⟨Z2978,(R Z6741 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z239 65),(R Z4109 u76 76),(R Z7736 u44 44),(R u65 Z239 65)⟩,⟨Z1297,(R Z4913 u76 76),Z1297,Z1297⟩,⟨Z2224,Z5713,Z2224,Z2224⟩,⟨(R u63 Z3234 63),(R Z6907 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4424,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1455,(R (R Z5052 u76 76) u124 124),Z1455,Z1455⟩,⟨(R u49 Z2524 49),Z5831,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,(R Z7130 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u110 Z706 110),Z4640,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R Z1762 u106 106),Z5191,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2743 113),(R Z6151 u44 44),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3663,(R Z7249 u82 82),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3903,Z7568,(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4823,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2027 u104 104),(R Z5591 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z6762 u82 82),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u102 Z291 102),Z4151,(R Z7769 u104 104),(R u102 Z291 102)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z4971 u76 76),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2312,Z5738,Z2312,Z2312⟩,⟨(R u127 Z3257 127),(R Z6982 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4472,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1501,Z5112,Z1501,Z1501⟩,⟨Z2541,(R (R Z5850 u106 106) u124 124),Z2541,Z2541⟩,⟨Z3493,Z7162,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z743 79),(R Z4672 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1812,(R Z5466 u106 106),Z1812,Z1812⟩,⟨(R u102 (R u86 Z2795 86) 102),(R (R Z6267 u83 83) u104 104),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3706,(R Z7281 u82 82),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4018,(R Z7641 u94 94),(R u65 Z127 65)⟩,⟨(R u88 Z1218 88),Z4860,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2054 u38 38),Z5638,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u63 Z3126 63),Z6812,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4314,(R (R Z7825 u44 44) u104 104),(R u79 Z343 79)⟩,⟨Z1390,(R Z5004 u76 76),Z1390,Z1390⟩,⟨(R u110 (R u102 Z2376 102) 110),Z5764,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u127 Z3292 127),(R Z7044 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z586,Z4516,Z586,Z586⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5144,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u52 (R u49 Z2597 49) 52),Z5867,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,⟨Z3559,(R Z7194 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z764 15),Z4706,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1848,(R Z5501 u124 124),Z1848,Z1848⟩,⟨(R u127 Z2846 127),Z6547,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3756,(R (R Z7325 u83 83) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4052 u76 76),(R Z7681 u44 44),(R Z190 u84 84)⟩,⟨Z1274,(R Z4888 u106 106),Z1274,Z1274⟩,⟨Z2135,Z5669,Z2135,Z2135⟩,⟨Z3195,(R Z6843 u44 44),Z3195,Z3195⟩⟩,⟨⟨(R Z401 u104 104),Z4366,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1407,(R Z5032 u76 76),Z1407,Z1407⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5783,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3372,Z7081,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z657 79),(R Z4548 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5170 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u52 (R u20 Z2667 20) 52),Z5999,(R u52 (R u20 Z2667 20) 52),(R u52 (R u20 Z2667 20) 52)⟩,⟨Z3617,(R Z7229 u82 82),Z3617,Z3617⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4738 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1900 102),Z5532,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2940 113),Z6669,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3814,(R (R Z7352 u83 83) u94 94),Z3814,Z3814⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R Z7360 u83 83),(R u1 Z5 1)⟩,⟨(R u20 Z923 20),(R (R Z4744 u76 76) u106 106),(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1923,Z5541,Z1923,Z1923⟩,⟨(R u113 Z2953 113),Z6713,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4074 u76 76),(R (R Z7692 u44 44) u94 94),(R u1 Z195 1)⟩,⟨Z1286,(R Z4896 u124 124),Z1286,Z1286⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5692 u106 106),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R Z3203 u46 46),(R (R Z6864 u44 44) u104 104),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u1 Z415 1),Z4400,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1412 20),(R (R Z5038 u76 76) u106 106),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R Z2476 u44 44) u46 46),(R Z5788 u124 124),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3392,(R Z7107 u94 94),Z3392,Z3392⟩⟩,⟨⟨Z671,Z4570,Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5178,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6035 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3633,(R Z7236 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,Z7424,(R u65 Z30 65)⟩,⟨(R Z1044 u22 22),Z4767,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1993,Z5573,Z1993,Z1993⟩,⟨Z2988,(R (R Z6748 u82 82) u83 83),Z2988,Z2988⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4118 u76 76),(R Z7743 u44 44),(R (R Z270 u22 22) u38 38)⟩,⟨Z1302,(R Z4952 u76 76),Z1302,Z1302⟩,⟨Z2238,Z5727,Z2238,Z2238⟩,⟨(R u63 Z3241 63),(R Z6915 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z472,Z4448,Z472,Z472⟩,⟨Z1470,Z5092,Z1470,Z1470⟩,⟨(R u113 Z2529 113),Z5836,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3452,Z7143,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z726 15),(R Z4652 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1786,Z5428,Z1786,Z1786⟩,⟨(R Z2775 u22 22),(R Z6195 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3686,(R Z7256 u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3978,Z7589,(R u65 Z63 65)⟩,⟨Z1145,Z4835,Z1145,Z1145⟩,⟨Z2037,Z5609,Z2037,Z2037⟩,⟨(R u63 Z3025 63),(R Z6769 u83 83),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z305 15),Z4168,(R Z7781 u104 104),(R u15 Z305 15)⟩,⟨Z1341,(R Z4981 u76 76),Z1341,Z1341⟩,⟨(R Z2319 u46 46),Z5744,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3264,(R Z7004 u44 44),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z519 15),Z4494,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1510,(R Z5125 u124 124),Z1510,Z1510⟩,⟨(R u49 Z2546 49),(R Z5855 u124 124),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3521,(R (R Z7176 u82 82) u83 83),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z749 79),Z4690,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1818,(R Z5481 u106 106),Z1818,Z1818⟩,⟨(R u63 Z2814 63),(R Z6331 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3716,(R Z7294 u83 83),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4032,(R Z7647 u44 44),(R u20 Z149 20)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4866 u124 124),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2104,Z5647,Z2104,Z2104⟩,⟨(R u127 Z3151 127),Z6819,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z357,Z4340,Z357,Z357⟩,⟨(R u20 Z1396 20),(R (R Z5010 u76 76) u124 124),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u110 (R u102 Z2388 102) 110),(R Z5769 u106 106),(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u127 Z3300 127),(R Z7051 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4530,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1606,(R Z5150 u106 106),Z1606,Z1606⟩,⟨(R (R Z2645 u83 83) u116 116),Z5883,(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3578,(R Z7201 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z786 79),(R Z4716 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5508 u124 124),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2855,(R Z6583 u44 44),Z2855,Z2855⟩,⟨Z3762,(R Z7334 u83 83),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3848,(R (R Z7372 u44 44) u83 83),(R u1 Z15 1)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z4748 u76 76),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z5548,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨Z2961,Z6721,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z213 1),(R Z4092 u76 76),(R (R (R Z7713 u44 44) u94 94) u104 104),(R u1 Z213 1)⟩,⟨Z1290,(R Z4901 u124 124),Z1290,Z1290⟩,⟨Z2205,Z5704,Z2205,Z2205⟩,⟨Z3214,(R Z6885 u83 83),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z437 65),Z4410,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5043 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u110 Z2492 110),(R (R Z5821 u106 106) u124 124),(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨Z3397,Z7116,Z3397,Z3397⟩⟩,⟨⟨Z692,Z4586,Z692,Z692⟩,⟨(R Z1734 u38 38),Z5183,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2719 49),Z6071,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3642,(R (R Z7240 u82 82) u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z3881,(R Z7434 u94 94),Z35⟩,⟨(R u86 Z1052 86),(R Z4811 u124 124),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2003,(R Z5579 u124 124),Z2003,Z2003⟩,⟨Z2998,(R (R Z6753 u82 82) u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u86 Z281 86),Z4134,(R Z7753 u104 104),(R u86 Z281 86)⟩,⟨Z1306,(R (R Z4959 u76 76) u106 106),Z1306,Z1306⟩,⟨(R (R Z2289 u106 106) u124 124),Z5731,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u127 Z3249 127),(R (R Z6921 u83 83) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z484,Z4456,Z484,Z484⟩,⟨Z1492,(R Z5100 u124 124),Z1492,Z1492⟩,⟨(R u113 Z2533 113),(R Z5840 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,(R Z7147 u44 44),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z731 15),(R Z4661 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1796,Z5440,Z1796,Z1796⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6211 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3692,(R (R Z7267 u44 44) u82 82),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3998,(R Z7612 u104 104),(R u65 Z70 65)⟩,⟨(R Z1154 u24 24),Z4849,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2047,Z5628,Z2047,Z2047⟩,⟨(R u127 Z3057 127),(R Z6777 u83 83),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4176,(R Z7802 u104 104),(R u15 Z317 15)⟩,⟨Z1364,(R (R Z4989 u76 76) u124 124),Z1364,Z1364⟩,⟨(R u110 Z2328 110),Z5749,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3268 63),(R Z7029 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4502,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1519,Z5134,Z1519,Z1519⟩,⟨(R u49 Z2550 49),Z5859,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3536,(R (R (R Z7181 u82 82) u83 83) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z754 79),Z4697,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1825,(R Z5490 u106 106),Z1825,Z1825⟩,⟨(R u63 Z2823 63),Z6443,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3724,(R Z7299 u83 83),Z3724,Z3724⟩⟩⟩,⟨⟨⟨Z159,Z4038,Z7658,Z159⟩,⟨Z1259,Z4880,Z1259,Z1259⟩,⟨Z2121,Z5655,Z2121,Z2121⟩,⟨(R u127 Z3162 127),(R Z6829 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z376 u24 24),Z4350,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1400,(R Z5016 u76 76),Z1400,Z1400⟩,⟨(R u110 (R Z2397 u106 106) 110),(R Z5773 u106 106),(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨Z3320,(R (R Z7057 u83 83) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z631 15),Z4538,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1630 u24 24),Z5154,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u52 (R u20 Z2657 20) 52),Z5915,(R u52 (R u20 Z2657 20) 52),(R u52 (R u20 Z2657 20) 52)⟩,⟨Z3598,(R (R Z7220 u82 82) u104 104),Z3598,Z3598⟩⟩,⟨⟨(R u79 Z793 79),(R Z4724 u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1886,Z5518,Z1886,Z1886⟩,⟨(R u88 Z2889 88),Z6607,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3773,(R Z7341 u83 83),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R (R Z7383 u44 44) u83 83),(R u65 Z21 65)⟩,⟨(R u20 Z984 20),Z4756,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u102 Z1969 102),Z5562,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2971,(R Z6737 u94 94),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z233 65),(R Z4104 u76 76),(R (R Z7726 u44 44) u94 94),(R u65 Z233 65)⟩,⟨Z1294,(R Z4909 u76 76),Z1294,Z1294⟩,⟨(R Z2214 u44 44),Z5709,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3225 u94 94),(R Z6902 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u65 Z447 65),Z4418,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1447,(R Z5048 u76 76),Z1447,Z1447⟩,⟨(R u49 Z2511 49),Z5825,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3420,(R Z7127 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R Z696 u46 46),Z4634,(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u102 Z1750 102),(R Z5188 u124 124),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2733 113),Z6099,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3649,(R (R Z7246 u82 82) u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R Z7473 u104 104),(R u1 Z39 1)⟩,⟨(R u86 Z1059 86),Z4818,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2022,(R Z5584 u124 124),Z2022,Z2022⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z6757 u82 82) u104 104),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u102 Z288 102),Z4142,(R Z7761 u44 44),(R u102 Z288 102)⟩,⟨Z1318,(R Z4966 u76 76),Z1318,Z1318⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5735 u106 106),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3253 127),(R (R Z6927 u44 44) u83 83),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4466,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1496 u94 94),Z5107,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2537 113),(R Z5847 u106 106),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3467,(R Z7156 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4666 u106 106) u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1800,Z5454,Z1800,Z1800⟩,⟨(R u86 Z2792 86),(R Z6231 u82 82),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3701,(R (R (R Z7273 u44 44) u82 82) u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4006,(R Z7635 u94 94),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4856,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2051 u38 38),(R Z5635 u106 106),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R Z3068 u124 124),(R Z6786 u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4184 u124 124),(R Z7811 u44 44),(R u79 Z335 79)⟩,⟨Z1377,(R (R Z5000 u76 76) u124 124),Z1377,Z1377⟩,⟨Z2339,(R Z5761 u106 106),Z2339,Z2339⟩,⟨(R u63 Z3272 63),(R Z7041 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4510,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5138,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),(R Z5864 u124 124),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3543,(R Z7190 u82 82),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z761 15),(R Z4702 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u52 Z1834 52),Z5496,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u127 Z2837 127),(R Z6503 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3738,(R (R Z7321 u83 83) u94 94),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z180,Z4046,(R Z7672 u104 104),Z180⟩,⟨Z1265,(R Z4885 u106 106),Z1265,Z1265⟩,⟨(R Z2131 u106 106),(R Z5661 u124 124),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3175,Z6839,Z3175,Z3175⟩⟩,⟨⟨(R u88 Z385 88),Z4360,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1404,(R Z5020 u76 76),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5780,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3325,(R (R Z7063 u44 44) u83 83),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z647 79),(R Z4545 u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1655 u94 94),Z5167,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u52 Z2664 52),(R Z5963 u82 82),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3614,(R Z7226 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4732 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1896 u38 38),Z5529,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2920 49),Z6627,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3810,(R (R (R Z7346 u83 83) u94 94) u104 104),Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,Z7413,(R u65 Z25 65)⟩,⟨(R (R u20 Z991 20) u24 24),(R Z4761 u106 106),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z1978,(R Z5568 u106 106),Z1978,Z1978⟩,⟨Z2979,Z6742,Z2979,Z2979⟩⟩,⟨⟨Z244,(R Z4110 u76 76),Z7739,Z244⟩,⟨Z1298,(R Z4917 u76 76),Z1298,Z1298⟩,⟨Z2229,Z5714,Z2229,Z2229⟩,⟨(R u63 Z3235 63),(R Z6908 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z459,Z4426,Z459,Z459⟩,⟨Z1456,(R Z5053 u76 76),Z1456,Z1456⟩,⟨(R u113 Z2525 113),Z5832,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3436,Z7131,Z3436,Z3436⟩⟩,⟨⟨(R u110 Z710 110),(R Z4642 u124 124),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1765,(R Z5192 u124 124),Z1765,Z1765⟩,⟨(R u113 Z2744 113),Z6163,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3665,(R (R Z7250 u82 82) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3931,Z7577,(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4824 u124 124),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2028 u104 104),Z5595,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3018,(R Z6763 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4158,Z7770,(R u102 (R u86 Z292 86) 102)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4975 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2313,Z5739,Z2313,Z2313⟩,⟨(R u127 Z3259 127),(R (R Z6987 u44 44) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4482,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1503,(R Z5113 u124 124),Z1503,Z1503⟩,⟨(R u52 (R u49 Z2542 49) 52),(R Z5851 u106 106),(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,⟨Z3495,(R Z7165 u44 44),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z744 79),Z4676,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1813,Z5468,Z1813,Z1813⟩,⟨(R u86 Z2797 86),(R (R Z6276 u44 44) u83 83),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3707,(R Z7282 u82 82),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4020,(R Z7642 u94 94),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4861 u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2056 u38 38),Z5640,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u63 Z3127 63),(R Z6813 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4320,(R (R Z7826 u44 44) u104 104),(R u79 Z344 79)⟩,⟨(R Z1392 u83 83),(R (R Z5005 u76 76) u106 106),(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨(R u110 Z2377 110),Z5765,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3293 127),(R Z7045 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4522,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5145,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u52 (R u49 Z2598 49) 52),(R Z5869 u124 124),(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,⟨Z3561,(R (R Z7195 u82 82) u104 104),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z765 15),Z4708,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1853,Z5503,Z1853,Z1853⟩,⟨(R u127 Z2847 127),(R Z6551 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3758,(R Z7330 u83 83),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4062 u76 76),(R Z7688 u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨Z1280,Z4891,Z1280,Z1280⟩,⟨Z2144,Z5671,Z2144,Z2144⟩,⟨(R Z3198 u46 46),Z6847,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z406,Z4368,Z406,Z406⟩,⟨(R u20 Z1408 20),(R Z5033 u76 76),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5784 u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3373,Z7095,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z658 79),Z4550,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5174 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u52 Z2668 52),(R Z6011 u44 44),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3618,(R Z7230 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4739 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1901 102),(R Z5535 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2943 113),Z6671,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3816,(R Z7354 u83 83),Z3816,Z3816⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3831,(R Z7361 u83 83),(R u1 Z6 1)⟩,⟨Z934,(R Z4745 u76 76),Z934,Z934⟩,⟨(R u110 (R u102 Z1955 102) 110),Z5543,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u113 Z2955 113),(R Z6714 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4076 u76 76),(R Z7696 u94 94),(R u1 Z199 1)⟩,⟨Z1287,Z4898,Z1287,Z1287⟩,⟨(R (R Z2159 u44 44) u46 46),Z5694,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3208,Z6873,Z3208,Z3208⟩⟩,⟨⟨(R u1 Z424 1),Z4406,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1413,(R (R Z5039 u76 76) u106 106),Z1413,Z1413⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z5818 u106 106),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3393,Z7108,Z3393,Z3393⟩⟩,⟨⟨Z676,Z4574,Z676,Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5179,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2707 49),Z6043,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3635,(R Z7237 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,Z7426,(R u65 Z31 65)⟩,⟨(R Z1046 u22 22),(R Z4806 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1999,Z5574,Z1999,Z1999⟩,⟨Z2989,(R Z6749 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4120 u76 76),Z7747,(R (R Z271 u22 22) u38 38)⟩,⟨Z1303,(R Z4953 u76 76),Z1303,Z1303⟩,⟨Z2240,Z5728,Z2240,Z2240⟩,⟨(R u63 Z3242 63),(R Z6917 u83 83),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z474,Z4450,Z474,Z474⟩,⟨Z1471,(R Z5095 u106 106),Z1471,Z1471⟩,⟨(R u113 Z2530 113),(R Z5837 u124 124),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3455,Z7144,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z727 15),(R Z4656 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1787,(R Z5429 u124 124),Z1787,Z1787⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6199 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3689,(R (R Z7260 u44 44) u82 82),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3980,(R Z7590 u104 104),(R u65 Z65 65)⟩,⟨(R Z1150 u24 24),(R Z4836 u124 124),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2038,Z5612,Z2038,Z2038⟩,⟨(R u63 Z3036 63),(R Z6771 u83 83),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4170,Z7786,(R u15 Z308 15)⟩,⟨Z1343,(R Z4986 u76 76),Z1343,Z1343⟩,⟨Z2321,(R Z5745 u124 124),Z2321,Z2321⟩,⟨(R u63 Z3265 63),Z7010,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4496,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1512,Z5127,Z1512,Z1512⟩,⟨(R u49 Z2547 49),Z5856,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3522,(R (R (R Z7177 u82 82) u83 83) u94 94),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z750 79),Z4692,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1819,Z5485,Z1819,Z1819⟩,⟨(R u63 Z2815 63),Z6343,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3718,(R Z7295 u83 83),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4034,Z7650,(R u20 Z153 20)⟩,⟨Z1235,Z4867,Z1235,Z1235⟩,⟨Z2107,(R Z5648 u124 124),Z2107,Z2107⟩,⟨(R u127 Z3152 127),(R Z6824 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z366,(R Z4341 u106 106),Z366,Z366⟩,⟨Z1397,(R Z5011 u76 76),Z1397,Z1397⟩,⟨(R u110 (R u102 Z2389 102) 110),(R Z5770 u106 106),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R Z3316 u124 124),(R Z7052 u82 82),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z618,Z4532,Z618,Z618⟩,⟨(R Z1627 u24 24),Z5151,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u52 Z2652 52),Z5895,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3579,(R Z7215 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z787 79),Z4718,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5510,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2859,Z6595,Z2859,Z2859⟩,⟨Z3763,(R Z7335 u83 83),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R Z7375 u83 83),(R u1 Z18 1)⟩,⟨(R u20 Z978 20),(R (R Z4749 u76 76) u124 124),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u110 (R u102 Z1959 102) 110),(R Z5549 u124 124),(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,⟨Z2965,(R Z6726 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4096 u76 76) u106 106),(R (R Z7717 u94 94) u104 104),(R u65 Z221 65)⟩,⟨Z1291,Z4902,Z1291,Z1291⟩,⟨(R Z2210 u44 44),(R Z5705 u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u110 Z3215 110),(R Z6890 u94 94),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u65 Z440 65),Z4411,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5044 u76 76),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u110 Z2493 110),(R Z5822 u106 106),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3399,Z7117,Z3399,Z3399⟩⟩,⟨⟨(R Z693 u46 46),(R Z4624 u106 106),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1735 u38 38),Z5184,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2727 113),Z6079,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3644,(R (R (R Z7241 u82 82) u94 94) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3882,(R Z7446 u104 104),(R u1 Z36 1)⟩,⟨(R u86 Z1053 86),Z4813,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2015,Z5581,Z2015,Z2015⟩,⟨Z3009,(R Z6754 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4136,(R Z7754 u44 44),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1307,(R Z4962 u76 76),Z1307,Z1307⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5732 u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3250 127),(R Z6922 u83 83),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z491,Z4458,Z491,Z491⟩,⟨Z1493,Z5103,Z1493,Z1493⟩,⟨(R u113 Z2534 113),(R Z5843 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3462,Z7151,Z3462,Z3462⟩⟩,⟨⟨(R u15 Z732 15),(R Z4662 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1797,(R Z5441 u124 124),Z1797,Z1797⟩,⟨(R u86 Z2783 86),(R (R Z6215 u44 44) u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3694,(R Z7270 u82 82),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4000,(R Z7617 u104 104),(R Z87 u82 82)⟩,⟨(R u88 Z1158 88),Z4851,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2048,Z5629,Z2048,Z2048⟩,⟨(R u127 Z3061 127),(R Z6778 u83 83),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4178,(R Z7803 u44 44),(R u15 Z320 15)⟩,⟨Z1366,(R Z4990 u76 76),Z1366,Z1366⟩,⟨(R u110 Z2329 110),(R Z5750 u124 124),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3269 63),(R (R Z7037 u82 82) u83 83),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4504,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1521 u22 22),Z5135,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2551 49),(R Z5860 u124 124),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3539,(R (R (R Z7183 u44 44) u82 82) u83 83),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z757 79),Z4699,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u52 Z1828 52),(R Z5491 u106 106),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u63 Z2824 63),Z6462,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3733,(R Z7301 u83 83),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4039,Z7665,(R u20 Z160 20)⟩,⟨Z1260,(R Z4881 u124 124),Z1260,Z1260⟩,⟨Z2122,(R Z5656 u106 106),Z2122,Z2122⟩,⟨(R u127 Z3163 127),(R (R Z6832 u94 94) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4354,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1401,(R Z5017 u76 76),Z1401,Z1401⟩,⟨Z2401,Z5775,Z2401,Z2401⟩,⟨Z3321,(R Z7058 u83 83),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z634 15),Z4540,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1631 u24 24),(R Z5155 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u52 Z2658 52),Z5931,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3602,(R Z7221 u82 82),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z794 79),Z4726,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1892 u38 38),(R Z5519 u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u88 Z2900 88),(R Z6611 u44 44),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3774,(R Z7342 u83 83),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R Z7387 u83 83),(R u65 Z22 65)⟩,⟨(R u52 (R u20 Z985 20) 52),Z4757,(R u52 (R u20 Z985 20) 52),(R u52 (R u20 Z985 20) 52)⟩,⟨(R u110 (R u102 Z1970 102) 110),Z5563,(R u110 (R u102 Z1970 102) 110),(R u110 (R u102 Z1970 102) 110)⟩,⟨Z2976,Z6738,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z237 65),(R Z4106 u76 76),(R Z7734 u104 104),(R u65 Z237 65)⟩,⟨Z1295,(R Z4910 u76 76),Z1295,Z1295⟩,⟨Z2217,(R Z5710 u106 106),Z2217,Z2217⟩,⟨(R u63 Z3232 63),(R Z6905 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4420,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1452,(R (R Z5049 u76 76) u124 124),Z1452,Z1452⟩,⟨(R u49 Z2514 49),Z5828,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3432,Z7128,Z3432,Z3432⟩⟩,⟨⟨(R Z697 u46 46),Z4636,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R u102 Z1751 102),Z5189,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2738 113),Z6131,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3651,(R (R Z7247 u82 82) u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,Z7478,(R u1 Z40 1)⟩,⟨Z1075,(R Z4819 u106 106),Z1075,Z1075⟩,⟨(R Z2024 u104 104),Z5585,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6758 u82 82),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4146,(R Z7762 u44 44),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1324,(R Z4968 u76 76),Z1324,Z1324⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R Z5736 u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3254 127),(R Z6931 u83 83),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4468,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R Z1497 u94 94),(R Z5108 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2538 113),(R (R Z5848 u106 106) u124 124),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3488,(R Z7157 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4668 u106 106) u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1808,(R Z5457 u106 106),Z1808,Z1808⟩,⟨(R u102 Z2793 102),(R Z6243 u83 83),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3703,(R (R Z7277 u82 82) u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4008,(R (R Z7636 u94 94) u104 104),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4857 u124 124),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2052 u38 38),(R (R Z5636 u106 106) u124 124),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R Z3094 u44 44),Z6808,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z340 79),Z4186,(R (R Z7818 u44 44) u104 104),(R u79 Z340 79)⟩,⟨(R Z1388 u83 83),(R Z5001 u76 76),(R Z1388 u83 83),(R Z1388 u83 83)⟩,⟨Z2340,Z5762,Z2340,Z2340⟩,⟨(R u63 Z3273 63),(R (R Z7042 u82 82) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4512,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5140,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2593 u82 82) u116 116),Z5865,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3553,(R (R Z7191 u82 82) u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z762 15),(R Z4703 u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u52 Z1837 52),(R Z5497 u124 124),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u127 Z2840 127),Z6535,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3739,(R Z7322 u83 83),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4048,Z7677,(R (R Z188 u76 76) u84 84)⟩,⟨Z1267,(R Z4886 u106 106),Z1267,Z1267⟩,⟨(R Z2133 u106 106),Z5662,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3177,(R Z6841 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u88 Z391 88),(R Z4362 u124 124),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u20 Z1405 20),(R (R Z5029 u76 76) u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5781 u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3326,(R Z7066 u83 83),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z648 79),(R Z4546 u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1659,Z5168,Z1659,Z1659⟩,⟨(R u52 (R u20 Z2665 20) 52),Z5991,(R u52 (R u20 Z2665 20) 52),(R u52 (R u20 Z2665 20) 52)⟩,⟨Z3615,(R (R Z7227 u82 82) u94 94),Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4733 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,(R Z5530 u124 124),Z1897,Z1897⟩,⟨(R u49 Z2921 49),(R Z6655 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3811,(R (R (R Z7348 u44 44) u83 83) u94 94),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,Z7417,(R u65 Z26 65)⟩,⟨Z1023,Z4764,Z1023,Z1023⟩,⟨Z1980,(R Z5569 u106 106),Z1980,Z1980⟩,⟨Z2981,(R Z6743 u44 44),Z2981,Z2981⟩⟩,⟨⟨Z247,(R Z4111 u76 76),Z7740,Z247⟩,⟨Z1299,(R Z4918 u76 76),Z1299,Z1299⟩,⟨Z2230,(R Z5715 u124 124),Z2230,Z2230⟩,⟨(R u63 Z3237 63),(R Z6909 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z463,Z4428,Z463,Z463⟩,⟨Z1464,(R (R Z5054 u76 76) u124 124),Z1464,Z1464⟩,⟨(R u113 Z2526 113),(R Z5833 u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3437,(R Z7132 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u110 Z712 110),(R Z4644 u124 124),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1770,Z5418,Z1770,Z1770⟩,⟨(R u113 Z2745 113),Z6167,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3666,(R Z7251 u82 82),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3946 u106 106),(R Z7578 u94 94),(R u1 Z44 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4825,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2029,(R Z5596 u124 124),Z2029,Z2029⟩,⟨(R u63 Z3019 63),(R Z6764 u83 83),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4160,Z7775,(R u102 (R u86 Z293 86) 102)⟩,⟨(R Z1337 u94 94),(R Z4976 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2316 u46 46),Z5740,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u127 Z3260 127),(R Z6991 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z512,Z4484,Z512,Z512⟩,⟨Z1504,Z5114,Z1504,Z1504⟩,⟨(R u52 (R u49 Z2543 49) 52),(R (R Z5852 u106 106) u124 124),(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,⟨Z3496,(R Z7166 u44 44),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z745 79),Z4680,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1814,Z5469,Z1814,Z1814⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6301,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3708,(R (R Z7285 u44 44) u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),(R Z4022 u106 106),Z7643,(R Z139 u83 83)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4863,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2083,Z5643,Z2083,Z2083⟩,⟨(R u63 Z3128 63),Z6816,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4322,(R Z7836 u44 44),(R u79 Z346 79)⟩,⟨(R Z1393 u83 83),(R Z5007 u76 76),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u110 Z2378 110),(R Z5766 u124 124),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3294 127),(R (R Z7046 u82 82) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4524,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5146 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),Z5870,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3572,(R Z7196 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z766 15),Z4710,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1859,(R Z5504 u124 124),Z1859,Z1859⟩,⟨(R u127 Z2849 127),Z6563,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3759,(R Z7331 u83 83),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4064 u76 76),(R Z7689 u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨Z1282,(R Z4892 u124 124),Z1282,Z1282⟩,⟨Z2145,(R Z5689 u106 106),Z2145,Z2145⟩,⟨Z3199,(R Z6849 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z408 1),Z4374,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1409 20),(R (R Z5034 u76 76) u124 124),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5785,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3375,(R Z7096 u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z659 79),Z4552,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5175 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,Z6023,Z2700,Z2700⟩,⟨Z3619,(R (R Z7231 u82 82) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4740 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1905 102),Z5538,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2946 113),(R Z6683 u44 44),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3817,(R (R Z7355 u83 83) u104 104),Z3817,Z3817⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3832,(R (R Z7365 u44 44) u83 83),(R u1 Z7 1)⟩,⟨(R u20 Z972 20),(R Z4746 u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u102 Z1956 102),(R Z5544 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2956 113),(R Z6715 u83 83),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4078 u76 76),(R (R Z7700 u44 44) u94 94),(R u1 Z200 1)⟩,⟨Z1288,(R Z4899 u124 124),Z1288,Z1288⟩,⟨(R (R Z2162 u44 44) u46 46),Z5698,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u110 Z3209 110),(R Z6877 u44 44),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u1 Z426 1),Z4408,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 Z1414 20),(R (R (R Z5040 u76 76) u106 106) u124 124),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R Z2478 u46 46),(R Z5819 u106 106),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3394,(R Z7111 u104 104),Z3394,Z3394⟩⟩,⟨⟨Z679,Z4578,Z679,Z679⟩,⟨Z1712,Z5180,Z1712,Z1712⟩,⟨(R u49 Z2712 49),Z6063,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3639,(R (R Z7238 u82 82) u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R Z7427 u104 104),(R u65 Z32 65)⟩,⟨(R Z1048 u22 22),Z4809,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2001,(R Z5575 u124 124),Z2001,Z2001⟩,⟨Z2990,(R Z6751 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4130,(R Z7748 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨Z1304,(R Z4954 u76 76),Z1304,Z1304⟩,⟨Z2241,Z5729,Z2241,Z2241⟩,⟨(R u63 Z3247 63),(R Z6919 u83 83),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z475,Z4452,Z475,Z475⟩,⟨Z1490,Z5098,Z1490,Z1490⟩,⟨(R u113 Z2531 113),(R Z5838 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,(R Z7145 u104 104),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z728 15),(R Z4658 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1788,Z5431,Z1788,Z1788⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6203 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3690,(R (R Z7265 u82 82) u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3992,Z7591,(R u65 Z66 65)⟩,⟨(R Z1151 u24 24),Z4838,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2039,Z5613,Z2039,Z2039⟩,⟨(R u63 Z3037 63),(R (R Z6772 u83 83) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4172,(R Z7797 u104 104),(R u15 Z309 15)⟩,⟨Z1357,(R Z4987 u76 76),Z1357,Z1357⟩,⟨(R u110 Z2326 110),Z5747,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3266 63),(R Z7011 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4498,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1513,Z5128,Z1513,Z1513⟩,⟨(R u49 Z2548 49),Z5857,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3524,(R (R Z7178 u82 82) u83 83),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z751 79),Z4694,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u52 Z1821 52),(R Z5488 u106 106),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u63 Z2820 63),Z6411,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3719,(R (R Z7296 u83 83) u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4036,Z7651,(R u20 Z155 20)⟩,⟨Z1236,Z4878,Z1236,Z1236⟩,⟨Z2108,(R Z5650 u124 124),Z2108,Z2108⟩,⟨(R u127 Z3153 127),Z6827,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4344 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1398,(R Z5013 u76 76),Z1398,Z1398⟩,⟨(R u110 Z2390 110),(R Z5771 u106 106),(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3317,(R Z7055 u83 83),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z621 15),Z4534,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1628 u24 24),Z5152,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u52 Z2655 52),Z5903,(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3589,(R (R Z7216 u82 82) u94 94),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z788 79),Z4720,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,(R Z5514 u106 106),Z1871,Z1871⟩,⟨(R u52 Z2871 52),Z6597,(R u52 Z2871 52),(R u52 Z2871 52)⟩,⟨Z3764,(R (R Z7336 u83 83) u104 104),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R (R (R Z7378 u44 44) u83 83) u104 104),(R u65 Z19 65)⟩,⟨(R u52 (R u20 Z979 20) 52),(R Z4750 u76 76),(R u52 (R u20 Z979 20) 52),(R u52 (R u20 Z979 20) 52)⟩,⟨(R u110 (R u102 Z1967 102) 110),Z5550,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨Z2966,(R Z6731 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z227 65),(R Z4098 u76 76),(R Z7722 u94 94),(R u65 Z227 65)⟩,⟨Z1292,(R Z4903 u124 124),Z1292,Z1292⟩,⟨(R Z2211 u44 44),Z5706,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u110 Z3217 110),Z6891,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4414 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R Z5045 u76 76) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R Z2505 u104 104),Z5823,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3417,(R (R Z7121 u94 94) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z694 u46 46),Z4628,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1736,(R Z5185 u124 124),Z1736,Z1736⟩,⟨(R u113 Z2731 113),(R Z6083 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3645,(R (R Z7242 u82 82) u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3883,(R Z7448 u44 44),(R u1 Z37 1)⟩,⟨(R u86 Z1057 86),Z4815,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2016,(R Z5582 u124 124),Z2016,Z2016⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6755 u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u86 Z285 86),Z4138,Z7757,(R u86 Z285 86)⟩,⟨Z1308,(R Z4963 u76 76),Z1308,Z1308⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z5733 u106 106),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3251 127),(R Z6924 u83 83),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z502,Z4460,Z502,Z502⟩,⟨(R Z1494 u94 94),Z5104,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2535 113),(R Z5844 u106 106),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3463,(R Z7152 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z734 15),(R Z4663 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1798,Z5443,Z1798,Z1798⟩,⟨(R u86 Z2788 86),(R (R Z6216 u44 44) u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3696,(R Z7271 u82 82),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z88,Z4002,(R Z7633 u94 94),Z88⟩,⟨(R u88 Z1159 88),(R Z4852 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2049,(R Z5632 u106 106),Z2049,Z2049⟩,⟨(R u127 Z3062 127),Z6783,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4180,Z7807,(R u79 Z328 79)⟩,⟨Z1370,(R Z4991 u76 76),Z1370,Z1370⟩,⟨(R u110 Z2330 110),Z5751,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3270 63),(R Z7038 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4506 u124 124),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1522 u22 22),(R Z5136 u124 124),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2572 113),Z5861,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3540,(R (R Z7186 u82 82) u83 83),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z759 15),Z4700,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u52 Z1830 52),(R (R Z5492 u106 106) u124 124),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u63 Z2826 63),(R Z6467 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3735,(R Z7305 u83 83),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4042 u124 124),(R (R Z7668 u44 44) u104 104),(R u20 Z161 20)⟩,⟨Z1262,Z4882,Z1262,Z1262⟩,⟨Z2125,Z5659,Z2125,Z2125⟩,⟨(R u127 Z3164 127),(R (R Z6834 u44 44) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4356,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u20 Z1402 20),(R Z5018 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5776,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3323,(R (R Z7061 u83 83) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z645 79),Z4542,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u88 Z1649 88),Z5156,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u52 Z2661 52),Z5955,(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3603,(R (R Z7222 u44 44) u82 82),Z3603,Z3603⟩⟩,⟨⟨(R Z810 u76 76),Z4728,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1893 u38 38),Z5521,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6623,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3794,(R (R Z7343 u83 83) u94 94),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R (R Z7390 u44 44) u83 83),(R u65 Z23 65)⟩,⟨(R u52 (R u20 Z986 20) 52),Z4758,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5564 u124 124),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2977,Z6740,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z238 65),(R Z4108 u76 76),Z7735,(R u65 Z238 65)⟩,⟨Z1296,(R Z4911 u76 76),Z1296,Z1296⟩,⟨Z2223,Z5712,Z2223,Z2223⟩,⟨(R u63 Z3233 63),(R (R Z6906 u82 82) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4422,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1454,(R Z5051 u76 76),Z1454,Z1454⟩,⟨(R u49 Z2518 49),(R Z5830 u124 124),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3433,Z7129,Z3433,Z3433⟩⟩,⟨⟨(R u110 Z704 110),Z4638,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1754,(R Z5190 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2739 113),Z6139,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3661,(R Z7248 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3895,(R Z7567 u94 94),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4822,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2025 u104 104),(R Z5586 u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3016 u106 106),(R (R Z6759 u44 44) u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u86 Z290 86),Z4148,Z7768,(R u86 Z290 86)⟩,⟨Z1330,(R Z4969 u76 76),Z1330,Z1330⟩,⟨Z2295,(R Z5737 u106 106),Z2295,Z2295⟩,⟨(R u127 Z3256 127),(R Z6960 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4470,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1499,Z5111,Z1499,Z1499⟩,⟨(R u113 Z2540 113),(R Z5849 u106 106),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,(R Z7158 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z742 79),(R Z4670 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1809,Z5465,Z1809,Z1809⟩,⟨(R u86 Z2794 86),(R Z6246 u83 83),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3704,(R (R Z7278 u44 44) u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4010,(R (R Z7638 u44 44) u94 94),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4858,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2053 u38 38),(R Z5637 u106 106),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3124,Z6810,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z341 79),Z4188,(R Z7822 u104 104),(R u79 Z341 79)⟩,⟨(R Z1389 u83 83),(R Z5002 u76 76),(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨Z2347,Z5763,Z2347,Z2347⟩,⟨(R u63 Z3274 63),(R Z7043 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4514,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5141 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,(R Z5866 u124 124),Z2594,Z2594⟩,⟨Z3557,(R Z7192 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z763 15),(R Z4704 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1846,Z5499,Z1846,Z1846⟩,⟨(R u127 Z2841 127),Z6539,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3741,(R Z7324 u83 83),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4050 u76 76),(R Z7680 u44 44),(R Z189 u76 76)⟩,⟨Z1268,(R (R Z4887 u106 106) u124 124),Z1268,Z1268⟩,⟨(R Z2134 u106 106),Z5668,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3192,Z6842,Z3192,Z3192⟩⟩,⟨⟨(R u88 Z396 88),(R Z4364 u124 124),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1406,(R Z5031 u76 76),Z1406,Z1406⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5782,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3327,(R Z7067 u83 83),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z656 79),(R Z4547 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5169,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u52 (R u20 Z2666 20) 52),Z5995,(R u52 (R u20 Z2666 20) 52),(R u52 (R u20 Z2666 20) 52)⟩,⟨Z3616,(R Z7228 u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4737 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1899 102),Z5531,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2932 49),Z6667,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3813,(R (R Z7351 u83 83) u94 94),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,Z7422,(R u65 Z27 65)⟩,⟨Z1037,Z4765,Z1037,Z1037⟩,⟨Z1983,(R (R Z5570 u106 106) u124 124),Z1983,Z1983⟩,⟨Z2984,Z6746,Z2984,Z2984⟩⟩,⟨⟨Z249,(R Z4112 u76 76),(R Z7741 u104 104),Z249⟩,⟨Z1300,(R (R Z4919 u76 76) u124 124),Z1300,Z1300⟩,⟨Z2236,Z5716,Z2236,Z2236⟩,⟨(R u63 Z3238 63),(R (R Z6910 u82 82) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z470,Z4440,Z470,Z470⟩,⟨Z1465,(R Z5055 u76 76),Z1465,Z1465⟩,⟨(R u113 Z2527 113),Z5834,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3439,Z7136,Z3439,Z3439⟩⟩,⟨⟨(R u110 Z715 110),Z4646,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1771,Z5421,Z1771,Z1771⟩,⟨Z2750,(R (R Z6170 u82 82) u83 83),Z2750,Z2750⟩,⟨Z3668,(R (R Z7252 u44 44) u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3970,(R (R Z7583 u44 44) u94 94),(R u1 Z45 1)⟩,⟨Z1129,Z4828,Z1129,Z1129⟩,⟨Z2035,Z5598,Z2035,Z2035⟩,⟨(R u63 Z3023 63),(R Z6767 u83 83),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z300,(R Z4162 u106 106),(R Z7776 u104 104),Z300⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z4977 u76 76) u124 124),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2317 u46 46),(R Z5741 u124 124),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3261 127),(R Z6994 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4488 u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1506,(R Z5120 u106 106),Z1506,Z1506⟩,⟨(R u52 (R u49 Z2544 49) 52),Z5853,(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,⟨Z3510,(R (R Z7173 u82 82) u83 83),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z747 79),Z4684,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1815,Z5470,Z1815,Z1815⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6302,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3710,(R (R Z7286 u44 44) u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z141,(R Z4024 u106 106),(R Z7645 u104 104),Z141⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4864,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2084,Z5644,Z2084,Z2084⟩,⟨(R u63 Z3138 63),Z6817,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z349,Z4326,Z349,Z349⟩,⟨Z1394,(R Z5008 u76 76),Z1394,Z1394⟩,⟨(R u110 (R u102 Z2382 102) 110),Z5767,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u127 Z3298 127),(R Z7047 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4526 u106 106),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5147,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),(R Z5871 u124 124),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3575,(R (R Z7197 u44 44) u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z767 15),Z4712,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5506 u124 124),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u127 Z2850 127),Z6567,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3760,(R (R Z7332 u83 83) u94 94),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4068 u76 76),(R (R Z7690 u94 94) u104 104),(R (R Z193 u76 76) u84 84)⟩,⟨Z1283,Z4893,Z1283,Z1283⟩,⟨Z2146,(R Z5690 u106 106),Z2146,Z2146⟩,⟨(R Z3200 u46 46),(R Z6856 u104 104),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u1 Z411 1),Z4378,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1410,(R Z5035 u76 76),Z1410,Z1410⟩,⟨Z2454,(R Z5786 u124 124),Z2454,Z2454⟩,⟨Z3378,(R Z7102 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z660 79),Z4558,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5176 u106 106) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2701 49),Z6027,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3620,(R Z7232 u82 82),Z3620,Z3620⟩⟩,⟨⟨(R Z889 u22 22),(R Z4741 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u102 Z1906 102),Z5539,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2947 113),(R Z6687 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3823,(R Z7356 u83 83),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29597 ok29597)
