import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s27233 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138549404860440) (lf 57349) (lf 57349)) (node (lf 131954281660560) (lf 8855337961075482624028) (lf 131954281660560) (lf 131954281660560)) (node (lf 120410953375891) (lf 108864469827654) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955257345633878072) (lf 891806191956049962) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 13758603397) (lf 1135017070347386952) (lf 13758603397) (lf 13758603397)) (node (lf 94905178124558541550665754) (lf 7600959380553625829434) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072694859) (lf 108858899480584) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105591) (lf 891820485607211076) (lf 2105591) (lf 2105591))) (node (node (lf 6107144219) (lf 7379562399781945344016) (lf 6107144219) (lf 6107144219)) (node (lf 17248559289) (lf 8043708269816829296716) (lf 17248559289) (lf 17248559289)) (node (lf 1990819) (lf 882808890990297148) (lf 1990819) (lf 1990819)) (lf 3359023)) (node (node (lf 12953329821) (lf 864793387331960856) (lf 12953329821) (lf 12953329821)) (node (lf 14497161412) (lf 122609103700042) (lf 14497161412) (lf 14497161412)) (node (lf 16040911055) (lf 909830483788398628) (lf 16040911055) (lf 16040911055)) (lf 3211625))) (node (node (node (lf 1597579) (lf 900827139535339566) (lf 1597579) (lf 1597579)) (node (lf 7852204083) (lf 8855419025868775440412) (lf 7852204083) (lf 7852204083)) (node (lf 64327672045637) (lf 97866467393544) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615675) (lf 7969876243231931924530) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956871) (lf 136352529055828) (lf 9731956871) (lf 9731956871)) (node (lf 1548349) (lf 9298059838636526469184) (lf 1548349) (lf 1548349)) (node (lf 8389369947) (lf 115458653700132) (lf 8389369947) (lf 8389369947)) (node (lf 8658067569) (lf 990902975944425546) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478164998020239958042) (lf 9298059812248247402512) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 112713432342661) (lf 963883575726997582) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449944167) (lf 108861584146502) (lf 7449944167) (lf 7449944167)) (lf 3473723)) (node (node (lf 12282355879) (lf 981894675969933336) (lf 12282355879) (lf 12282355879)) (node (lf 8634058123378647646346) (lf 105015708942372) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846332147) (lf 108858631045156) (lf 16846332147) (lf 16846332147)) (lf 3539321))) (node (node (node (lf 4764917767) (lf 864793393975787578) (lf 4764917767) (lf 4764917767)) (node (lf 101717107957927) (lf 981880382318870574) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 6979616776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732019261) (lf 7969885253729721565240) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10403094675) (lf 927820693310210064) (lf 10403094675) (lf 10403094675)) (node (lf 499741) (lf 8855401031261475225664) (lf 499741) (lf 499741)) (node (lf 121510733389981) (lf 801734202092830762) (lf 121510733389981) (lf 121510733389981)) (lf 3162371)) (node (node (lf 8117414157133615939732) (lf 1116971880478834704) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 127008023109831) (lf 1117024657037197396) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757368004680) (lf 120956212052060) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342661)) (node (node (lf 1053944578863022218) (lf 117653516222488) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120960038027460) (lf 860285396771553322) (lf 120960038027460) (lf 120960038027460)) (node (lf 139104933028083) (lf 765703203366191142) (lf 139104933028083) (lf 139104933028083)) (lf 89619861536784))) (node (node (node (lf 5033385995) (lf 963875884313002048) (lf 5033385995) (lf 5033385995)) (node (lf 8120639543) (lf 7600977392753112088630) (lf 8120639543) (lf 8120639543)) (node (lf 8120901717) (lf 101162049536008) (lf 8120901717) (lf 8120901717)) (node (lf 141304224719037) (lf 882808888037507132) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3691192343) (lf 7379481334988652527632) (lf 3691192343) (lf 3691192343)) (node (lf 516143) (lf 9298086864632337252424) (lf 516143) (lf 516143)) (node (lf 942183) (lf 945853788215459890) (lf 942183) (lf 942183)) (lf 3391773)) (node (node (lf 1237135) (lf 963856087935844376) (lf 1237135) (lf 1237135)) (node (lf 5973286981) (lf 12818645000) (lf 5973286981) (lf 5973286981)) (node (lf 7584194661) (lf 990885382684229668) (lf 7584194661) (lf 7584194661)) (lf 3391835)) (node (node (lf 11745452199) (lf 7527091322972686172188) (lf 11745452199) (lf 11745452199)) (node (lf 925775) (lf 1004421476508172344) (lf 925775) (lf 925775)) (node (lf 16712130775) (lf 828755797172748330) (lf 16712130775) (lf 16712130775)) (lf 1116982327450206224)))) (node (node (node (node (lf 90119) (lf 900809546141335580) (lf 90119) (lf 90119)) (node (lf 32439284424723) (lf 918820091528314908) (lf 32439284424723) (lf 32439284424723)) (node (lf 1089988771729391762) (lf 990907379560972370) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 141303956283609) (lf 972870985248866346) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 112160656195722) (lf 1117004868713644108) (lf 112160656195722) (lf 112160656195722)) (node (lf 138001394393267) (lf 918836584202731578) (lf 138001394393267) (lf 138001394393267)) (node (lf 12765696388745191374874) (lf 120953259130888) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2056439) (lf 972885278900027460) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 7896071233846752313360) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 963882476215369804) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 972880883537870908) (lf 7852597349) (lf 7852597349)) (lf 3506479)) (node (node (lf 319523) (lf 900825483422728216) (lf 319523) (lf 319523)) (node (lf 99740291179273090748661770) (lf 122610043224152) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 103361072824356) (lf 1974385) (lf 1974385)) (lf 3342697))) (node (node (node (lf 1089541) (lf 981880387217866798) (lf 1089541) (lf 1089541)) (node (lf 4094107685) (lf 864786791604420654) (lf 4094107685) (lf 4094107685)) (node (lf 65426781003847) (lf 115458653700104) (lf 65426781003847) (lf 65426781003847)) (node (lf 8255135803) (lf 7969840217733447778360) (lf 8255135803) (lf 8255135803))) (node (node (lf 11745222791) (lf 1135026963804553306) (lf 11745222791) (lf 11745222791)) (node (lf 499771) (lf 9150503900445091135552) (lf 499771) (lf 499771)) (node (lf 68725718605901) (lf 9932996644) (lf 68725718605901) (lf 68725718605901)) (node (lf 1056889) (lf 990910672525819992) (lf 1056889) (lf 1056889))) (node (node (lf 10537361557) (lf 8043699229632225706000) (lf 10537361557) (lf 10537361557)) (node (lf 1026932878448541828) (lf 9150548944137946316878) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927751) (lf 111060607369290) (lf 7449927751) (lf 7449927751)) (lf 3375425)) (node (node (lf 15503646887) (lf 927853678659469336) (lf 15503646887) (lf 15503646887)) (node (lf 6241755211) (lf 111063492804644) (lf 6241755211) (lf 6241755211)) (node (lf 16577880243) (lf 111057922768932) (lf 16577880243) (lf 16577880243)) (lf 3391869))) (node (node (node (lf 11208417415) (lf 927843788759089210) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669463) (lf 9150666020136072118318) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 846767993437601800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329235005) (lf 7969939296925250109496) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161207443) (lf 1080943082922508304) (lf 14161207443) (lf 14161207443)) (node (lf 106115557187741) (lf 9298239982621621616704) (lf 106115557187741) (lf 106115557187741)) (node (lf 121510666272924) (lf 891806194640404522) (lf 121510666272924) (lf 121510666272924)) (lf 3326211)) (node (node (lf 221207) (lf 9150548910053085855760) (lf 221207) (lf 221207)) (node (lf 8486430125394151096454) (lf 9298239996915272777818) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 134150351650924) (lf 7315742795) (lf 7315742795)) (lf 3293511)) (node (node (lf 7315365931) (lf 138546787287064) (lf 7315365931) (lf 7315365931)) (node (lf 131405532717255) (lf 990896932791222314) (lf 131405532717255) (lf 131405532717255)) (node (lf 138555110105330) (lf 7231970444888118886438) (lf 138555110105330) (lf 138555110105330)) (lf 837759150552727568))) (node (node (node (lf 1400971) (lf 1116998271643877440) (lf 1400971) (lf 1400971)) (node (lf 4362543129) (lf 927841584434233398) (lf 4362543129) (lf 4362543129)) (node (lf 8120901705) (lf 103361072824328) (lf 8120901705) (lf 8120901705)) (node (lf 1153060609606975676) (lf 909830486070214716) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14429642899) (lf 7084369458605781860368) (lf 14429642899) (lf 14429642899)) (node (lf 1564847) (lf 1117002666804412488) (lf 1564847) (lf 1564847)) (node (lf 1925349) (lf 97866467868722) (lf 1925349) (lf 1925349)) (lf 3359007)) (node (node (lf 8191210140627507527822) (lf 918829986595848216) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 48933166948361) (lf 14966489124) (lf 48933166948361) (lf 48933166948361)) (node (lf 8389501005) (lf 972875381952888868) (lf 8389501005) (lf 8389501005)) (lf 3375457)) (node (node (lf 16040452263) (lf 8855274910680699322396) (lf 16040452263) (lf 16040452263)) (node (lf 925773) (lf 882810542942093372) (lf 925773) (lf 925773)) (node (lf 16577781975) (lf 7748479281151949111338) (lf 16577781975) (lf 16577781975)) (lf 95668450738200)))) (node (node (node (node (lf 1204357) (lf 1080953531236483100) (lf 1204357) (lf 1204357)) (node (lf 133603213598867) (lf 9150503880653881835548) (lf 133603213598867) (lf 133603213598867)) (node (lf 48933972369477) (lf 122610311331932) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153058410315284696) (lf 6936804531906789441586) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3154255887) (lf 113260637093966) (lf 3154255887) (lf 3154255887)) (node (lf 102816351084699) (lf 1135009369000935482) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675210) (lf 91269397528612) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023663) (lf 1098986069003403332) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 9298023783451228373008) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 1135019264605585484) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1098981673104474172) (lf 7315693637) (lf 7315693637)) (lf 3506485)) (node (node (lf 1400995) (lf 963875879145439256) (lf 1400995) (lf 1400995)) (node (lf 113813212455051) (lf 12819005548) (lf 113813212455051) (lf 113813212455051)) (node (lf 17181843694) (lf 909834881834975268) (lf 17181843694) (lf 17181843694)) (lf 3285391))) (node (node (node (lf 1220741) (lf 837769597188259894) (lf 1220741) (lf 1220741)) (node (lf 11363716799950966112292) (lf 8855337970971087274030) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 119311441748167) (lf 9932996616) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980598971) (lf 9002857885863061717048) (lf 16980598971) (lf 16980598971))) (node (node (lf 1187857) (lf 1135043456478969976) (lf 1187857) (lf 1187857)) (node (lf 8389107771) (lf 8855365002464456196160) (lf 8389107771) (lf 8389107771)) (node (lf 6241820701) (lf 828753600833847334) (lf 6241820701) (lf 6241820701)) (node (lf 1056833) (lf 1098999263142936668) (lf 1056833) (lf 1056833))) (node (node (lf 10805813397) (lf 927820693713305616) (lf 10805813397) (lf 10805813397)) (node (lf 56630687883271) (lf 9150666037728258162766) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040911015) (lf 115458653880402) (lf 16040911015) (lf 16040911015)) (lf 3506497)) (node (node (lf 1507494) (lf 1080976068271767576) (lf 1507494) (lf 1507494)) (node (lf 59929625469003) (lf 122610311200804) (lf 59929625469003) (lf 59929625469003)) (node (lf 9224480056519836713138) (lf 118754504278052) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3539325))) (node (node (node (lf 40133852274697) (lf 1080966176089964602) (lf 40133852274697) (lf 40133852274697)) (node (lf 7010591510958326464662) (lf 864791189650931766) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 882798990016725000) (lf 66526426882133) (lf 66526426882133)) (node (lf 114852675792889672658288700) (lf 9002983986652628320312) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7748434236364146507923) (lf 7379400270195359711248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565801365660) (lf 8043699260418551283784) (lf 105565801365660) (lf 105565801365660)) (node (lf 1827035) (lf 990885386442735658) (lf 1827035) (lf 1827035)) (lf 3293449)) (node (node (lf 10551816850932691550222) (lf 9298140877041540218896) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 4899528773) (lf 14966489096) (lf 4899528773) (lf 4899528773)) (node (lf 16040943819) (lf 91266444738596) (lf 16040943819) (lf 16040943819)) (lf 3244363)) (node (node (lf 164933992415268) (lf 1080983764853276696) (lf 164933992415268) (lf 164933992415268)) (node (lf 1071978770998051014) (lf 1098983323848310826) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2023543) (lf 9002956955159259398182) (lf 2023543) (lf 2023543)) (lf 900827137522073616))) (node (node (node (lf 11476885643) (lf 109962102210632) (lf 11476885643) (lf 11476885643)) (node (lf 12953526455) (lf 1080963973643927606) (lf 12953526455) (lf 12953526455)) (node (lf 14564376776) (lf 909834881834975240) (lf 14564376776) (lf 14564376776)) (node (lf 1153060609204125884) (lf 9002983988851651575868) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 963870385950048390) (lf 7896026197850478526480) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 96718788228421268288241696) (lf 9298122893429356281928) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 891813891221798968) (lf 1925351) (lf 1925351)) (lf 3522847)) (node (node (lf 270365) (lf 900819985864507416) (lf 270365) (lf 270365)) (node (lf 7047028745) (lf 122606956216362) (lf 7047028745) (lf 7047028745)) (node (lf 7584210991) (lf 846777889042399268) (lf 7584210991) (lf 7584210991)) (lf 3514795)) (node (node (lf 8781505959233624260750) (lf 864776895999770652) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 598033) (lf 105015977771068) (lf 598033) (lf 598033)) (node (lf 2039929) (lf 846770195682263082) (lf 2039929) (lf 2039929)) (lf 112161125400600)))) (node (node (node (node (lf 1204359) (lf 837765199141748782) (lf 1204359) (lf 1204359)) (node (lf 1089973376418857106) (lf 963856087936303132) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135158341) (lf 134155384815720) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410315055288) (lf 8117414167024857743410) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3154239495) (lf 119852807913507) (lf 3154239495) (lf 3154239495)) (node (lf 9224227824150620029098) (lf 900825484228100160) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956382669815962) (lf 103364025614372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958079) (lf 108858899759174) (lf 1958079) (lf 1958079))) (node (node (lf 8043618171440365453450) (lf 7896107262643771342864) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 97926681079912863791333380) (lf 9150566957436944203852) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 990899680093896772) (lf 6778560549) (lf 6778560549)) (lf 3522871)) (node (node (lf 1368103) (lf 918844280247222296) (lf 1368103) (lf 1368103)) (node (lf 129207314768011) (lf 91263693275172) (lf 129207314768011) (lf 129207314768011)) (node (lf 7986896947) (lf 107759387836452) (lf 7986896947) (lf 7986896947)) (lf 3375481))) (node (node (node (lf 2617319431) (lf 981884785264377910) (lf 2617319431) (lf 2617319431)) (node (lf 31339772796967) (lf 9150503890549486485550) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441649815) (lf 101158828146696) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846250171) (lf 8117450199120411656248) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319057) (lf 837748699420622864) (lf 1319057) (lf 1319057)) (node (lf 8389140541) (lf 981890277923520576) (lf 8389140541) (lf 8389140541)) (node (lf 68725718556749) (lf 972868788909965350) (lf 68725718556749) (lf 68725718556749)) (lf 17249018097)) (node (node (lf 12684861589) (lf 9298086833846011674640) (lf 12684861589) (lf 12684861589)) (node (lf 127007486189767) (lf 1117010363385823316) (lf 127007486189767) (lf 127007486189767)) (node (lf 1108016365720617126) (lf 118757188763736) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3195205)) (node (node (lf 129204361715851) (lf 963883575726948376) (lf 129204361715851) (lf 129204361715851)) (node (lf 59929625468997) (lf 134153237332004) (lf 59929625468997) (lf 59929625468997)) (node (lf 8389599349) (lf 7248609316) (lf 8389599349) (lf 8389599349)) (lf 3506559))) (node (node (node (lf 1138699) (lf 918839888039215168) (lf 1138699) (lf 1138699)) (node (lf 9076653868811560468630) (lf 7600959378354602573878) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401625) (lf 1098971775351734280) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245789) (lf 1098979471933669432) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10000416900) (lf 8043483056850111528976) (lf 10000416900) (lf 10000416900)) (node (lf 138551351550108) (lf 927851480038883400) (lf 138551351550108) (lf 138551351550108)) (node (lf 1056861) (lf 828760197903614002) (lf 1056861) (lf 1056861)) (lf 3408153)) (node (node (lf 1269911) (lf 819740897712504856) (lf 1269911) (lf 1269911)) (node (lf 7047028807) (lf 105015977410568) (lf 7047028807) (lf 7047028807)) (node (lf 15772246187) (lf 882798990016725028) (lf 15772246187) (lf 15772246187)) (lf 3359063)) (node (node (lf 11142112669538808283150) (lf 1135043453861691416) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8781650092016033906830) (lf 122607492726834) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147447) (lf 6936804527508742930474) (lf 8121147447) (lf 8121147447)) (lf 981874338628845584))) (node (node (node (lf 13758603403) (lf 1080973872671359048) (lf 13758603403) (lf 13758603403)) (node (lf 136352328261814) (lf 7379562422871689527354) (lf 136352328261814) (lf 136352328261814)) (node (lf 16644776136) (lf 107759387836424) (lf 16644776136) (lf 16644776136)) (node (lf 1007727) (lf 1098981670956892220) (lf 1007727) (lf 1007727))) (node (node (lf 10330573028833030774806) (lf 837748701165731856) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 141300197728441) (lf 9298239987019668127816) (lf 141300197728441) (lf 141300197728441)) (node (lf 1990891) (lf 990893083024130104) (lf 1990891) (lf 1990891)) (lf 3326247)) (node (node (lf 4362346513) (lf 963870381587218456) (lf 4362346513) (lf 4362346513)) (node (lf 118760746303684) (lf 107764958527556) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194319) (lf 101162317971492) (lf 16175194319) (lf 16175194319)) (lf 3228003)) (node (node (lf 1581201) (lf 7527172387765978988572) (lf 1581201) (lf 1581201)) (node (lf 63228026216531) (lf 107764958167108) (lf 63228026216531) (lf 63228026216531)) (node (lf 66527500640313) (lf 882798992701292586) (lf 66527500640313) (lf 66527500640313)) (lf 117660831105048))))) (node (node (node (node (node (lf 90117) (lf 783715955829489692) (lf 90117) (lf 90117)) (node (lf 1466419) (lf 9150485866255372320796) (lf 1466419) (lf 1466419)) (node (lf 133605092909203) (lf 122609103339594) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905775554777) (lf 909820590465564714) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85771571773572) (lf 927853684363739212) (lf 85771571773572) (lf 85771571773572)) (node (lf 94905178124558541550600218) (lf 900822185693216826) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 50033349713947) (lf 1098987168514752520) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105583) (lf 945863680867319876) (lf 2105583) (lf 2105583))) (node (node (lf 6107127819) (lf 7527136352371890192400) (lf 6107127819) (lf 6107127819)) (node (lf 9445602264933595545760) (lf 8855365009061525962828) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8929278100447367282850) (lf 891816090245054524) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408175)) (node (node (lf 105563922071696) (lf 918836583665713176) (lf 105563922071696) (lf 105563922071696)) (node (lf 1663051) (lf 115461539922002) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 945859281344233508) (lf 16040911023) (lf 16040911023)) (lf 3228009))) (node (node (node (lf 1335443) (lf 927837191689322542) (lf 1335443) (lf 1335443)) (node (lf 4094058533) (lf 9298140883638609985564) (lf 4094058533) (lf 4094058533)) (node (lf 12544308438262711230546) (lf 101165002326024) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 8255332411) (lf 9002983983354093436978) (lf 8255332411) (lf 8255332411))) (node (node (lf 13892722831) (lf 1080981569252753494) (lf 13892722831) (lf 13892722831)) (node (lf 4362575931) (lf 7600977398250670227520) (lf 4362575931) (lf 4362575931)) (node (lf 6241869853) (lf 118757188632612) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 9002984000946279481426) (lf 1056893) (lf 1056893))) (node (node (lf 10478164998020239958042) (lf 7600977371862391160848) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1026932878649893058) (lf 981897974504915022) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7986815079) (lf 1098987170662613062) (lf 7986815079) (lf 7986815079)) (lf 3506491)) (node (node (lf 11745419399) (lf 1080973869248479256) (lf 11745419399) (lf 11745419399)) (node (lf 8634058124478159274122) (lf 105015977410596) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662547) (lf 108858899480612) (lf 16443662547) (lf 16443662547)) (lf 3187075))) (node (node (node (lf 4765048839) (lf 900822190994817082) (lf 4765048839) (lf 4765048839)) (node (lf 101717107957911) (lf 1080959575597416494) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 7248052232) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926889492541) (lf 7969903268128231079992) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12013707411) (lf 79170474541072) (lf 12013707411) (lf 12013707411)) (node (lf 1024061) (lf 9150566950839874437184) (lf 1024061) (lf 1024061)) (node (lf 139103053766813) (lf 828755799857102890) (lf 139103053766813) (lf 139103053766813)) (lf 3187075)) (node (node (lf 270363) (lf 1134986279256752144) (lf 270363) (lf 270363)) (node (lf 118211393151111) (lf 1135039055815114836) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860044872) (lf 1098999265290518620) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3162439)) (node (node (lf 8633913991695749628042) (lf 119852807913496) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 882810541734133802) (lf 1695823) (lf 1695823)) (node (lf 139104933028069) (lf 9002812839971183280166) (lf 139104933028069) (lf 139104933028069)) (lf 734172510832263184))) (node (node (node (lf 5033517067) (lf 981890282822516800) (lf 5033517067) (lf 5033517067)) (node (lf 35737953558553) (lf 918834385179476022) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973385241) (lf 101162317971464) (lf 5973385241) (lf 5973385241)) (node (lf 141304224522429) (lf 882808888305942588) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5838675991) (lf 783705505637187600) (lf 5838675991) (lf 5838675991)) (node (lf 1581247) (lf 963880277192114248) (lf 1581247) (lf 1581247)) (node (lf 876579) (lf 972875385979732018) (lf 876579) (lf 876579)) (lf 3440925)) (node (node (lf 1564823) (lf 1080949679992307736) (lf 1564823) (lf 1564823)) (node (lf 7047028805) (lf 14966128648) (lf 7047028805) (lf 7047028805)) (node (lf 8389533805) (lf 93465468026916) (lf 8389533805) (lf 8389533805)) (lf 3490139)) (node (node (lf 11745452175) (lf 7084387479601361141788) (lf 11745452175) (lf 11745452175)) (node (lf 647185) (lf 105015709335608) (lf 647185) (lf 647185)) (node (lf 16712130743) (lf 9002839863767970807850) (lf 16712130743) (lf 16712130743)) (lf 1116999919636250640)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900827138327379996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816619585683) (lf 7896125283639350624284) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089990970752647314) (lf 122609640210514) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303956283577) (lf 990885383758381098) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 112160656146564) (lf 1117004865827602499) (lf 112160656146564) (lf 112160656146564)) (node (lf 103916399583387) (lf 9150503897146556252218) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696388745191309338) (lf 7248609288) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 2056431) (lf 9002983993249698086980) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 8043645186436697161744) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 981896874993287244) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 990895282047385660) (lf 7047258181) (lf 7047258181)) (lf 3375413)) (node (node (lf 352291) (lf 918839882200645656) (lf 352291) (lf 352291)) (node (lf 99740291233316286277107722) (lf 122610311659612) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 70926084186217) (lf 103361341259812) (lf 70926084186217) (lf 70926084186217)) (lf 3195245))) (node (node (node (lf 2483101701) (lf 1080959579020197934) (lf 2483101701) (lf 2483101701)) (node (lf 7852236857) (lf 7527172397661583638574) (lf 7852236857) (lf 7852236857)) (node (lf 12617969311018801217558) (lf 118757188632584) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16980599027) (lf 8117414170323392626744) (lf 16980599027) (lf 16980599027))) (node (node (lf 13892706439) (lf 1117024659922944112) (lf 13892706439) (lf 13892706439)) (node (lf 4094124061) (lf 9298077853035035983936) (lf 4094124061) (lf 4094124061)) (node (lf 68725718605853) (lf 134150351650852) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034753) (lf 9003002018643323879512) (lf 8658034753) (lf 8658034753))) (node (node (lf 12684861595) (lf 8855355968876922372112) (lf 12684861595) (lf 12684861595)) (node (lf 1630279) (lf 9298122896727891165262) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 111060607402058) (lf 7986798631) (lf 7986798631)) (lf 3408193)) (node (node (lf 15503515783) (lf 112155823800344) (lf 15503515783) (lf 15503515783)) (node (lf 7315497035) (lf 115461539381284) (lf 7315497035) (lf 7315497035)) (node (lf 16846315731) (lf 972892974139195428) (lf 16846315731) (lf 16846315731)) (lf 3416479))) (node (node (node (lf 13355901063) (lf 102265520816186) (lf 13355901063) (lf 13355901063)) (node (lf 100617327796375) (lf 7379562420672666271798) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 91266713174024) (lf 1777753) (lf 1777753)) (node (lf 68726792364093) (lf 9002956965054864048184) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12013756563) (lf 1116971880478343184) (lf 12013756563) (lf 12013756563)) (node (lf 139101174472891) (lf 7600977402648716738632) (lf 139101174472891) (lf 139101174472891)) (node (lf 138553297944732) (lf 909820593149919274) (lf 138553297944732) (lf 138553297944732)) (lf 3350935)) (node (node (lf 221199) (lf 9298122862643030704144) (lf 221199) (lf 221199)) (node (lf 8486466154191170060422) (lf 9298276037806919712880) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 765703198936973348) (lf 7315742763) (lf 7315742763)) (lf 3342663)) (node (node (lf 7315365925) (lf 1080981565829988376) (lf 7315365925) (lf 7315365925)) (node (lf 113813078204559) (lf 105014769811498) (lf 113813078204559) (lf 113813078204559)) (node (lf 136355885498596) (lf 846767996659007526) (lf 136355885498596) (lf 136355885498596)) (lf 864780748316999696))) (node (node (node (lf 1663115) (lf 1135012670153392192) (lf 1663115) (lf 1663115)) (node (lf 8120705081) (lf 9150512902146787754038) (lf 8120705081) (lf 8120705081)) (node (lf 5973286937) (lf 103361341259784) (lf 5973286937) (lf 5973286937)) (node (lf 9445872513900345000124) (lf 8117513251714218213436) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12282159239) (lf 7379517363785671557136) (lf 12282159239) (lf 12282159239)) (node (lf 1581121) (lf 1135017065582329928) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 1098976175546335282) (lf 1990885) (lf 1990885)) (lf 3408159)) (node (node (lf 2214830105) (lf 95663149137944) (lf 2214830105) (lf 2214830105)) (node (lf 57729259970569) (lf 105014501736486) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016824881924623630630988) (lf 990889780730806308) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3408225)) (node (node (lf 16040452239) (lf 9297996768450533867548) (lf 16040452239) (lf 16040452239)) (node (lf 630801) (lf 891817742196850748) (lf 630801) (lf 630801)) (node (lf 16577781943) (lf 7969840210036866383914) (lf 16577781943) (lf 16577781943)) (lf 105564055535640)))) (node (node (node (node (lf 1335429) (lf 1116982328255512604) (lf 1335429) (lf 1335429)) (node (lf 837769598262853778) (lf 9298077833243826683932) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327403610195) (lf 12818677864) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153058410315284664) (lf 828760195219259442) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5301739535) (lf 1080977171206242382) (lf 5301739535) (lf 5301739535)) (node (lf 138001260109995) (lf 9150666026733141884986) (lf 138001260109995) (lf 138001260109995)) (node (lf 8191345281055680184474) (lf 93468420816932) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023647) (lf 1098986069003436100) (lf 2023647) (lf 2023647))) (node (node (lf 12550627467) (lf 7527172381168909221904) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 8855401037858544992332) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 891820488291565636) (lf 7315693605) (lf 7315693605)) (lf 3359031)) (node (node (lf 1466531) (lf 1080969471201902616) (lf 1466531) (lf 1466531)) (node (lf 129207314784459) (lf 14966489196) (lf 129207314784459) (lf 129207314784459)) (node (lf 1990771) (lf 972885277557686308) (lf 1990771) (lf 1990771)) (lf 3482023))) (node (node (node (lf 1613957) (lf 864791194952532022) (lf 1613957) (lf 1613957)) (node (lf 1387172460931514418) (lf 9150485876150976970798) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 135804250415315) (lf 134150351650824) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315739) (lf 7453367412465659838520) (lf 16846315739) (lf 16846315739))) (node (node (lf 1140973577) (lf 702640708586242064) (lf 1140973577) (lf 1140973577)) (node (lf 68723570860061) (lf 9150512907644345892928) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389369933) (lf 846767999343362086) (lf 8389369933) (lf 8389369933)) (node (lf 17249050873) (lf 1098999263142969436) (lf 17249050873) (lf 17249050873))) (node (node (lf 12684894365) (lf 8043708236831480463376) (lf 12684894365) (lf 12684894365)) (node (lf 98531217785703672605851654) (lf 9298239990318203011150) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577781959) (lf 115458653913170) (lf 16577781959) (lf 16577781959)) (lf 3522881)) (node (node (lf 1400875) (lf 1117004865827602456) (lf 1400875) (lf 1400875)) (node (lf 6241755205) (lf 12818645028) (lf 6241755205) (lf 6241755205)) (node (lf 2007157) (lf 1098997064119549988) (lf 2007157) (lf 2007157)) (lf 3359103))) (node (node (node (lf 9740205138888510980100) (lf 1116994973108994106) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076653869361651925158) (lf 8855301946572114755638) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603545) (lf 891806189405683720) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672121417788) (lf 990893080339775544) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85771907383428) (lf 7526974222785304559632) (lf 85771907383428) (lf 85771907383428)) (node (lf 138551351550138) (lf 8855355999663247949896) (lf 138551351550138) (lf 138551351550138)) (node (lf 1827031) (lf 93468421324842) (lf 1827031) (lf 1827031)) (lf 3326217)) (node (node (lf 1319067) (lf 9150666003643397701648) (lf 1319067) (lf 1319067)) (node (lf 57729259987013) (lf 12818087944) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943787) (lf 91266713174052) (lf 16040943787) (lf 16040943787)) (lf 3162451)) (node (node (lf 1433647) (lf 1135026961187029016) (lf 1433647) (lf 1433647)) (node (lf 999912930287337614) (lf 860290894866645042) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121147507) (lf 1098969576329019430) (lf 8121147507) (lf 8121147507)) (lf 927831143100301328))) (node (node (node (lf 13624500363) (lf 109964249694280) (lf 13624500363) (lf 13624500363)) (node (lf 136902151184567) (lf 1116992771199762486) (lf 136902151184567) (lf 136902151184567)) (node (lf 16644776150) (lf 972885277557686280) (lf 16644776150) (lf 16644776150)) (node (lf 1056891) (lf 990895279363031100) (lf 1056891) (lf 1056891))) (node (node (lf 31337759301641) (lf 8043600150440423374864) (lf 31337759301641) (lf 31337759301641)) (node (lf 11806492703664705601568) (lf 8855419050058031251528) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990887) (lf 909828289731313720) (lf 1990887) (lf 1990887)) (lf 3162407)) (node (node (lf 2214797329) (lf 918834384642424856) (lf 2214797329) (lf 2214797329)) (node (lf 57730333745161) (lf 122607493087282) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449731119) (lf 972878680487821348) (lf 7449731119) (lf 7449731119)) (lf 3539297)) (node (node (lf 1581231) (lf 8855301932278463594524) (lf 1581231) (lf 1581231)) (node (lf 925713) (lf 122608163815484) (lf 925713) (lf 925713)) (node (lf 66528306077785) (lf 9002857878166480322602) (lf 66528306077785) (lf 66528306077785)) (lf 10939432984)))) (node (node (node (node (lf 1335431) (lf 864786796906020910) (lf 1335431) (lf 1335431)) (node (lf 8929061901273685835922) (lf 981870486714220572) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133264076869) (lf 134153237332076) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153058410180837560) (lf 846774593460338738) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 5301723143) (lf 119857706909780) (lf 5301723143) (lf 5301723143)) (node (lf 9224227824150620029082) (lf 8043681241621995257920) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1810525) (lf 107762072191012) (lf 1810525) (lf 1810525)) (node (lf 9445859000902036996286) (lf 1098987168515031110) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 8043681215233716191248) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 9298140910026889052236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 107762072485956) (lf 16443547845) (lf 16443547845)) (lf 3359035)) (node (node (lf 10847144912193109418018) (lf 927851479636181016) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8634058124478226456770) (lf 105014500835364) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255332435) (lf 1098986069003108388) (lf 8255332435) (lf 8255332435)) (lf 3424633))) (node (node (node (lf 4764803079) (lf 1080963977066709046) (lf 4764803079) (lf 4764803079)) (node (lf 30239992635415) (lf 927837186387722286) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164807) (lf 103358119837704) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 882806689014251576) (lf 16846119099) (lf 16846119099))) (node (node (lf 1204243) (lf 864770297587499024) (lf 1204243) (lf 1204243)) (node (lf 4362575901) (lf 1080969471202066496) (lf 4362575901) (lf 4362575901)) (node (lf 51132995575837) (lf 990883187419480102) (lf 51132995575837) (lf 51132995575837)) (lf 17249018049)) (node (node (lf 14832345237) (lf 963849490866536464) (lf 14832345237) (lf 14832345237)) (node (lf 113812943986823) (lf 1135024762163740756) (lf 113812943986823) (lf 113812943986823)) (node (lf 108807751488355205487820872) (lf 118757188796504) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3227973)) (node (node (lf 837765199679471754) (lf 1080977167783411736) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13758980293) (lf 860285396503117862) (lf 13758980293) (lf 13758980293)) (node (lf 8121131093) (lf 134148204068900) (lf 8121131093) (lf 8121131093)) (lf 3539327))) (node (node (node (lf 2885804043) (lf 927847087293972544) (lf 2885804043) (lf 2885804043)) (node (lf 1515577) (lf 900819986669961270) (lf 1515577) (lf 1515577)) (node (lf 48934106505241) (lf 846777889042399240) (lf 48934106505241) (lf 48934106505241)) (node (lf 139105067245757) (lf 7453367414664683094076) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85771907383428) (lf 8855139796094808195088) (lf 85771907383428) (lf 85771907383428)) (node (lf 532543) (lf 8043708267617806041160) (lf 532543) (lf 532543)) (node (lf 1585337443753328672) (lf 846774596413128754) (lf 1585337443753328672) (lf 1585337443753328672)) (lf 3424537)) (node (node (lf 1269903) (lf 864776894657298456) (lf 1269903) (lf 1269903)) (node (lf 4899528713) (lf 107764957872136) (lf 4899528713) (lf 4899528713)) (node (lf 1126030764498567338) (lf 891806189405683748) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3424599)) (node (node (lf 11142328850567594852390) (lf 7379481341585722294300) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 647245) (lf 105015306715186) (lf 647245) (lf 647245)) (node (lf 7986667575) (lf 7969822195638356869162) (lf 7986667575) (lf 7986667575)) (lf 981891930814890000))) (node (node (node (lf 10537279621) (lf 1080973874818842696) (lf 10537279621) (lf 10537279621)) (node (lf 1531963) (lf 864793388674187322) (lf 1531963) (lf 1531963)) (node (lf 51133398278219) (lf 972886377069330440) (lf 51133398278219) (lf 51133398278219)) (node (lf 974959) (lf 1098981670956924988) (lf 974959) (lf 974959))) (node (node (lf 84628054252200188107210760) (lf 8043618164838932889616) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12953559201) (lf 9298276015816687157320) (lf 12953559201) (lf 12953559201)) (node (lf 1925315) (lf 101165002719288) (lf 1925315) (lf 1925315)) (lf 3375405)) (node (node (lf 270353) (lf 1080963973643681816) (lf 270353) (lf 270353)) (node (lf 13490503876) (lf 122608701046852) (lf 13490503876) (lf 13490503876)) (node (lf 16175194287) (lf 1098979471933243428) (lf 16175194287) (lf 16175194287)) (lf 3309923)) (node (node (lf 1974465) (lf 7600959364060951412764) (lf 1974465) (lf 1974465)) (node (lf 102158438002440724053245970) (lf 122608700686404) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 113643749955258445950812216) (lf 7748524317148222898218) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 131952334995480))))) (node (node (node (node (node (lf 286725) (lf 837759151358033948) (lf 286725) (lf 286725)) (node (lf 3959873587) (lf 9298059818845317169180) (lf 3959873587) (lf 3959873587)) (node (lf 1089990970954113218) (lf 111063493083210) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775554745) (lf 9002956957358282653738) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 918820095555354756) (lf 112161125466188) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 103916399648939) (lf 8855337977568157040698) (lf 103916399648939) (lf 103916399648939)) (node (lf 12765696388745191374922) (lf 111057922768904) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 2105567) (lf 8117540277710028996676) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 7600923328666862616592) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 9150512914241415659596) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 909830488754569276) (lf 1876069) (lf 1876069)) (lf 3440943)) (node (node (lf 1335331) (lf 1080966172666970136) (lf 1335331) (lf 1335331)) (node (lf 50033081278475) (lf 122609640570962) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040714415) (lf 972880879511109668) (lf 16040714415) (lf 16040714415)) (lf 3260777))) (node (node (node (lf 1597587) (lf 95668451049518) (lf 1597587) (lf 1597587)) (node (lf 7852236851) (lf 9150666010240467468316) (lf 7852236851) (lf 7852236851)) (node (lf 12544308438262711230532) (lf 103364025614344) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 8255266907) (lf 9003001997752602951730) (lf 8255266907) (lf 8255266907))) (node (node (lf 11745222795) (lf 1080983768276009050) (lf 11745222795) (lf 11745222795)) (node (lf 4362575931) (lf 918839882737614912) (lf 4362575931) (lf 4362575931)) (node (lf 68725718605909) (lf 120956211920932) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067521) (lf 990907373722501202) (lf 8658067521) (lf 8658067521))) (node (node (lf 1279072875734867994) (lf 918813494458548240) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 918844288368394372) (lf 1080977167783460942) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047274567) (lf 945866982354993226) (lf 7047274567) (lf 7047274567)) (lf 3522875)) (node (node (lf 15503581351) (lf 1117002666804314136) (lf 15503581351) (lf 15503581351)) (node (lf 1679437) (lf 107764957872164) (lf 1679437) (lf 1679437)) (node (lf 16443662515) (lf 972888576092618788) (lf 16443662515) (lf 16443662515)) (lf 3219847))) (node (node (node (lf 11208351879) (lf 900827140340645946) (lf 11208351879) (lf 11208351879)) (node (lf 135802102669491) (lf 1116988373153251374) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571222) (lf 134148203511816) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329366109) (lf 8117477220718175928376) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161191059) (lf 963849490866044944) (lf 14161191059) (lf 14161191059)) (node (lf 8389107741) (lf 9298140903429819285568) (lf 8389107741) (lf 8389107741)) (node (lf 139103053652125) (lf 846770198366617642) (lf 139103053652125) (lf 139103053652125)) (lf 3219847)) (node (node (lf 270359) (lf 8043744265628499492880) (lf 270359) (lf 270359)) (node (lf 8486466157489772093634) (lf 9150666042126304673878) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196226605860028488) (lf 9932996712) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3211591)) (node (node (lf 4093992997) (lf 131948912214040) (lf 4093992997) (lf 4093992997)) (node (lf 5302214727) (lf 891817740988891178) (lf 5302214727) (lf 5302214727)) (node (lf 1135043461982863588) (lf 6936804525309719674918) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 878287698908119056))) (node (node (node (lf 1171595) (lf 1080969474624847936) (lf 1171595) (lf 1171595)) (node (lf 66524816023607) (lf 8855355989767643299894) (lf 66524816023607) (lf 66524816023607)) (node (lf 48933972287513) (lf 882808885621522440) (lf 48933972287513) (lf 48933972287513)) (node (lf 139104664395965) (lf 891816087560699964) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5838921751) (lf 8043564121643404345360) (lf 5838921751) (lf 5838921751)) (node (lf 1564859) (lf 981894675970031688) (lf 1564859) (lf 1564859)) (node (lf 106994141370981130044981282) (lf 990889784489246770) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490077)) (node (node (lf 1826967) (lf 1116978477548142616) (lf 1826967) (lf 1826967)) (node (lf 4899512329) (lf 12818677768) (lf 4899512329) (lf 4899512329)) (node (lf 7584194637) (lf 828760191729549348) (lf 7584194637) (lf 7584194637)) (lf 3539291)) (node (node (lf 16040452267) (lf 7379535384781250838556) (lf 16040452267) (lf 16040452267)) (node (lf 7583948817) (lf 122607895380024) (lf 7583948817) (lf 7583948817)) (node (lf 16577880279) (lf 7231970447087142141994) (lf 16577880279) (lf 16577880279)) (lf 1134996725959720976)))) (node (node (node (node (lf 1106053) (lf 89620667334684) (lf 1106053) (lf 1106053)) (node (lf 133603213631667) (lf 8043699236229295472668) (lf 133603213631667) (lf 133603213631667)) (node (lf 8929206034056095482002) (lf 122610042863704) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641107641) (lf 93465736970282) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 112160656195716) (lf 1117004870861127756) (lf 112160656195716) (lf 112160656195716)) (node (lf 138001394393259) (lf 9150512904345811009594) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003407855819) (lf 134148204068872) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056415) (lf 990899677141106756) (lf 2056415) (lf 2056415))) (node (node (lf 14698127515) (lf 8855301925681393827856) (lf 14698127515) (lf 14698127515)) (node (lf 1614019) (lf 1080976068271833164) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 103364025974844) (lf 7047258149) (lf 7047258149)) (lf 3391797)) (node (node (lf 417827) (lf 927847081589604376) (lf 417827) (lf 417827)) (node (lf 120410416455883) (lf 12819005544) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584194665) (lf 1098981670956531748) (lf 7584194665) (lf 7584194665)) (lf 3244397))) (node (node (node (lf 4630585349) (lf 1116988376039227438) (lf 4630585349) (lf 4630585349)) (node (lf 7852204069) (lf 7600959373956556062766) (lf 7852204069) (lf 7852204069)) (node (lf 12618104419557713690646) (lf 120956211920904) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980599019) (lf 846777891995222072) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892968591) (lf 1117024662070427760) (lf 13892968591) (lf 13892968591)) (node (lf 8389107771) (lf 927847081992372288) (lf 8389107771) (lf 8389107771)) (node (lf 6241820749) (lf 765703206050545702) (lf 6241820749) (lf 6241820749)) (node (lf 1056881) (lf 118754504409176) (lf 1056881) (lf 1056881))) (node (node (lf 14832345243) (lf 9150503874056812068880) (lf 14832345243) (lf 14832345243)) (node (lf 56630687948871) (lf 8855419053356566134862) (lf 56630687948871) (lf 56630687948871)) (node (lf 6912794663) (lf 972892978165776466) (lf 6912794663) (lf 6912794663)) (lf 3440961)) (node (node (lf 8486322024707295297670) (lf 963882476215304216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458688581) (lf 118760074313764) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846315699) (lf 990910671452045348) (lf 16846315699) (lf 16846315699)) (lf 3441021))) (node (node (node (lf 13356032135) (lf 963872585778118714) (lf 13356032135) (lf 13356032135)) (node (lf 135801968418983) (lf 7527136373262611120182) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973401685) (lf 828755793682972680) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658419804) (lf 972878681561825336) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14161240211) (lf 1134986279256260624) (lf 14161240211) (lf 14161240211)) (node (lf 139100906021021) (lf 918844280784126024) (lf 139100906021021) (lf 139100906021021)) (node (lf 1135028616763637916) (lf 945849390168948778) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3178761)) (node (node (lf 188431) (lf 8855419019271705673744) (lf 188431) (lf 188431)) (node (lf 8486466157489704943750) (lf 14966128703) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960491) (lf 846767993437601828) (lf 7449960491) (lf 7449960491)) (lf 3162443)) (node (node (lf 164930771042340) (lf 1117010363385823256) (lf 164930771042340) (lf 164930771042340)) (node (lf 131405532717199) (lf 122606955855914) (lf 131405532717199) (lf 131405532717199)) (node (lf 138554908754148) (lf 9002857875967457067046) (lf 138554908754148) (lf 138554908754148)) (lf 878307490117713936))) (node (node (node (lf 11476787339) (lf 918844286085726280) (lf 11476787339) (lf 11476787339)) (node (lf 8120639513) (lf 9298086854736732602422) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 1098981670956531720) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606779068) (lf 972880880585080892) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14429642887) (lf 7527091316375616405520) (lf 14429642887) (lf 14429642887)) (node (lf 11806208975238779568160) (lf 8855401035659521736776) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876163) (lf 846777894948012088) (lf 1876163) (lf 1876163)) (lf 3440927)) (node (node (lf 2214830097) (lf 1116988373152940056) (lf 2214830097) (lf 2214830097)) (node (lf 7047159881) (lf 122606687780902) (lf 7047159881) (lf 7047159881)) (node (lf 1957999) (lf 97863783039012) (lf 1957999) (lf 1957999)) (lf 3440993)) (node (node (lf 96218744414351) (lf 7379562406379015110684) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583932433) (lf 972882535489667132) (lf 7583932433) (lf 7583932433)) (node (lf 16577650871) (lf 8117414162626811232298) (lf 16577650871) (lf 16577650871)) (lf 109962102112280)))) (node (node (node (node (lf 1597573) (lf 1134996726765027356) (lf 1597573) (lf 1597573)) (node (lf 1089973376620322978) (lf 8855364982673246896156) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51132995625029) (lf 14966161512) (lf 51132995625029) (lf 51132995625029)) (node (lf 9445854497302812229816) (lf 9002839868166017318962) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 3154239499) (lf 1080977173353726030) (lf 3154239499) (lf 3154239499)) (node (lf 138001260109979) (lf 7527172407557188288576) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956933029675162) (lf 97866467393572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023615) (lf 972886378143219782) (lf 2023615) (lf 2023615))) (node (node (lf 14698111115) (lf 7600959357463881646096) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 9150548943038434689100) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 945863683820109892) (lf 7852564549) (lf 7852564549)) (lf 3408183)) (node (node (lf 303109) (lf 1116998268757737496) (lf 303109) (lf 303109)) (node (lf 129207314800843) (lf 134153237594228) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679251) (lf 990899676335603748) (lf 7852679251) (lf 7852679251)) (lf 3277173))) (node (node (node (lf 13221666949) (lf 900827140072210486) (lf 13221666949) (lf 13221666949)) (node (lf 1387172460931514404) (lf 9298059828740921819182) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 119311441748119) (lf 91262015537160) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315707) (lf 7748515317645549535288) (lf 16846315707) (lf 16846315707))) (node (node (lf 1224996691971784712) (lf 783705503086870544) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 532541) (lf 9298086860234290741312) (lf 532541) (lf 532541)) (node (lf 6241755165) (lf 882796796362391590) (lf 6241755165) (lf 6241755165)) (node (lf 17249050865) (lf 134148204101736) (lf 17249050865) (lf 17249050865))) (node (node (lf 14832378013) (lf 8855364976076177129488) (lf 14832378013) (lf 14832378013)) (node (lf 98531217821732469624815622) (lf 981902372551442516) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781927) (lf 1098993767732379730) (lf 16577781927) (lf 16577781927)) (lf 3547567)) (node (node (lf 3959808043) (lf 1135019264605519896) (lf 3959808043) (lf 3959808043)) (node (lf 7315497029) (lf 14966128676) (lf 7315497029) (lf 7315497029)) (node (lf 8121131123) (lf 120953527566372) (lf 8121131123) (lf 8121131123)) (lf 3383707))) (node (node (node (lf 9740205143286557491204) (lf 1135009371618508858) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 9076653869361651925142) (lf 9150449851752004452406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5973401673) (lf 93465468026888) (lf 5973401673) (lf 5973401673)) (node (lf 114852565098911132447113276) (lf 9003002001051137835064) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85771907383428) (lf 7600761199080276983824) (lf 85771907383428) (lf 85771907383428)) (node (lf 1135012671898730652) (lf 9150503904843137646664) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1827023) (lf 93468421357610) (lf 1827023) (lf 1827023)) (lf 3490065)) (node (node (lf 1319063) (lf 9298239956233342550032) (lf 1319063) (lf 1319063)) (node (lf 40136939708425) (lf 105014769303560) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250187) (lf 828755793682972708) (lf 16846250187) (lf 16846250187)) (lf 3391829)) (node (node (lf 25841409253391) (lf 1117024657037197336) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998050958) (lf 891817741525762098) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121147495) (lf 6936777505910978658346) (lf 8121147495) (lf 8121147495)) (lf 89619862028304))) (node (node (node (lf 10537279627) (lf 963880284506996808) (lf 10537279627) (lf 10537279627)) (node (lf 16711622839) (lf 1135007169977679926) (lf 16711622839) (lf 16711622839)) (node (lf 136354006221000) (lf 990899676335603720) (lf 136354006221000) (lf 136354006221000)) (node (lf 1056887) (lf 9003002003250161090620) (lf 1056887) (lf 1056887))) (node (node (lf 48932092846089) (lf 9150404794865009737744) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806492703664705568800) (lf 9298140907827865796680) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892547) (lf 945857086750343224) (lf 1892547) (lf 1892547)) (lf 3211559)) (node (node (lf 4362346521) (lf 927841584031383576) (lf 4362346521) (lf 4362346521)) (node (lf 119310502125765) (lf 105015709696056) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194347) (lf 990893079265738788) (lf 16175194347) (lf 16175194347)) (lf 3162467)) (node (node (lf 1433745) (lf 9150449837458353291292) (lf 1433745) (lf 1433745)) (node (lf 1728595) (lf 105015977803836) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 7305793452179133595690) (lf 66528306077753) (lf 66528306077753)) (lf 13086916632)))) (node (node (node (node (lf 1204363) (lf 900815587817930787) (lf 1204363) (lf 1204363)) (node (lf 4094107699) (lf 1080949679992766492) (lf 4094107699) (lf 4094107699)) (node (lf 64327672078421) (lf 9932406792) (lf 64327672078421) (lf 64327672078421)) (node (lf 2056315) (lf 846774593728774194) (lf 2056315) (lf 2056315))) (node (node (lf 5301985295) (lf 131952334995540) (lf 5301985295) (lf 5301985295)) (node (lf 9224227824150619963546) (lf 8855337980866691924032) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241869909) (lf 108861583835172) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 9002983996548232970314) (lf 2105473) (lf 2105473))) (node (node (lf 1279055281669775386) (lf 8855337954478412857360) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 97926681115943859833552900) (lf 9150666036628746534988) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16376438980) (lf 107762072518724) (lf 16376438980) (lf 16376438980)) (lf 3391803)) (node (node (lf 10847144907794593103878) (lf 109956800512024) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8043708269824413548682) (lf 105014769303588) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7718199347) (lf 945864778902454308) (lf 7718199347) (lf 7718199347)) (lf 3449251))) (node (node (node (lf 2617368583) (lf 1080971125167358006) (lf 2617368583) (lf 2617368583)) (node (lf 65424633258023) (lf 9150512897748741242926) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 107756703219720) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 882806689282687032) (lf 2072701) (lf 2072701))) (node (node (lf 5570453523) (lf 900799095143333904) (lf 5570453523) (lf 5570453523)) (node (lf 8389140541) (lf 1116998268757901376) (lf 8389140541) (lf 8389140541)) (node (lf 68725718556701) (lf 91269398102054) (lf 68725718556701) (lf 68725718556701)) (lf 17248952513)) (node (node (lf 121508719730837) (lf 981863889644453904) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023060679) (lf 1080983764853276756) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860044900) (lf 1098997066267263064) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3260741)) (node (node (lf 1053944579064422562) (lf 1117005965339246616) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14832738507) (lf 860290894061338662) (lf 14832738507) (lf 14832738507)) (node (lf 8389566549) (lf 134148204101668) (lf 8389566549) (lf 8389566549)) (lf 89620667195420))) (node (node (node (lf 5033287691) (lf 927848738507571264) (lf 5033287691) (lf 5033287691)) (node (lf 4362543159) (lf 8855337975369133785142) (lf 4362543159) (lf 4362543159)) (node (lf 66526426882073) (lf 882806686598234120) (lf 66526426882073) (lf 66526426882073)) (node (lf 139105067049149) (lf 7969876248729490063420) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10470203524) (lf 9150287701274697891856) (lf 10470203524) (lf 10470203524)) (node (lf 516155) (lf 8855365006862502707272) (lf 516155) (lf 516155)) (node (lf 843877) (lf 882803393432158258) (lf 843877) (lf 843877)) (lf 3490073)) (node (node (lf 1564827) (lf 900805692213133336) (lf 1564827) (lf 1564827)) (node (lf 48933166964745) (lf 108864469516296) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584194667) (lf 909820588183601188) (lf 7584194667) (lf 7584194667)) (lf 3490135)) (node (node (lf 11142328850567594852366) (lf 783712102706954268) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583948877) (lf 1098983324385181746) (lf 7583948877) (lf 7583948877)) (node (lf 16712130803) (lf 8117396148228301717546) (lf 16712130803) (lf 16712130803)) (lf 1080953530431176720))) (node (node (node (lf 13758505093) (lf 1117002671837872200) (lf 13758505093) (lf 13758505093)) (node (lf 94902964506261946789871642) (lf 8855301948771138011194) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 67626206978131) (lf 990900775847247880) (lf 67626206978131) (lf 67626206978131)) (node (lf 14093889000144529899582) (lf 7969885260326791331908) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1269787) (lf 8855274904083629555728) (lf 1269787) (lf 1269787)) (node (lf 17248559293) (lf 927853679062138956) (lf 17248559293) (lf 17248559293)) (node (lf 1925283) (lf 101165002752056) (lf 1925283) (lf 1925283)) (lf 3391789)) (node (node (lf 532513) (lf 1116992771199516696) (lf 532513) (lf 532513)) (node (lf 118760746303684) (lf 108864470155334) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943823) (lf 882808885621522468) (lf 16040943823) (lf 16040943823)) (lf 3342691)) (node (node (lf 1974417) (lf 900805693018800156) (lf 1974417) (lf 1974417)) (node (lf 102158438020455122562727954) (lf 107764958199876) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 113643491687329514818043960) (lf 8117459198623085019178) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 131954482479128))))) (node (node (node (node (node (lf 548869) (lf 864780749122306076) (lf 548869) (lf 548869)) (node (lf 7717969971) (lf 7600977378459460927516) (lf 7717969971) (lf 7717969971)) (node (lf 981902380672499858) (lf 122609103372362) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775325369) (lf 8117540263416377835562) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 112159850840196) (lf 1080976071694614604) (lf 112159850840196) (lf 112159850840196)) (node (lf 103916399648923) (lf 9298059835337991585850) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765561280206010400794) (lf 118754235842568) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 2105535) (lf 972885278631592004) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 864770298930003984) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 9298086866831360507980) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 945859285773598780) (lf 7315726437) (lf 7315726437)) (lf 3457327)) (node (node (lf 303139) (lf 1135009369000722456) (lf 303139) (lf 303139)) (node (lf 99740291233317385855918146) (lf 118760074805336) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8855513644349823500462) (lf 990895278289027108) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3309929))) (node (node (node (lf 7158066364012550996100) (lf 963865988708352046) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7852154917) (lf 9298239962830412316700) (lf 7852154917) (lf 7852154917)) (node (lf 1761367) (lf 107762072190984) (lf 1761367) (lf 1761367)) (node (lf 8255266875) (lf 1098976173398786098) (lf 8255266875) (lf 8255266875))) (node (node (lf 13892706443) (lf 1117012565295038554) (lf 13892706443) (lf 13892706443)) (node (lf 35738222026781) (lf 8855355995265201438784) (lf 35738222026781) (lf 35738222026781)) (node (lf 51133398294557) (lf 9932963876) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034801) (lf 1098993765584797778) (lf 8658034801) (lf 8658034801))) (node (node (lf 1279072875734892573) (lf 7896125277042280857616) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1026930679425286276) (lf 1135020364117213262) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274535) (lf 972888580119265354) (lf 7047274535) (lf 7047274535)) (lf 3350935)) (node (node (lf 12282290311) (lf 1135017065582231576) (lf 12282290311) (lf 12282290311)) (node (lf 5167996997) (lf 108864469516324) (lf 5167996997) (lf 5167996997)) (node (lf 16577880275) (lf 990902974870536228) (lf 16577880275) (lf 16577880275)) (lf 3375485))) (node (node (node (lf 13355835527) (lf 918836589504331834) (lf 13355835527) (lf 13355835527)) (node (lf 101717107859607) (lf 1135002771931168814) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 765703198936973320) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366077) (lf 909828287046959160) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013723795) (lf 981863889643962384) (lf 12013723795) (lf 12013723795)) (node (lf 8389107741) (lf 9150666030031676768320) (lf 8389107741) (lf 8389107741)) (node (lf 138553297944780) (lf 882798995385647146) (lf 138553297944780) (lf 138553297944780)) (lf 3293443)) (node (node (lf 270351) (lf 8855401004873196158992) (lf 270351) (lf 270351)) (node (lf 7896134315035445444742) (lf 9150666044325327929434) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925227) (lf 134150351650920) (lf 1925227) (lf 1925227)) (lf 3227975)) (node (node (lf 7315218469) (lf 136347495596056) (lf 7315218469) (lf 7315218469)) (node (lf 7449731143) (lf 909832139498405930) (lf 7449731143) (lf 7449731143)) (node (lf 1135043461982863588) (lf 7969822193439333613606) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 819744752043212816))) (node (node (node (lf 1269899) (lf 1080971125838446656) (lf 1269899) (lf 1269899)) (node (lf 66524279136281) (lf 9150503894947532996662) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426865689) (lf 972880879511109640) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153060609606975708) (lf 8117477222917199183932) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12282159251) (lf 9150368766067990708240) (lf 12282159251) (lf 12282159251)) (node (lf 1564855) (lf 1080973869248577608) (lf 1564855) (lf 1564855)) (node (lf 1892581) (lf 97866467835954) (lf 1892581) (lf 1892581)) (lf 3522845)) (node (node (lf 1564815) (lf 1134992876326060056) (lf 1564815) (lf 1564815)) (node (lf 57730333745221) (lf 12819005476) (lf 57730333745221) (lf 57730333745221)) (node (lf 8389501029) (lf 846774590507466788) (lf 8389501029) (lf 8389501029)) (lf 3318163)) (node (node (lf 11745419407) (lf 837755298235498524) (lf 11745419407) (lf 11745419407)) (node (lf 630857) (lf 105015709368376) (lf 630857) (lf 630857)) (node (lf 16577880247) (lf 7305757423382114566186) (lf 16577880247) (lf 16577880247)) (lf 89620666875928)))) (node (node (node (node (lf 1138821) (lf 981874339434151964) (lf 1138821) (lf 1138821)) (node (lf 133602945163411) (lf 8855355975473992138780) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133264076883) (lf 122610311299164) (lf 51133264076883) (lf 51133264076883)) (node (lf 141303956054201) (lf 1098971775352242218) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1171471) (lf 113255335444515) (lf 1171471) (lf 1171471)) (node (lf 138001394393243) (lf 1080966172667183162) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003407855771) (lf 134148204101640) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056383) (lf 107759388131396) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 9150449830861283524624) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 1117004865827668044) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 103364026007612) (lf 7852630117) (lf 7852630117)) (lf 3424565)) (node (node (lf 1368227) (lf 105558753935384) (lf 1368227) (lf 1368227)) (node (lf 129206509478091) (lf 14966489192) (lf 129206509478091) (lf 129206509478091)) (node (lf 8657969261) (lf 891820483057057828) (lf 8657969261) (lf 8657969261)) (lf 3260781))) (node (node (node (lf 4630814725) (lf 1135002774548742190) (lf 4630814725) (lf 4630814725)) (node (lf 7852236837) (lf 900815588623450158) (lf 7852236837) (lf 7852236837)) (node (lf 12618104419007622332438) (lf 9932963848) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980599003) (lf 846777892263657528) (lf 16980599003) (lf 16980599003))) (node (node (lf 7600842263877932630150) (lf 1135039058432458864) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4094124061) (lf 7896134310629814681664) (lf 4094124061) (lf 4094124061)) (node (lf 8389369941) (lf 801732003069575206) (lf 8389369941) (lf 8389369941)) (node (lf 8657969217) (lf 1098997064119713880) (lf 8657969217) (lf 8657969217))) (node (node (lf 121508719730843) (lf 9298077826646756917264) (lf 121508719730843) (lf 121508719730843)) (node (lf 47834057990151) (lf 9298140911126400680014) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040911047) (lf 990907376675291218) (lf 16040911047) (lf 16040911047)) (lf 3473729)) (node (node (lf 1515687) (lf 981896874993221656) (lf 1515687) (lf 1515687)) (node (lf 59928551710789) (lf 120959097602084) (lf 59928551710789) (lf 59928551710789)) (node (lf 16309182643) (lf 118754235842596) (lf 16309182643) (lf 16309182643)) (lf 3506557))) (node (node (node (lf 891803995751956615) (lf 981886984287633466) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 135801968320663) (lf 7600923349557583544374) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603593) (lf 846770192460890120) (lf 48934106603593) (lf 48934106603593)) (node (lf 114852675792889672658419772) (lf 972878681830260792) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14161436819) (lf 7084252365015470014480) (lf 14161436819) (lf 14161436819)) (node (lf 139101174472861) (lf 7896125307828606435400) (lf 139101174472861) (lf 139101174472861)) (node (lf 138553297830044) (lf 972870987933220906) (lf 138553297830044) (lf 138553297830044)) (lf 3211529)) (node (node (lf 516111) (lf 9150566924451595370512) (lf 516111) (lf 516111)) (node (lf 1646665) (lf 12819005448) (lf 1646665) (lf 1646665)) (node (lf 7181262891) (lf 882796790993436708) (lf 7181262891) (lf 7181262891)) (lf 3195211)) (node (node (lf 164933992415274) (lf 1135024762163740696) (lf 164933992415274) (lf 164933992415274)) (node (lf 131405532684431) (lf 105014769844266) (lf 131405532684431) (lf 131405532684431)) (node (lf 138555110105316) (lf 9002920926362240368678) (lf 138555110105316) (lf 138555110105316)) (lf 900799095143686160))) (node (node (node (lf 13624270987) (lf 927851487487967304) (lf 13624270987) (lf 13624270987)) (node (lf 66524816023577) (lf 963870381587464246) (lf 66524816023577) (lf 66524816023577)) (node (lf 136903762043081) (lf 891820483057057800) (lf 136903762043081) (lf 136903762043081)) (node (lf 1139548161054572732) (lf 972880880853516348) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14429905047) (lf 819734302656217104) (lf 14429905047) (lf 14429905047)) (node (lf 11806492703664705601592) (lf 9150548940839411433544) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876131) (lf 882806691967041592) (lf 1876131) (lf 1876131)) (lf 3490079)) (node (node (lf 4362346525) (lf 864791188308672536) (lf 4362346525) (lf 4362346525)) (node (lf 5973286921) (lf 105014770171946) (lf 5973286921) (lf 5973286921)) (node (lf 7584211023) (lf 1098976173398310948) (lf 7584211023) (lf 7584211023)) (lf 3490145)) (node (node (lf 131403384971431) (lf 7527136358968959959068) (lf 131403384971431) (lf 131403384971431)) (node (lf 925769) (lf 1004423675799896124) (lf 925769) (lf 925769)) (node (lf 9150697582724241866934) (lf 846770195413827626) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 109964249595928)))) (node (node (node (node (lf 1138823) (lf 819750800632234030) (lf 1138823) (lf 1138823)) (node (lf 1089971177395601554) (lf 9150512887853136592924) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327672045651) (lf 134153237332072) (lf 64327672045651) (lf 64327672045651)) (node (lf 1121531563521802424) (lf 7969840214434912895026) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 5301723147) (lf 117660831105108) (lf 5301723147) (lf 5301723147)) (node (lf 7010609527555859234970) (lf 7600959383852160712768) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029609626) (lf 101165002326052) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958111) (lf 990900776921169990) (lf 1958111) (lf 1958111))) (node (node (lf 14698373275) (lf 900799095949033488) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115943860034904130) (lf 8855419052257054507084) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564517) (lf 972885281584382020) (lf 7852564517) (lf 7852564517)) (lf 3424567)) (node (node (lf 827429) (lf 1135012667535654936) (lf 827429) (lf 827429)) (node (lf 129206509461643) (lf 134155385077876) (lf 129206509461643) (lf 129206509461643)) (node (lf 7852679219) (lf 107759119400996) (lf 7852679219) (lf 7852679219)) (lf 3252619))) (node (node (node (lf 1105927) (lf 918834390481076278) (lf 1105927) (lf 1105927)) (node (lf 1499191) (lf 918829987132964910) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 93461307228168) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846250203) (lf 7969876246530466807864) (lf 16846250203) (lf 16846250203))) (node (node (lf 1187983) (lf 819734300642705424) (lf 1187983) (lf 1187983)) (node (lf 4362575901) (lf 963875879145603136) (lf 4362575901) (lf 4362575901)) (node (lf 8389369885) (lf 945847191145693222) (lf 8389369885) (lf 8389369885)) (lf 17249050817)) (node (node (lf 121508719763613) (lf 9150512881256066826256) (lf 121508719763613) (lf 121508719763613)) (node (lf 118211393167559) (lf 1080981565829988436) (lf 118211393167559) (lf 118211393167559)) (node (lf 15503777959) (lf 990910675210174552) (lf 15503777959) (lf 15503777959)) (lf 3178821)) (node (node (lf 102816082649227) (lf 113255335444504) (lf 102816082649227) (lf 102816082649227)) (node (lf 7315628109) (lf 12818677796) (lf 7315628109) (lf 7315628109)) (node (lf 68727597867093) (lf 1098999263142838308) (lf 68727597867093) (lf 68727597867093)) (lf 3441023))) (node (node (node (lf 9740205143287027277828) (lf 900825489529700416) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 9076653869361651826838) (lf 7527172402059630149686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901719) (lf 93465736462344) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792886373586534460) (lf 101162318364728) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10470203538) (lf 702640712344371216) (lf 10470203538) (lf 10470203538)) (node (lf 138551150198940) (lf 9298077857433082495048) (lf 138551150198940) (lf 138551150198940)) (node (lf 761945) (lf 1098971777499824170) (lf 761945) (lf 761945)) (lf 3375385)) (node (node (lf 1319055) (lf 9298275985030361579536) (lf 1319055) (lf 1319055)) (node (lf 5973286983) (lf 105015306240008) (lf 5973286983) (lf 5973286983)) (node (lf 16846250155) (lf 846770192460890148) (lf 16846250155) (lf 16846250155)) (lf 3424597)) (node (node (lf 61026049810471) (lf 1135039055815114776) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978770998018190) (lf 972882534818578482) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8121147479) (lf 801734199140040746) (lf 8121147479) (lf 8121147479)) (lf 107212048072720))) (node (node (node (lf 13758505099) (lf 981894683016511560) (lf 13758505099) (lf 13758505099)) (node (lf 16711688377) (lf 9150666024534118629430) (lf 16711688377) (lf 16711688377)) (node (lf 136354006221000) (lf 107759119400968) (lf 136354006221000) (lf 136354006221000)) (node (lf 1007735) (lf 103361341620284) (lf 1007735) (lf 1007735))) (node (node (lf 10330573015638421454856) (lf 7379535378184181071888) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12953559225) (lf 9150666034429723279432) (lf 12953559225) (lf 12953559225)) (node (lf 1892515) (lf 972878684514615352) (lf 1892515) (lf 1892515)) (lf 3309863)) (node (node (lf 270361) (lf 100061195714584) (lf 270361) (lf 270361)) (node (lf 118760746303684) (lf 122608164175932) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194343) (lf 101162049536036) (lf 16175194343) (lf 16175194343)) (lf 3195235)) (node (node (lf 1974447) (lf 9298023790048298139676) (lf 1974447) (lf 1974447)) (node (lf 50033618231379) (lf 1098983325056270396) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305946681) (lf 882798992432857130) (lf 66528305946681) (lf 66528305946681)) (lf 117658683621400)))) (node (node (node (node (lf 1335435) (lf 900815587818102830) (lf 1335435) (lf 1335435)) (node (lf 3825623077) (lf 1134992876326518812) (lf 3825623077) (lf 3825623077)) (node (lf 64327403610181) (lf 93468420816904) (lf 64327403610181) (lf 64327403610181)) (node (lf 8389615707) (lf 9002857882564526833714) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956875) (lf 136350381572180) (lf 9731956875) (lf 9731956875)) (node (lf 9224227823600260169882) (lf 9150485886046581620800) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241869901) (lf 111060607123492) (lf 6241869901) (lf 6241869901)) (node (lf 8658067577) (lf 990902975675990090) (lf 8658067577) (lf 8658067577))) (node (node (lf 1279072873855819802) (lf 9150485859658302554128) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 125907840344261) (lf 9298239989218691383372) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 1098986071150985284) (lf 1892455) (lf 1892455)) (lf 3440955)) (node (node (lf 10847144912192639614982) (lf 963880277192015896) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634004080183119200394) (lf 105015306240036) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577896691) (lf 990900775847247908) (lf 16577896691) (lf 16577896691)) (lf 3506553))) (node (node (node (lf 4764852231) (lf 1135007172595253302) (lf 4764852231) (lf 4764852231)) (node (lf 93696104730989123407855638) (lf 963865983540953134) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 108856349065224) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727732084829) (lf 9002893914660080746552) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10134659219) (lf 918813493921251344) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311901) (lf 1135012667535818816) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103053766861) (lf 1098969578476568614) (lf 139103053766861) (lf 139103053766861)) (lf 1157563659344281792)) (node (node (lf 14832607389) (lf 1080943082922999824) (lf 14832607389) (lf 14832607389)) (node (lf 118210990497927) (lf 1135026961187029076) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960349040712) (lf 120956212019292) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3293509)) (node (node (lf 1053937981793255562) (lf 1135020364117164056) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832738501) (lf 122606687420454) (lf 14832738501) (lf 14832738501)) (node (lf 112434676557187077582389332) (lf 6936741474914936373286) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 102265520676922))) (node (node (node (lf 2885902347) (lf 105564055699520) (lf 2885902347) (lf 2885902347)) (node (lf 3825655833) (lf 9150485880549023481910) (lf 3825655833) (lf 3825655833)) (node (lf 5973385289) (lf 972878680487821320) (lf 5973385289) (lf 5973385289)) (node (lf 141304224719069) (lf 8117450201319434911804) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1237015) (lf 9297861653864642740240) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 9150512912042392404040) (lf 516151) (lf 516151)) (node (lf 876647) (lf 891810592686915634) (lf 876647) (lf 876647)) (lf 3375389)) (node (node (lf 1826971) (lf 918820090991050776) (lf 1826971) (lf 1826971)) (node (lf 57729259986953) (lf 111063492804616) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389501035) (lf 972870983906312228) (lf 8389501035) (lf 8389501035)) (lf 3359067)) (node (node (lf 11142328850567594819598) (lf 7084369465202851627036) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 647241) (lf 972882535221231672) (lf 647241) (lf 647241)) (node (lf 16712130791) (lf 828755796904312874) (lf 16712130791) (lf 16712130791)) (lf 1080971122617221136))) (node (node (node (lf 13758603409) (lf 1135017068199903304) (lf 13758603409) (lf 13758603409)) (node (lf 94905178124558541550665770) (lf 9298023806540972556346) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 51133398278171) (lf 108858631045128) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105595) (lf 891820485338775620) (lf 2105595) (lf 2105595))) (node (node (lf 3959660571) (lf 9150422809263519252496) (lf 3959660571) (lf 3959660571)) (node (lf 12953526433) (lf 7896134317226884448332) (lf 12953526433) (lf 12953526433)) (node (lf 1990851) (lf 1098979474081218616) (lf 1990851) (lf 1990851)) (lf 3457325)) (node (node (lf 10805813393) (lf 1135007169977434136) (lf 10805813393) (lf 10805813393)) (node (lf 14497161414) (lf 122608835264582) (lf 14497161414) (lf 14497161414)) (node (lf 16040943791) (lf 891816085010481188) (lf 16040943791) (lf 16040943791)) (lf 3178857)) (node (node (lf 16174817425) (lf 8043681221830785957916) (lf 16174817425) (lf 16174817425)) (node (lf 133605361377491) (lf 122608834904134) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445145505848) (lf 891806191687614506) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 136352529055768))))))
set_option maxRecDepth 524288 in
private def p27233 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5f47c04f7385ca3dca06ec4d101b93d561718f5486530c341944f5985ca3d627b1c3131ec53e3e3588f169e570c447954f2d86223cb2206c5af08193c6e1888f1a9df3064c77c4f1385ba3c4a78fc3111e3d1e9618387a49df700cc77d4ed389863b4a0f8c2e903e10f6626a83d8837706440dd41bf832206fa0dec19103793ade1888eb6892313442484323861a0c8a1d1c31107450e76188839c87370c441cd45cf8326173a1e9c4d507a50f4626a83d087af13541eb425385ce094a12bc2e704ad09661738258880b0c4c202429f85ca0a7a14cc2e505310a5e1728296835b063c0d641c183220702768c06d1da1084e0c98212842f064c10b44078626101a1a5c30f069511262698448888f134c223444589a61112128c2e704a1095617382548437064c10d42158326085210cc1930431070e0c881c2869b0c3c1a64349861e0d221a2c30f06890d1e1878346873f0c441cf43a186220e82205c3130815110626984408887134c221430385c60c0a52ac57914a912662688498892b134424a449389a2124a24bc4d1092d3b161888ec49f070c3c7c14f5f86263d7a7a6c1911e993bde2698ef69e1b064c7864eff85ce3bfa7c6c0350e9d3e2e09e80d68db71e7436d46eb8dd605427c4c4af1ecd1d763b8875c8e2f1e7438b4f87808a05a265bccb7197d3e160f1806d037d14d629a86129f07013429b834c815302a405280269e473c8c7b6431b860a0c6a7c0c6b109b53c9e1f48f269eff3dfc209841f1a293dfe69684191a2d3df631784c30cd510261898408996f32dc20c8cb49ef70aec7bcc4b11ecd3dde3b981210dcf1cd43734f6782fa3d9a7bac3f709113dce31882989eaf3d5c64d4f718aee15d42814f6f8eda1e6e3ce879a9edb05c425884da9ed71a043448666881316bc2044f6989a617a419e84468813033c2044f678d62136c78c89949ecb00c4779432980660ca214dc2e505353d8e062840a9ec3134c2394f5f89a2134c2024f5d8a6a14c434d4f5b862603142044f598c620a6a7abcca1082a3292788c6b51e213d5635b83029ea70c4c2044f518a4a00ec2a0877d80aa1b463c386cb8ece1b422ccc09103bd14ae2958599047a13940cf86cb0ef90a76172829c9e9f0b94318829c9e9b156403981c09e971a7c2dc86509e93142c2a0457f8b0615fc2814f479e8e3a1c1af8e7c9e8f0dac1aa8e949e8b0dac285831a9e871a2433f86189e830b942d085a505311cfe3b3873e9e7f118426d4f3d8d6e19b279dc57105c202440ee42f38d460b6c0be82bd05e53ce635282f09e6f0c141da851106313cd679086b30d353a4e28b85131d25366e6cc850f1b351036067840c847f0b7c11f46cf8d9e1ce2799c44d08b226aa78bc2db1e2d3cc601683189e5f0c3c02380ad0699083e0138ed5041e0952796c06b07393cae086810907393ca62698ed7004e041c0b44f2787e60f844914f258e521c063da87009e471dac370c7ab0dc13c86316862b0a0502362a8858681130224007808c9e3f01ac1cf4f1d8c5e130c33643d589aa02b41ea4f1b80d60e8278cc7310edf1dc43b74f1782fa0bd278ac0311dd2009a789c629020a0a02788c5750d353c3e26882e50c761a6a786c5af019e085a785c59f0a06177c2e547a58a5a010c19a46cf8f4a1b3a784c0310272034a30dc5bb15d5185e30d86810c2d3c1e35a86669e0b38a409c8cf69e0718bc3334f018162014a77ec0c3004d3bae0418129026205a23c6c7970f192f862c6853e97bf3bf46b98e4f09de13a45ef8be1038e072c6ed8e29037e078c67b803102723baa77ecd731dfa393a77fc5ed01de095277ec1c700d2376a77dc4ff09d60ca61df83289df316b431d82189def17b407784449deb122c0a887610f561baa3cfc6dd0ee21e7a06ec62f0929035e06e801101ad3bce034808280070eac0014eef86223bba778cee901a53bbe2ac8073073d3bb603481e1037d3bae069801d1dd202e40414ee9818202fc0b44ee18a4e001476fc5410de73b7c37943d58b0a0f526b0c4d50b0a0f626aec1c91ac119c66ae81c91b010c9618683248cdf19bc33f86709d97012c013400783263b2a001c00700063b8237cc4d507a91b2e36586f88e931d9c3a4474d8f461d323a1c30d06511b0e3618742800b0014000852703393b9e3a18edf8f461dfa3a7c30d1dbd1d163a2874e9dcb001c00087818a4a0cca362c6c50f013b8e2a084e10b7d1d1636287449dc315241c44327861a0c9a37ac7a50de93b7e28d83289dbb1e8c3794edb8a4e150276cc0c501b53b5e07480ed004d3b5607580e7004d3b4e317810d09292956268838d07a9053e0a7814b0c420a0c329871b0f6a1e9a4cac2db05e5173e06182168b93173c27585c892fb25f44ca826d04c225ba4cac97d14aa097c4ca497d84d60974134897c9da3063c0f681ba9d9f118c230844d13993b361548a7a9d97030c2d282169d8f26cc22c8b149d8b042408683a09aeb39541178d748483090413c420d831e13cc10681ac9c2b38547628ec71b1a087c70f4e159c2a08ac10e82291add3b26343867f02160a6a763c221045a359a762cec51c2b3854112822f1ac938566bd82231c293b166b88e11044e38c2761ce2d0b1a38ba760c3f312253afe1f5891c9d7b011402481689d6f00cc75b4ebb8062036a75cc411083634ba75bc3bb0651) (q (ReplayFast.packedGroup 6 0x411c8148953208605ec7dd8b47115a22ac2628079010206241ea904507760e3c19d8337004e2d14083827d0c620b347ac8f3d04162b1c13c897d13aa0ad422c84731c5109f68228337168a0cac2c28a93038207cc0f88ac703420a941c08a771e7e112c072c0e50bb63ef4396418982f629247f78fd7152640d45638181059e3d5479e82710c56085481e403d947a05fc01e88ab115a412426a80a303ea07e45248ac700fe01ec03a817d163a3fbc7eb8a93036a0a9481a8f3f168e1cac261810d0dfa073c1db8bc902d23b5413c897d1bb900f60bf8a3d2096135405181f503f201fc03d807507d2222c4468a3915522224816857102fa3fbc7eb86ff151615742b081b5054a40d479f8b190e5a1ca4769810d0eb61c0438d83f503b6077401e814b029a09f40c4842f07ae1a0c34c8f1d02d204e476a827912fa330a217c32b066e10bc58a4fef837e15f47f7504ba09228f482383e907c201fc5825049947a411c59883db00fe2c72823d04712a60f8c598504787e60f8449b50458b0a02b41eb5043a086254c1f7891ea0870fcc1f88af69dfb055c0a080811df9402e072900aa0830a940da8fa8a07f00d406c503d94922a4c53b81b5055240ee1028dd4a0730a0c8198994a06f05f481ac1b5054a18a40828f3f050640ce38e872aa05b40b458e4ff987e6239a397cff906311bfe0fc807f163a2a2c51c8aa90df715c415281b5039e1bec37f87010e5e07740a38f74947b07f451e4fd99e4a07727ebc2cd1fb12a360be8f3e947b1ad40fb81fb147a243c473817d1fd624dc04e83db125a13142c8868b0cda0a841668f3f11fe3f5c3944a3d87c60fac0fd81f70d6a28f481a9033151a18c4166866d098a1ee458250358f722aca546c7b9151928f63dc8a3ca06702440bd86b5054a06d479f87290e0207742b685909f7712fc7dd5031a06224dc1ef891ea0630fc41f18adea05f0f6c1f583e7122940b61f483ef15a940a6814895307d224b2815c10b1eb140a61f583f31639409e2d28fd4a04b16942e550238202129c090502182b63e1414e50038c52400a802c0ff0c52128c14190050245405e80b81110425407e01c819ea02f3c3480b8214a03b155c0e0501b82d6048280cc61f0ca53ebe7d78126a02f16b424a501581ce0942789c2051e25403e2578177201d404e0618212a02303bc223500f88c63b8e26d8ee30ca1053e0da814ea01b0c4c1888492a00706d479d90030505402e2ed823ea01308847895007871a401a798cf310239401e33f8683092e056c37c46e78dce048a802c6e50e45400e38e8702a0031b6c3744fff8062020a7fec15b092d3fee36287749ff315047fbc6c50e713fd62318f809fe73b8c26d4ff185763f827f7c5590df13fb6299834a9f3718bc7cd4feb8d6a1ee27f4c33b07a53f9e27484f90b953f963368fe38d1616423b0c7610ed53f864ca81231fbf1b943984fdd80f63ca2084c1070212009a7edc24b042d3f660858f4e9faf06d43808fce9fab146c2e54fd38d021a243364fd18bca1a6a2d4c5a90d353f3e2b981dc9f9b155c0e14fcb8c720a727d0c2bf1f413f2607f862105053f1e28d83269f8b1a947e1c9950ca63f063ca872a9f7f06d41414fbd8eb610b27ddc62f1f7304347cd4fb780660c927daced504ad3ece31d84989f63176c072842c842318d40878211053d3ebe3718fad8db603e27d5c6e10dd51b9e37387b09f53041431482829f4f01e40dd4fa5871a124a7d1c57b0b213e8635289949f3f043424b4f9d8a6e0d2a7cdc38d092d3e661c683d4829f1884329814f0f4e1c040ee4f97871a3e5608b863b092d3e4e19b83d29f2305bc7bac6af13293d462b681dc9e8b1b543984f3f8d62265279cc06b01153cc637086d89e231b743984eed8202187c7ba44898c3e1222775c4db0ca63b8e3ca876a8f7705443bd47b98af216423dbc337088d1ed635184b709b51ece06785af04311eae006801901b51ea60188eea841f0b9c107452b8a123b8a0c4c1890a551e8e1af8f508f3b3dfc68f47978d523cfa3c9c02d1e891e063168f108b330b842cc477185b63ce23b3c3051e611d8e18387808e6b064477642f585b60bd20eec2e103b90cd61838334833f06240cf419b8312066a0cec1890339077e17081de83b30b840ec438986120e2213fc2dd04fd076e17081da85e30b6c17842ef85b60bba176c2db05d90c661828318862f0c1418b431d860a0c721fdc30b07f50cce18383328ddb1cd437647338e6a1cca392c7350e491c6639a871882a31dc40a846e58ee21b92393c7710ec51b563b886d48dbb1dc436e400b8e4e002a369c7270da51b1e3b386c68e0f1e4c38346ff8f261bfa3abc79d0ead1c3e3ce870e8eb71e743ad47958f561ea23b0c7ab0ec11d563d587548e3b1eac38e470d8f561c3237ec7ab0df91dde3da87768d931ed4364475f8f6a1d7a3acc7b50eb11c6e3da871a8e271ed438947918f221e523a8c7970ea11bc63d186f08d831e8c36047538f461d4a33ec7bb0cf91dee3dc867c8ef31edc33e47778f6619f2272c77909c91dd63bb84e48de31dd427246ef8ef613920a8c6ef02a11bb637881508dd31bb40a846c98dd20542005c6c900151b1e363800a8d831b04005427d85ba09f2140c2dd05010a0e16e828287170c241c5438786120e1a1fec30b07f93e160c88f849f03) (ReplayFast.packedGroup 6 0x636292858d06b214fa001c74500022d545ad8b6b17f2000c286818d20c21a6434382e905c60eec2c882010162153c0e38bc50a4a0d7c01d858d16bb014c368853e8a9f1d14000850d16d64184600854f180a14941af803b078a1b0c1994b5b800206345b583bb17d62d925aac00316b62dac5fc80010e8a14340c683a520c22f8c18c8b5d16aa071c5b24b5d96d62fe400087450a1a41847638bc5038e2f3a5adcb6b17f200045e181c717f9000e000802b005e1d140c68b6b20c22d6c5ae8b6506b20eec0018b5e973b0f141994745982600045b581c717f22f2a001c3c500061d147724001973a00040c68b6b20c22ecc5d38b5320f20d7c5d28ba9211540f634c868720792e76844818d16d641845fc8bb3174e2e945ce8b5306b200ec5d4508d8a4a14fa845cbf917392ea61d283bb17522edc2a483c500c61d8c3a28388a1132ecc285818d074a2dac8308be306321ce436287410da61cdc3618ba716a641ce01d852520e5421e8358b4ea10b168c7a95079805e41e2841c139011542065258267153d070e27c81c2a0ff00b418d86cf00a5417601687410e721b4c362805504ce3d225fcc2e505ce0ba45bec1bd20ba06ea0c6c18d16fa2fe4286850b17492fe65fc851917652df60c68b7d16d541f609e80d4a0f7038c545879f8f3e03e283cc02d16a541de01d8054a0cb13e42e35063801a006406c4b7d96fa0b941749075173e2f6c83284f1038e418a832c2e505ce0ba40d68017038e419283ac2e505ce0ba4838c215042613cc5f3c01903592f8e1a9836b16b92df65be8bb3035e087c5f14b7d96fa2f9c5b282e5038e2fac7a68b5497d71a3c172869905ce0ba45f584f10ab606b400b81ba97d70b9417481c7037a2d525f3cb5316fb418417282e317ce2e9c1118b7d20a22faa5f3d0610d321a1c1af8be7174a2edc2c8837b0b1a0ed45694be797ce41c2839c76300a60f9429f507185ca0b8c1118b7920a22fa25f3cec706be2f9c3b34ec7805614941af803b05d20b8c3a087390da61b14029853f016216241004be7876a2f3e17282e304462e448288bf48a9f00ac292835f00760b9c17186cd0efe01542a0826d0be209e45f343c385ca0ba4183c55900e6070a0c6cb6b20c20b9417382e9177a139c28284e909d6146c0d68037002e00640e18ec7031a2ee460d81c717a1063617282e704360ba40e1818d173e2f040e38bda831b41c40c68227176506361838597031a0d3c17282e90386149483986c30de2153c3b18bcf078615241cf8bc6a0e70d3c3bf853f044e16345db454f8a4a0c1c2a75071844e2e9a763cb6b177a0ba417384e7035a0034192454f8d861bc43b1854f0a960f0c1cf8c0496af089c5ab40cd9d8e03344d6506f8a9e0e22836c9b320d341a4533506b80562d9a763c42708ae3b1a834c26304ce2aa24a4c94908b2232a833c8b704ca22ea832c1bb1781418e0de8bc0982f145c60b506185ce0ba482fc537009a06b282ec4f1002e06b282dc5f108f1416628d8328a0af168c2e2505585ca0b9c802c0cf0b5e086a5dec0330e851c26372870897770b94174904a9737169410a4b6b973640145dd8223177a2dac172905385c6414609c82d0a09f0b9c171904d8c1a09e2825c069037541262f88278a0870d7c292803b066940f62c8903b85d20b8c100503588623d6a816c0c501b1401617282e720262daa7b1c5a31ec53fe615c8770923b24741f983e11229247648e83e315b93f6e27983491f93100c22445a98b5a16a27e1c6210ca53b2e0b480c91d953ef62eb80e302ee03e436b8759085a0cac1bd4f77822e18ec24a4ee38d463b8a7a2cf4505e93d6607f862105013cfe2f582589e2b0b1c0da8fc89dfb1c5c38f4adf80d2064478a427d84fa0fbc1f08ade9cd70fbc1ef8a149bbb0f845004bc982e204042518f7709b52d160b8900496332c6472b85f71d692c662f985f91cb125064a089c708be26924e6ca9308d6273258ac0ef08912bbe0bb80fa95272a4c577846d133d2a4e22b845913492736234845513992a2e2eb85fa819b11b476340c9819a03240b44a3d896612d424f8a2292cf259c25984b712bd259e4da84b512cd28e6235846315d125062348461133924de25984b5095a287a47fc17505721a9413482f091cf0fac1ed893689531a9430f84a91f8522b6172810b02d12236085829c911704341c9849691130f8c559442b82b60cac1e5842b07ea124a3f1c4af0bb7118c7b3442f841a3f6a13ecaf707be2cc20c4c6ad0ac6187c2508652807b28f401e90292086411c7dd818904fa0fcc4a7842f0fc60b3c2ed890e8fc706241f9803d147a40a4821904704fa10bc47f8fbb129e131415485db121e06047aa8f3d03e609c4315862d1ff223d410a81bd0dff06d481d45db91fe0aa4356817d132a40d439488e70e3616141ea8f131e9a23d42b0c1a103e110be7dd894f0fc6131431882cd02163d643368f3d0d06243c1eb8337129210344a082b5093a0fdc735427d831228f401e904720523eec05380ab015a3fe42b883f302b6023c26287e10fc6253c13e88ff059a3bf47ac427d836a18a408281dd0e061c741548282831328f401e904720523eec26288ab115a254c5a3817b0312056c05380ab015a292413e8efd1eb22a4c0dd81b5168212741548dec84fb0b341678a93206a2b1a0c4ca3d007a))) (q (q (ReplayFast.packedGroup 6 0x2c82c8bfa80bb118c590405b89c6002c5fd805b20b2303a02dc00b17f6138c5c78f8d074a134c238837517fe016c5f9851b1ebe302c346868509363adc60a866d1806192c1e28b0680b72e3c02cc13901ad010626b8c0e8017138c7af8c0b09a2002c20a8b8f181e01045f98665027901065da84e31ebe302c0058411181a134c239860d04522f92005c0411fb2002a020c5111829002e00580bb171e00fe01880d880173d8460c831b0e6e05945ff84e309a6112c3a98f5f18160c2c26884d500162c8c44c8b3507fa025c197859b0d8200fc020805f00c20172020c4e31ebe302c26884d3166a10a404d80e309aa2c8c0bb8b4d0dda0f1c26c867c807f026c26884d3166a038c26a8b2302ee2d34607803f0dda1dcc7c083e307c22ae449e81ff167900fe26884d500c2300c1de8f2c80173d8460c831b0e6e05945ff84e31ebe302c005803f08fe120c6078c03071241da01fc3c5013605dc3a986c309c63d7c605830b169a300c8528bcd0316025c01f83fb09c2164c2ce833517b201642cd80411de9016626984a109462cec50c8fd70432030c5c7403f86160fe4196400b9ec2306418d873702ca2ffc04d817709c6134c39d878d0e9a1b0c3a08f5f18160c2c5a686970d0a134426a8b21111e038c214803f0d820ccc02c810309be14a40058c03214a0e745e6805b182a16440a88b25077a163c607847d0ef5002e081809b02ee138c7af8c0b06162d341d3848100161bb433e8c150d5a1a8c2b5403f89c63d7c60584d509a62c8421483f90136038c447817706162d3401f83310de2151c1cd86ed02a21d9424585491829122e3128b4d1806122c85284d9179a15343bd439b89a2135423f8483181e300c1c4839a80bb01746014385808614b4199416589c6134c239860d17ca30640b2869309aa3e0c5df825716c600e483f8b8f07c6001c8538a68865b134426a832f065a1b043788059070a151c1d18c029ec3306418d8c0d0e6e1d4c2718f5f1816026c34284d30d2611642368b390c3241e41fd859d17b22e3c7b084e2a0f3138c7af8c0b017a2e3c5ec8f6184ea001a60cc4d3069e41e42388c0c89c7138c1d28c1917f6426c60a4b0789a213545978b0708f60eec60144e389c62fec60cd0ab181e3d8460c86970d1a1a1426a8c150cce16443228b2707c22d0a83ac4eb0e853d865c78c1920ea302c20b90ab181d138e60c90ad1fb23d821c4c483077a300a02ed0a51799002e02e803f0712138c0054f61813642842f88f6108da3032850cb8f183242842ca8515063a1cf43c885bf215e303c60a86471f162fca857c645182942b620c90a0a1571a3434284d1077e131c264813f0cd142a62a483b108f60e1a853c23917b1429626884d500e615641d150a38b4a086284fc6650995422e00b808281371344845809b0c7a132c09d8b8ea0f30da45b1409b8136422c83c84d1213e26bc4d583f72143302c83a8b8ea13f134426384c9182a1a34342909b17f604fc82c8668a13b13a43a1509ba0ee0ebc601508f87b60f844d849d393520fa44dd409b93a62e3a04bc09701361b024e9d07909a241d4605908f13a60fdc4e4508fa116131406b508ba116303c26884a1211d425614282d2a117303c26890952116274a84acb8f212a035a84cc28505a1425e12c8278a12b04e4849c68d0d0a19b2848c0c301b1423e25789c2a11712744e450898b4a17327e7c09d1f9d41e626984d5137241e41f181fd118941e626984d513720f844e54fd9805e2ed22b9c09d0ae63f6283bc4d109aa3cb27e0c17d0d62187c25082b91ff23f04328507589a613442034f5f8b463d7a203c0c5080d1036189840c827b04f426547458e821b4c39b86c30e89195e3518656943f287c2508a1aa0e718ec08b829c9f3b01347ce4e6b895e16dc3cb8f6f0bf537767358ddd13f5419635c8618a0c33fdc29f494988da252282acc21044e3072828c2191fc313e40e04ee5850a3d32763c6b90c223016348859098030bdc1694beb8c5e12425f1c46d13552f862ac83a097b7043424c4bd588f217842384bcf844e33a25e3c527007206725aac52506be2d525e0c6310cd12ee6293901e975314941af854097430dc45f04b158bda2c525bcc03116f2036a5b7c7a10bf5000e5b78002972305bc7f04b6f97762dbc0e38b90973f02f42ce83fc971b18342e447a18e661e82001cb6700062e945c68bc117462e845cf82e705c608945dc904f175a2ea45e38205054629425e3cba5174608945dc904f175a2ea45d182e505c60ad453d4ba98062104420d8ba8978b1aac2fd8bc38f421ccc17a4bc185ca0b8c168813916cd2ebe09f82d0975713a48324ba997562ebc09d8ed8971b2e7c5b382e505c608748288ba280072dac0018b8c974f004400e8086973b005c0434b8380222de600e808a96eb099c1378a5096d70b9c172901296b700e402a400385ca0b9c809800320aa0b941738b8316b610645cd8b9496cb00045afc19903612d6e18280010a4e0b9c1718b4f00720dac3c987370e723b74362819f1e9209842f8827916e9000e17282e720262de2000c00100062dac83a8bda8e8b0dc483940018e8a0f0c001800116d6071c83a8bc08e8b000c5b590610e8a41d45ea474580021d14286818d0efe1b0c3a283590a4a00045b581c717d62fe45e38b5580762e722a7c35f20ed) (ReplayFast.packedGroup 6 0x3fcc32b50df960e2c841af9054a08709cc30940618076410c0308052a1bb193c33b85faa1b71a0c34882770c2543661658218a1af1a8c25784da94ef09bc1318a76911f05fc44750d581d2102a869c15904b143460708b80a19f125c24881111ea52cc659883db1639327678887f8885b175c2164b07960e329a590cb2119393cc60b58f3101f143367c1837a9b1f0dac1af8d8ea197116459b4f6180763d8484650c9852205a2800d00101f1395606581688c97192c3238e54a18f045c087840aa18b03bc12b50c386ca322a860cc8b1d1e0d5474c50bf8d161a0c85ec2cd0cd942ee6578227197d3f6e0658fdaa033032420546e782021b9c80c5055a0aa30ca092c1250286049a85cc149024142de1018232a16b266454a826f15a942ce54e8a5d04c6268a858c13f05b142be857826d04c222da857c8f504be232a856d0ad04da09844bd50ad94ee097c4ea50ab932609b456350a7877e0c923d2c0670f49429609f83c0a1432c342b18b10a137158c2b28ad6a11712fc333507b9fee27542318b40a0f32a9c1ed8ab09b23045c14f46cf9b2236a46cc83ad1b69015e3678056a0c3149c5e3905d8de614fa49ac93507b624aa808c3e31561403e2dd84671a793fde236846113893fd62ec8b889fe3012c21c834a9fb70a1c10c4a3988d611b457b49419472250218bc31700a53f66236848a9f9316ec11a47bb8bb203843dd4fb98c1a14727d7c00d21151e9609580828e931bdc3a487a49f43019c095808a9f3700ec83f4f9181f2052408e4f81827e0222740c35f06d63a0278ccf811e322fea7b0c6d100a53d7e2fa8eae9eb300740414da782d63eba6cac60d08f136466d38d95076236426d3c3af0772369a7a4c02d00a63d1e36787669e5b16e41358e309e4b01a40434b7982762de277ac0c7042d3bb6016836b00722f1c1858052800b149c1b1853f0efe1e1c76e873f000a0c62769c3631e6d39fe830831883373b7411b819a9cd71e642fd4d2380e206fa66fc45d20f5083e27f820e973f17945cf4ab982f22ae2197c50f065d2e2634f8b88885f01242174c7f8d46403a50cc0cb14311dee0b8877a8b2b128c2ca418d8a0e063251cc46d147130662538eec97cb14645f24b4981d62d2260ac2bb1f21303e2f28fc8981b0acc7ac488b8982222a605c16f1f41300e25f8f9a97ff13047dc4793860a1e4a5fdc6b105dd2fce2688ed297cb00bc18c4bd9832606445e6c2d3177f0b645dac10b053d04f6285813c974300cc1dd8f38973f140427f8ed7004e0cfc2234b97893a3fd25c9c391014e0f4a5c7c5ed20212e262308e6a9703176411f4b6d9702246c1f18ada923b2db448e4b85821a12525c0c3f107be24ca5bfc6910d1616c47b84b778c662dda5bdc04b068d0d467a38c7b06a231ca5bbc10d07fe130424a4b73803203a47ed4b718aa20e8a5b6c3f107de0f7c49a4b698a5e0d225b1c6990d22134c076844716a3011c0b4492387ce0fc41ef8922969b0fc41f783e712552d260d38256966b117c23589b6965f338c1118ca295730bb4792859894d32ae45978a6906b231da597cb2f15730d9455c4b2f94d231ba591c35b1b412c8666f82271a452c1e67382271a8d2ae61b8835b1cfd29a61b1835118fd28660af815d113316a410c488f89aa028c0b447f982ea03e23fbc18f061e14dc790477b8946136a3b2c7f70ff2140a3a5c16f02f205d4459458f88ae163a3a0c463096234da376c3f7094e34ba349c20504651a362ac8073098a130c1d046858afa140a335c1710d623fc2312c06903811676341868b0ccd166e35986108b2f06041814595820205c4091458f8d522a2a2a6c51b177914ee251893c8a5316942e344e582723d92271c3e300a5122e3548bc889072c941f1893e89030a1416b447f86f611c223ec2cd0cd510a609c8ffe87fb1a5c342859087f71cec1fcc78d0ad50f1e09d80d6862f0674185cedd0d990c26061803e840f00e42a086f30339025e03481be80c31b4c3a5405f964612bc597400b97262da41fc8207172e0f1c1fe800b16d214340c3805f061213943c6830b00c22dec8558b8b0c8a0ec404b430b96d2061c103800b0a1a0ff402f8b97078e0c24272878d0eea1b141d5858d0a7615ac18b864516f642ac5c542078016081c03083fb0a362dea103c3fd00162da4286818700be0c2c274851b16f60c14017842917020ebc18c87371dba1bc40e38b7103962ddc39a8b6d00d207040df81d3050a2dcc103819a8853134426a806b07450ff62a4854b170242945b843fb869e01845bd833380660c9a185c33316d2002c34b868509a213541858b7b20b22e2c1fd8b8108f616442c68b2d15e60f1426b8b7f06ea2e221fdc4d109aa0eec796430b86160fe65c090a5038e2dc2185c1870a1a017c185802f075e0c6439b86f10b261ce43628f490be2172a18bc4e50dde1e3439f856b0b6e0c5a1e3c4d309a216542cb8b85081a2dca1cdc13905b10e26134833581f23c44178432d865a289a199cf5f17090cc67fb8f48865f19142df432d89462d2218dc201035e07c20ffc01d001e036a0c5c3c5070905962838ba0827b0dac3b3410386d6417205dc5270a7d026e0be86b105ea3c647c040978b1a15aa030c36b16a1017e26984d50a4e14945b68f8316fd016e23d8b9e8083169406182188017016c606804109c6)) (q (ReplayFast.packedGroup 6 0x1e7c4a285d708ba1ddc3cc8f750bf51e7e31786310d12231c23681770d4e24f42dd879f11e603bc77f87b3207211223bcc62f238a242c4a686a711ca15c4318861d04e21de281cc3e107de24cc19b891a9eeb16ec49e4779918e23ec16e88f30bb2081486887170ef11c76317826d118d051e15281b50d5e15c438e81dd028e052c81c471d8e061c0438e87290506050c7ba51c585d61a2c33f8591040144a6187912895931ab43518ac8885f031c21751ad8a3246b2868c26721a143f62f690fc96e717945b950e78c5e439a862c5ed2189303e0748c0e911718dc445502b859a40aa765c30f1d953ef622b8fbca387126c04d51298a5e140a767c6a909b52ce67678b3908da44a279cc3bd1e7147061f783e707be2c0a8dfc337171d1e763ce8f7f082234d21eec3dd15b103ee07d8f1105d946f655282bb141146ee65584191941432e86589c5089a272a865c463219545fe89089a2a0df45fc569406380c641ba697c41d082634ba8dccb0d07c22bf228ac5151b7546de6778cff083233d28dac3bf0ccd46ce33490590cd946c634586830652199a8d7c50d1d6932161d383b5190946b6288850b1b7146ae28685130a323a3a8d4cc2718521064619513d876a44f28d3cae707c22b628d0d1a110e2118c3f651959312118c54c42a7854e465280cd019234b0f9c1f78886a34715f478d914a95bb0f6c56e514fa29e2b528d0c87110ae3dec404519f9a360d946175157a2ae31441b18c54a2af0dc48ab4e619cc231a41b18c649cc30dc41b28e608fe73b3c3f9497584ca25d20f7c1ef225d46761e4808c913f36646fc81c51cc51fce3f9889e80af1d9c01680569cdf07147374f8783263e1a8b1c5af22c5466e361877f0319313662681c71871465e8cb89ed055e29e28ccc4a31615465e15d82a513c9465607f8b90a3270fa41ed8a14a323099c527518f84ce1e7a8c6cb0d0962283a8c5ca0908c6257a3f9c46d0fe517f635585fd05e946262b286fa93d30aec15289e8a30f004c00f808aa30b06d47e7501990da0fa443c46978d321a5c80c51839a5e106468c51818d5e0bd28bfc3e1159545f6132826f12e545ee0c781b0a2af0d946fb4a97a2ae0fbc1f08a96a2af2a741ef8ab0954f2a9c1f79156954f2a9c1f38a9ca2f30fa44cc4b39967211644e35177871a0f4a8bac46d08c244a28aac07700fa3b528a7c46d133145261bd8e67a29e0e0272fce5f07660ea472d4e5f9cce0e9c72f4ffb861e0c341bc4b318d16043c8aa829e903b45245984725903a3fea38cc70f0d2519f616e85d904c2081433e87190e4a2e065c08149050145ce2db8461095e3b8a47fc5b90bfa23fa7e0c5b91f811e861f18a968bfb1e842fe51718f662c52021c043033d0cd622e83349ed33da4281516f866e11228b6c2ab055a27da030d055160e2c8486f80609ff316e434f817904d63fe43d08a8aa2d70cdc58a51698f2a19328b3d16712193e1e8aa80269d2b1a6434b8e951f0e06b28b3c3e9120545961368988a2c7033c2055161a2c2243c13688baa2c309a413588caa0cf40bc491891291eb0fcc1f58aa691d323d4833826f04ce23a247ac90f1196098c47a515f8686013a7c8c16b1f2145760a4913aa2b70f7c49c51598676013a890c3ef2241455e1f48a94a2ab1a6434b80c71ca92f7e23c8bde85e31aac178515388620dea8a8c52f0699453e19b8472a29b169410b514b81460f4a8a4c3e907c22c12561c9f517922b0a8a3c0a1009d3a56024912a98f73a541b8835918f53a56643835b1d2945160be817102ee256a8a1c4a309622b928a0c52f068944fe00d8017001a069c76a804e99bf1aac0ba8cdea22f1c343954447a1f2111a4f5c2a3056e0ae44f5433581c60cd27efc6af15ed049e15b91171fbe049a83cd07907c20fa4551513d8a223d22796c2b91e5944ee0b782b7222e44e67ef811ca2571a6434586970d0644aa89bc551073d44d6033806502d144ce0198082a263011c1a4512f8aa606fa805c205201544b60388168a2573d740d6512988ae2702893c00d002e022a892c69f08da12cc26d44bb88ce1aac13784ba98ff18841588c7ea21316e43549108a173154c0de44bb857612ec85c475d8eba1cc2891c0e30bae43fe233826d21fd44861f0899aa23f1a2c3418668a23b099c23681771f5a0ad43968bfa9f5b03847d6511b83260962811c2b72045446600d8348a22f05bc15b82f0a1db12bc876511589e613e42c350b982d60bc439687310db61b9485c479f81c217643cf4d238532348c14d5111a22209625b7c26f11fe16e45b7511381fe0aac090511182b20a7a887c337088144360c7819304a5442e2a98096a17342e407c5109a1e6136a342c5810d09441e34f85b70bf543f607790fd1629441669984111a39440e1348334a203045c16a433582ea0cd287fc5bb0f3d43f62d78258866b0adc19a50fb888a11040768348a1f30c4c1878440a1ef064c18985af0a053686096808a8ceb36841aa8d96888f3b5c22346018b46172a2fec6010cea17f287ac0af02d143ce3b6876b0f361e542fd86771e9543c61668668a1ab111c86a8440a1df01b40df461b8c362bea375c71d0dd543763cd87950b724372876c2b91e3143ae262866ca1d304342608496a1cf130c7cf479f8f3e17ea872c2850379438e00e8019015d438607782589fe7) (ReplayFast.packedGroup 6 0x49f6187831124e149ee8a5885c97ab11c45ea8448a4f30b04090527583ea49d27e1ccdb22d90b7e07082df1f56406a3edc311062621147d988768faf158c7e147c58fae12c424e87c5201a1f6a93bc181059e3d5293ac1f324e943e62f090f8a4eb07dc3e6927510ba0f9443352758b0a0c3c18880ad07b149ce0ac81550281382e18783110af20f626dacd5d1ce637b40e38d869abb382c6ae8db49c1707140e58e0aa01b043480652718af20f42450c46d08b249c445085e1112d49c6225845921f2225a6b0c0ad1ac149be225809aa4db07dc0df526b845e35a2934cd051a1611ec6835267a1461ecc06580dca4cb16ac2025263a4c608bc8b652639956089464a4a1b893e12d42568a1aa4c31acc2388618a1eb44d487a525b8b7a118c92d525f9a7a328c1138ce2a4bb08b41148e70a4b712bc5c050c98496432292cc6b30c31495e8709255819e3bda926c4bf01b9294e529825f2499494e22690eca4a303a492251ad8d221a0c30c4397814e0e5a8d5d1ab235a36642838d96a49f17042e185028beb36bc2fa8db29ebf3d7c7564ff38d763fca4c0c997055a2602926c25d1325492e6848d01083e344271fc0e908892f0635b8bc09c6b38d42098e3e94a725ec1348a52a493347c20e8d18a48f06fc0dd8557053549162f08444813f028c04f839e88070c3c19e80e9080500162858004880711142018502a487142c2938e7ea1bb35dc2f98d7a931f43744c74397872e1be2920c3e3137548fe3d98efea47b15e48a8523b8146481a870c5ed21c10cc61b58331027948e631c829ea46f14dc0d78eff03591b463688540a46b01cc2ac81bea2e3169c2054cdb844e08bc66d516d9a22088c67550eba2e23bfa5f6c6b7059e43aa183c1bb014e0c1a5d6c4e909f217325c3cbad17da0b9417182d102722e1a5ebd059028127ae4f5916d13c52eb65c38bad05ca0b9c809822317ad48ce2d185cc9fa313e420544d389a63f42918c5a9043548be77480d8a45b40ac14d86350b9948ae0bf8140a11f0cdc1bc83bb2295274e84789d2884b136c21287550ed548a6352810109562e42140c6770501489e1c990cea43718c479e512d866e452a88cc4e709e61732385c2ad0e15441635d921aa1bb43740fc88c2a1bb07ec1f989c4a0a706ec036912c9fe709cc2f186189cab458c58a4df584d609a44d94c119316097c5264c0d9bea347a28ac50b0a292ff62b2856916852fbe0c8911897d31ae413a8618974b0b9c0738e5515df178c12a476380060b943b1905317d11d8e5d281cb17f9175e8828d3a8b1f11b41f8872d0f361d6c36d826f07e61aa421680e30bae163c577850900761d8a5d8ca09096e2c425c5cbb11822072c5f7805917151dc6352826b0ee21cb486e872a97031a8c7f9408580660212385c261040a18842dc8b810e161a4a5c0c7130e362e0238cc205181a1c6438f4309a056042c1848140a4270ba42c1869a822b045490952258d761862911c5c50b2148863d8864e9fc719fc7f145c58d721ad42e2520b88f211cc19b920aa43f3bfc8b18ef6a417482c1eb521d866e0dea90dc2730b2d48663198503072a125a908c3372421485e2d085a317091ec63d887331329049e13481268f6f178423787b6a42b07e446943238a360c8a1a0c58106820f5a907c3110a360c9c1918013241d4766341868123b1484e0888026a423110c22081610d220f5a8e6d1cd0a05483e1c78502a41b0f441e986912417058422452098c5e12627fec3d107a61a2c7fe4fb3822e3eca319c6330c6e140a903c5790df1481605183d6a40700d419352018026008c06a51ff827e2e828fec57923f71ae42c851f9879644c28fbc06b010d47d62da86f0a0cf019403586f89ed30c3418f8f68a05f17e41b985448207149c01c873702063b7480f4acba0ce40bc1f18aca860f42e418386f8a3e717042e18684a3e30b9c2f1869a97c301cc5f051ed809a47b28f7c5e10c2547ae009801f010d3af675e81ac9beb326c1138cdc9b1f37d46fb835f18a119d68f58d8f0ce947b629b8348a3d7310461e8353187d4076146901ca3d316a410a461b8c36479e2de85b915d1169e2d585a70d3547962d0859f0d35048e0b682c702451936318829e894b187c252864ca3ab0af44ca4ee781c609bc358817d23a91d8e396875b085a0f8c8468ee70ec5478e370872b05d947862ef85dd0a05477e358817b23a947763598e4997aa184a2ffce491ca2106471b45d78bae11742ff51db8bc2476619b87b702c20f5a8ebc0e30d56475664e82f4885b038c22e842ca0730804056858520713c467889180a1ab18bc315868908de166c2e190d5067a3c825e1c6a904d62f0c2c751d38d66199a8e8c3372089473e1378f8ea39b007c1d051cb8b82166a8e4c43d00960d2a8e3c4e709d643ec86a840b00320d228e2c5330d353a9e20a84211d4d44660c781f0a0730f547a681f0868f011c1a34f75855a0ae453d4ecd82f22652663cd1d129f071c66345fd82f217f24a2c5a3080923ee15a8ecc91e713dc88c48e5856a0b0c550479f8c42051a3bcc1c91b111b9e0b682c70dcd0c9601a83248e3b18bc38e894f238a242c472863111f618b433f868904ee184c0de86590cb606d42cb893d11b212c41558dec8e3b18bc8e2890b03f618bc38e894d118e1a9c47285710c6223ec16e861d0ef2)))) (q (q (q (ReplayFast.packedGroup 6 0x3862140c121103609a43f4415fa1c2205a090c56f102e1fa4327882d04ce0a04090815f1032081486887150e1a1a4a327c01f00261aec13b81f90c9e1b8e2cb80828c9f15bc40b87e904be07e40fd82770ade205c0af8819032608143718d648adf09c43f48193031e438441380e30502057c40c8cdf04a6094441685d10d22058422e856f105e49dc40180ff04da3cc22b7c82d050204840af88190c421a7c0fd882b0c9e1fa40af881905ba1eb43d3875b0eee10b42b7832b07ae208a327c6a10ac6193a371c82b0dc6064c00f8191038e158c660882f24ee3ffa371c193003e10a4674412182420a060af82a910310486090882f0b7220b413b8121105e16e4416815f1032064c0c78cdf102e08140fd882b0ac6384c1168d6c8243048440185b30d6e0b3c93b8f7d1052057c40c827704e220b43f48817040a3c4c77e90d082431fa4090882d0236008c009826d01a60a0437182f719311b8e0c982f719b50a060c98cd9044e325a090c82502be206407f87e9050205ac258812085031b7c38d86e30e2e057c40c80ff0236008c00987e901a61f5c12d8273102e03841028281047d1f5e0c9818f19be205c12f820519b1195635087d682bf064c0c88d931006140427786551ee60a5c417815302b6057c16287ef0ffa1734405c19322da36323fec2e300263bc23f7c803058a064c011801301a61f7e66d8c988cab064c0c88d9310060b6c41481010046004c15082cb105e12ac30f87e901a6406c37287af105e14040c984ef032220942e685bd1b4a32ac0e3865485b7045c16d47d188da44223e6c20b053d1f1600a807b02111d561678f3c8e970a6c14b86c98aae025a27fc10b1b260a742d6867f042e09c42cb44fb88b221d227ac6030c121a6a276c4df07f5113e293850d0a810d5e34886830c210c4e2ef853886233dfc3ce8d3c861b0d441b0830c861f0ae4509430d86de0d5c63742db8326064431d829e82071264249862f099d02768ec87b880a31d2c176402582ea3c443fc40159c6a0052010cd731c9e071c6ed401589da005427a87d0802b13b471a87ef1c6a21ec0288821002a023c04e8e0b10dd005671a8025004220d427f821701c205dc16d8881002a202c815830d0552211200ac103002a113c80080fd0202217443b430d9c6a008441a810309fe009410b831320562fcc4228877020a1bac78942db9c6a21ec16d886680a338d40fb887a80431d5413a802100a207f41868015089e026c24d87c4861b0c3418784fa80a30c34187831100a222548a587df09f70dec364405187be38d443d4021a4ea008427d81bf0f9a0054186830f03f207ec3fe87df189a01441bd887a989b3134631401589da005241ec4b12225005671a87ef1ff638d48068e35089e00541878313107a2c54238507d8d72184a41ecffb20fa1f34131883ca0fb07e47fd500d87de13d27fdce3509da1f426ffc36b1bfd3eae35d86b9040120f60fe883c9e8f178c12b46c987e21f4208ec6c90dbe0472750c6a309b53a760488fab02453a2e16485969cd3178c30947559c6a39a2381c4230eaa1c0a73ec02d1e8d39a622784790029398e2ec82650bf50e9e1d38ea09c97398c1d38e689c6f05d48c04e079c0e36b40e38ea89c6b0c34187837a8fa31f441f183f310de49f443d4e218d521dea6d2cc931982089c66b4d93859221f2450c2b904d62fea44bc2f71a2121d607187f890e705dc89242db857a113c7b3849b094212dc43b900d1015040e16d82e102051ffe8b4876a8feb43647aa4765881e345227ac30f06220f848a5886e89db0c341878a6888cb0afc914445b9c6a107c2088e4a889f1194276845b0fde113c3fa445b88a6116c43944ed88963fea232c7ff112e112c27f84ed09f613d43b284651ff621d23ffcd93089643e43ff84631141364e23684610fe935a630f86a50ca1349e0af869a99bf178c129487d82160a5a3edc22f1a79040e93a8820802b0c3418783510029036e081813c802b3fec186830f002a39f46398d930056036c0cb87db1c6e3a74134826b0f463a1a3edc30f06262c5443a827504e221f43e687ef0d5605d4891887281b70c3427f8025106a085c7108227040a3a2c68b80db108900567fd84ff004a0c441898d271b4a36ac66f8835042e35a410287db108a11ec6d6927f1b0a328c012801520f949fe6b48225165e036c6d94cdf9ff6349c66f927f1d3b3fec3e681fb03f23a743e84cdf862636ac66f841910e5337e66f8d7297d3178c5f44d279ff6349c0fe87d124fa0f8c4374d279ff621ec18783131a4e2c5443a8e9d0fa207e43e687ef24f70ad43578ea382ea038c1c44e9d9ff60fcc43d4d2789fe009400a82171a4e03646714d2789fe009410b883509da0c441898223040a1f6c74e925f1a4e3424696847b24f634da74ec835040a1f6c1118227004a00541888313250239c474e8ea308f641f47555281906a081442284ff004a085c06dc4ff004a13b400a85cd2056036a93fc2690fdd49ee33285cc99bf096c1878313162a09d4138887510fa1f3466f87ee9e8f3d1c02a452d8d1219fc30a40438a5a010a904c61318331a24334486783f61f3242ec311062648223cec44b0f391f3660c886724fa21741f181fd0f99053e158814e98333064187831107c249ea60cc3f30f991d8625b81710d46113460c876109b5) (ReplayFast.packedGroup 6 0x64404e8f7303ad02560098193032202747b9809500fe034c15281d783fa051a069c1d7012a004c03f81fd01a5075e0fc8094830b0fa41f0888282a3028c37c414790a20fa442340d390ca0fa442c4095828e0a8c069809d012a1ad400981511e3a218a0a8c0d3002602740c88151098a20946ae415182a2034c1f5885882a3034c0a382a50f95051e04a81fb0326064404e8f73056a2102069c1fb012b064c0c8809d1ee60aa43e483f310a1004e04a80d30326064404e8f73024206d4402801f0026020c8c38147151a07e442041478326064404e8f730e621b942ca884f0c5e12fc33686b5200e21441f0884881a7064c0c8809d1ee604840da8802817b04840e98200812b064c0c8809d1ee604842808023030a063c06987bf02462104386815f151a36fc6ea8d5701621ca43808fcf109207f4428857103ba026404a83ef1086313c01580530d9a1b0c3608385017a379c6f483371ea5048e0c98191013a3dcc0fc87c907e607ec42840d382be07e4069815f055e07f407f9187168a048c45288630d5a1eb41534123832205c404e84bf1bda12c442f91391519034e0af8193032202747b98827032204840fe8811031e36fc2b887bd03f2201c6278a8d028e00e439486270c46034c380809503b9034e0c88d57032637540c78dbf030a37bc62785270a1a00ac37787750d8e1bd4104901e813b007c00981230106048c04e81d702a2048411c81b503fa034a11cc4b71009034e09181d70472054406981911be2158c3f7414b8f960f8c42d41238502034c09081d3032208e403f8123036a080404e849b02a214040a587cb0942135c1f188631bd6216c08685790ca9052e0908123036a064411c828101a6074c03f820102a20274310849b0a022a3439487010e363f3c8208283029603f40ee856d095e135c6f588911136195652a838d07a2055c249903502810a060908123036a08e40c88df1050247aa091c1d702a20274257884a813b075c11c815101a604840e981230caa210434985630ad22144423807f0f923d9c1f183f108962124421809d0f7221347d5845710a51a4e09182391ce604ec6874655824608e40908191036a37b40c882390242194e0da813b19890a060a885690ac601fc11ec1fd110d048e0eb815101a6048400f80130246201c4028621028e1a4c408412383ae08e40a880d3024206443298841036a03fc78a8ded0e461c8438d86e50e0e1e9c09186550f962194140823c8ca708e40a88c0b0e621b94092428180263ce491d423d9f9e216a0ebc19303220a5c08582db02a2075c25b823c83af064c0c8829702160a040eb81510d4a03f414c861d05b608e45c8865303fa1c52329cfc502ea1f9a140c19303220a5c085815e847b128440741d78326064414b810b003e004c04180d30326064414b810b100e054416d886309561b8c41982990c3a08e40c782df04720544069819103ae37c42b1823b83fa21920ebc0d3024208e40a882e10326075c0fe88650d42158c3298e1d047a1e9a11cc15101a6064c0c882bd058e0a0443e880682a3034c0c9819110d6054415282bb10aa21f440a4151824214040c984ef0322054442a81b51baa355c1028227107e37cc3ef85c682a3054412d80d310d6064c0c88297021603f440a816f22720bb20eac1fd115d054609080d310d6064c0c881d5036a215414b86e3021603f441f881502de09740a8873105d90756069886b0326063c0c88dbf1baa376411c883f0fbe22c4137880082a304841708193031e064412e8e111b8a376411d81d502a11fae1028836847b08f43bb47df8326063c13a8cde80c71d44031470582fa05dc3f546e38326063c0c88299052e1a2486942df9b7e35340e38dca81a707e4090819303221eec38280d303f620ec0af8d931062158c15881b51be1057e00f80130105034e0698501032613bc00f80131c2a171c35d86e281a709dc27785010b8e064c011819100260b7c93180d31b26057a16fc70504ee13bc28085c705be064c0c887df1b26202c2dc85631cf5202e090819303221bfc42947df8326008c00980d30fbe202a16fc1fb0fba04840488193032207ec3fd88ab02e61c2c42882db1b260a5c452881101fa12ac16282de8e0b1f943dd883f03f61c1445747bb8326063c138825304a21a040aa83028e0b20040b988291162048404887bb0e0a21523ddc6a7024215c4170819303220a6414b861d01fa1eea382c801105222c409081b51e761c1438b820521a120a60c98023031e064400982770d76165c1818cdf1002034c0a9883f052e097c0af8cec904f0aa4401c2c11009057e16182a910a9048609081f51006057c1f181f70fb9209624e885e9047008c00980d882bf057c0fb88929043118486b481b8c9a0b4240cc6b50b21205e3f5845910c1200e090815f0ffb0fcc1f087d28fdf219435888af10a2204425b82a68fd3064c0c88bb48faf1eb4407849d10191eb625184b111351c5638a8811115e48a445247158d5e158c40a88a902022e42386c2a505762012376d2010a02008c7a98811113a228c37688a48c9f140427785cd0c210a0643582b11081057e056858517dd04863f482810c9e048440d870d05da1cb436d8193031e1ac4412846309f60e2441380e102bd1c36090881b02ea1fa2349c1fd0105193e09082b5103515be73a8d87044e)) (q (ReplayFast.packedGroup 6 0x110a4dcc5e121f526de2d48216933f15541d1448f891e1a7a4cec8f707c62a02475c8eb07c629623d0c7a1120118561f8915a881b18cc24b41138f663e54206410f8226043c01345dd8c2a177410b443f887e3fb24cac26304de299a4c8c5bd08c212bc7554299977e0a624b6c17f10a524f67e18c98924702a40f848ff83c248d246cc049008a05a2458c15b1e563b142be83d6915f142476d48ad852205a2455c12902d122a622280e901b1228e5fb822717a5226e44d88a31a6a108468a48a3882a105c68f489ba306350a44cd05f04ea3bfa44ac07102d1224e2f190429123426c569856915f10e761cf839d0aaa1252443c5e108de1862414cca3183a03d464b400b801620a2400c00b100113d600584f49107002c8f44881801643d243ec00b22e121ee00590c890ef002c91748758016414a437c00b246121ae005921290cf002c5d2486580162262430c00b2269169e00585a690bb002c8f2485b80163af242cc00b23e116a600585a890ab002c7654853801622b2390c00b0e41032600580c88f53002c3d4478180161e02428c00b1eb91c5600587148d37002c774416f80161a6a0b4c00b02d102760b782b723c60272427c44d132121361ea8fee9097002c4148348906328f4418455980163d3491a855900e6064401983bb1e362e847928eef013e3ddc08b817f1d964112424d2351f29211e4738b0507c624b2422c44d08c6267a420cae308b2267241fc4f30b9520f60158b5a80bf00740e0400b80be2e2c1e3800a9073231422b88ca89ab237c25088d880bf002c02f80d689a32ab41f1890680bf002c09c805e87fb003c00e80d880bf20e41fe807f09aa017c24e84a1164e0f8c4a1405f89a2135441d83e300bd20ee49e84af12a120e624d90928dd71bac7df47fd9bea2aa4136898a87fb0ff43fe462983fa18a241bcf33135a118c58447fd8ffa134426a883707c22c0424e8afc906f1ff42688835962e12745864833906612bc24e8b1a906320c450984a1141920ce58884a1161520c625184b7163520be41784b1233120be506849d141120b650383e1141d1ff683b87fc905700345ce47fd876e0ea460347e988c23db23f2c26d11fd1f765e78ca880bb11641f0805c8fb3112c3ec83e1138a41ec226924513951f6622589b7089a11844dc924513791f563ea896b08da29123eac46108c625b23e9c1331de5110622080e908851f2e1de8f808f83045c31d9073053648d47868fb282971f040a586bd0cfe1ad4311414b8f72052a3e4c62f21151f0e2f086148f8345ec009812103a6057a384d0e104f115ce69b8eb91a31057e17b8200829715cc0af87fd0e1207ec0a5415f8ae61ff40af870987c6224a0afc15f0ae60484048801305421c2416687c110922a340da87290e023d4440c47c187c615ca384c2eb1fc6188a2b9c5730ffa07ec3ee45738f861f2c38487e50fa61ff43ee857302ea1f022b9c7cb0d4a15cc3e48fe30fd11f0e3e587090fca004c3e182d505b611943ec47098faa1f4c009812110560b2c16787c90f8606d433e87091f9d20ae3e9814b105a1f2441587c0905b05f4358857380260a8409081b50ae62652415c01305420b6c16687d70bb520a60258b508dcf12ac37348278742155433648259baa359c0e38e1c902b02ac0134811896a026a407c17b22e511062208b8f0bca085a405c62f0cd1201687591ed2189200e34886830c251d26134845301c6151664e82ec8a8700d481640438e92010a26ec54509ba150a400c52f23891fbe1618f4a802b005492747eb802a47323f0c015243118ce00a8632822b005408a47cd802a3f72084c01502111f1e00a90d48f7f00548f047bd802a3ed23ddc01523e51eb600a8f868f4f00548aa4775802a44fa342c0150d091c8e00a8b7e8e43005456f457f802a15fa38ec0151ee11c5600a8f348e1b00547944707802a3c2a37fc0151e411bd600a8ed48ddf005476b4027802a009a281c0150a051b8e0c9818f21763242366cb2318811b1e251866a81f705d407d46c18bc211bc832469f82ba349a349c47306fd19f60b8883c8cab0a849314653809a48da314c9231595189e23791da841f1aac107462397b2004a091c5010245146608787cc8a2b146428a43978bba472a1c2c6b115910cd6034901c854f15f41cb40a9802a074c09080a885071a7c879428184c23eb211cd1a32409083e1378334824f05d409342098d4a2dba0ebc26d1f91048e2f3820e81a714c474a40bd8156456204ec16f2045008e28080231ea60c4443840958a2215aa009c09d017a1ad406980130242074c0eb8095098a048c336871d03f640dc3e541d7816247ac04e80bd0d6a075c00940bd817a048e009807f012b025410481910242034c0da8ded032637540918df1076e1faa104c01301a6025409081910ca5048e00980950326063c87087df024604ec23987f31a11048e009809d031e064c7e98259104649ca05ec0d3012a04840c98191017a048c3dd86ff1075048e0918013013a02f435b8f1d01a60254090819303221eec0da8dd50412081441c4209820a400a091c09d002602f493b81210fba15c413b81230d4e1f82091c0d30026027435b8f1d0fb218a493b809504ee1eec3f0867d0f8d034e09081d301a6082409182008413027435a801301a647ac0ebc4c51fc9034e009807f0326) (ReplayFast.packedGroup 6 0x12bc50250038d1219fc30845b18d221a2c2d88684989f24941f98b0c97f3026c4834a15942a0f8c46d4b7b8d0a0f5a390c68b07ad15665fc872087870f0c2ac42b38b7a0aca228c17508a10d7e1af8c4e91e723cc5bd4e638d56398a7a8c5ad1ea1400601990a68f6b05c43da47e98d521fa2773c1fd029521460cc88509d3b05b474e4719821648b21c4c17507110ace159871886130b34184445188a2475a141c5b9050513fe16484fe90f70b9c43d445d88ba3b9a5e1c17d17853fee1f189a895472a8c4814fed845e33fa744c41b1d113f9657e83e312493f0e9248d1699eb33d46774f879f863e1a510c1fd02962882744c41f1a853a1674483b71d0933d62088cf481a316940684fdd81fe406a6b5c22f044a35aa7e4c45f10893f1612a910d0de93aae755818f04a13f0e1d983b71c793ed62d790c70f651ef688687bc9f5b09b455e4fab84d609a44e34f9b84d226924b8c25d04d225c2722c3af1c893e1e72983b51c713dfe06581689efb117c4d54b7384262dcc10a4f71965e3422405c66f101613225d8c6ef0889288638e8a20942705dc4c54937926e284a59ac0c910f9284e5d884af0962284a3a0c44b166a266c56c874113f52b3e567845508d626b2567cacf13313d862f0925889a7134c0b7477182ea0ae43b84f5f8d6a19b2068c5a301a13d7601890829ea30a2410a4f4b80ea01ec0134c71875631c24b6c2d912da0b4a79dc0ed0f993ce63188ebc9cdb1a2c3364c8386b2320a633cc6706e239b2177c6ab05dd3cd618f837a9037206c16c4f339eee10246c8485180022142798c12b15913cae2c887b916e13ca60198e488e9305d43a44f21867a0cfc6ab4f15822a124a3e2c0130f8a0502788ce61164e07148ab431188120c42785c2e70dea009c0b480cb04b13bae25b89fc94371a8c77549c3938612844e4482f943620ba77ecbcf08e5364e2398380970312dc5c045e98bd2364a554cf6715522aaa778c2e502d13ba600980150cd137be0058dd510951de63bc81cb0ef2071c6f74e3b8d6a164434591b298af315c6214a23893a288a6e0cdc11aa536fe293905d1771352e6a581c7039636fa704c50d1601317662e837106ca38ea62bce0918ad31866ec8d71038e38ba602c6811809317662e836318c12f8e5f18b0e9db713c41a64ed5805e490a627c50d1da930de6278c37039230ea627c1c70396313a3bcc7791ac53b5e34d8eba85ab04ac14382d49dab00ac7b04e6f80562c0261fc371187d38761ac835b1881320670e8e9906e2320270ec35906b6322a704c1c518d535367378e089a97352c0e48d4c9bc337840e28e2e9b8337040e28dca98a730fc0e38c52959f11645674e198aae05ba145ce1905ce38441458e1c9d9743848f68b8e9c330b9c0de88750aae3862456c2e701de22b477f49eb93d60aec16382af14fd3af635a866894bf297c4d2897104ca262260fc2b505820b0c4fb4a5fa102098c1378a5e84ff06d413f4267a0da099c8be898a84cf099c83440f581ea307a755c5e704a9303e142821509f218925cfc5e704b128862ad850288072e7c2018c0e8c730a7c31a863886ab2c8460690551f362c84606835520a90cb619684b70942288274ad2551dfd3a0631a829e9cf71a2473d4c0b981621d273fc5350c26178c0d647cd80ea1f32708c5571c2139ee2ad85e69b2318ec6c84e738d76221a724c861011538d628a8c0c9c3b05a470cc24902dd384e0958861110200340434e11851a06f2705c3910df12aa64c58aa90fa305dc3e84dffa47e3bda6fac43f079605a25ecc27717b1224e35d88929be70f2c4404df180160d2a5f3c85110b5198e5f382168cbb19743314ded850a3bfa6eacdd506f537a62798f529bab0e04237915088833c342204dc581a2009a269c4d30bd2140a6d0ce4908f1213e427898f08b22ada6c9c33d0a71363e1f58aa387c62a8a427c463109d2e260bb925a901f05ec407867717110c2e1858054952727f45498ae909162b926b6c49d095e2b1241dc83b093a12844a14d6782ee22ea6b2c015100518e631c8502974b0f844984b19974a30c2526cb191ebd169e2d3899581923d4a331c66302dd099e4ca82671499252640083488bcf17ac2f385029073252441c4c55991631540e38c409aaf18cc24bc115092d34f621b8f829a6b13e410d49359e4e24d2693c55502dd347e2e082d8926b0fac49a4d1588ce441a66fc74f0c2d336e00a91b0993b1814305816e98df303482a836b160d302e1458168980f09e45fbc6070c1e05ba21fc04b087d29f603680ae93e727cc1578a7c97df3ae46844b7b8dde2dea1a9d0c11d0231e41a98c8097d3363c5f48dff18a52fa61a9835518a90fe61fc878297b31efc3094bcf86f610e41c04bbf80d2491a5dac06701052e9607a8d3a973b019c6d04b8b833200040b486f510b52dfe359866896df1ac40934b5b87be24125a8c15b02ae05025a2c6890cfe184a593cb27187a0dc46cb4b2786c60d9462047a9826a04b40b4472180d23ffc03487a9026201243904b238f7e1c5258dc1ad10b6042c8934b179b020f146bf4b058a1639fa580c0390a4e2d72571c861010d2b7e35c8f4317d221440d64acb8186009a564c0b9016e05a2556c51b24652a063598a6b8dfe199a533c6ef0891296606380f0947b2acc1318a6a941b0a1c08c44438dde))) (q (q (ReplayFast.packedGroup 6 0xdfa7adca151c15101e20384eb1eb545b61379190942b0cec7604369942a0fcc1b48a14a2d306940f849e385820ad415489e2a2cf06bc6438200a2cb43d40b7515fa43a11ca53fc2b505520b0c53f50d5842e435410a405f80be05ba47ac8f522cd31860bb8c608197085c10a80cb1e9d06860d08200a2b706bc870515983d608028aac031174e03628a8c38123a211ca89fcd87045a39d27f6cfed21fb43f464c822b19553fb66768fed192d134e34084d2a27345841f587fca26f069c07580bc9aeb35d471550fd845208b46885041835a06c2809c1a904ad3dd60d481b09df30dec82f81b098d327cc1094c6796721f6e68487db19450db61b68c668827104c655436d86da0dbc6344e71867216041e84de18df20f4c2c0834a9b3737843d94b4d8d0a1be2569cb0706e24152206cb4d15a5101e203810d0819145613c8ef71399123e73885151b3510ce21a8433091d3b66122828902dd3b0640a83d69d7f0b94109446988d211ac4d94eb183fe3b645d84e0b804e20547054905920a243217cc2f90d7d3a9e23990fd04f13a960368e35808e02ba569cad307d23afa2fdc6a90bf531de11b827898e7035c9254137826e0dea5f7c02d18392b7682083e915b929ee82185ca93e329ec15589f086ab38d41aa440d9eb6101c279840c926b10c47c1492b926a24aa384c70908e52e7e5d58b9f04f12e8e0ac828704b1261e1fe80d90dea030c12c469f86c231ca14ac243048a0a5434f81689303260415182b9130d24161f083f312092d8657c83e115c120560538814962701141eb4ad3969a3b0456947d98fb22c4a437c9f310dd23562b98bee86d30f8446a43678ec62e1c1b4836716c1228e4518ba286c30dbc1b0836d18ed3a4e13984788b9f43842b78ef68b5b404c2e785ad11190a560b482951d713a4637a82589d0718bc9324e718a2a3a4a255caeb13fa12ac5724e259d4e3a0c20b8e9088333ac474684191d492afe77c8b8495233dd455f82a31521388e77b8b389c2f04342494db38c62220a6b5c9f3136d15be8b190730f65088e2b78d6b1b6e088c71242259c2e36cc112926a9b67388c1118db29c2f39c470b82271b09134e34486910d2a134a778cef1042d44d61f9844d08c6231278fc199000204d409688d9224915562aa8f1ea25f04c45715125826a04b44404a87855e0b1c54342939a8e34c420c8d1a80bf155c149805f10dd434e3198498a1931ad47f186689cb70ed41d58e5aa00b0f8c4fd45ff8072149c2ff4fff83a641825bbc88b16ee140a7cdc6ff0cd13d66258809a912b01b444a4be99d7629ce0088f589497271c135898e8ceb29cc1318abc86a70d4c5f481c70ce925c64b8898904be292a754c65b09e93a1640191fa9c8f07f40a585750aee3592325c2bd0fc519263258e590c92394a722c6a5244138f657083e312411ffe35187ff1d41315e61b8c5681db03b471e4e3f82f63a8271cce3904d63e6a71ec0ab22bd38665dd8e190c4938e68b28a9e9c673a141d983b51d51355647483f114bd0ee631882d0876335541d883b91c8935e634485389aab38f472983ad1c8d13b618c84ed160931860bd817111652f8e6bc8d5518c10fee28883fb1e6d25e612e89788efb2f8c2318461136517fe3be853e8437086c8028e3e876338e41d88e3288b7116c2ff4aa3a1922a8a422c91707c62b62420c84510813e56057869a9d0f04ec0444e5193e6085a6f5d0d31ca136c628d90569b5b0bf4708816e9b5736cc6d684171b5514b629691d2837306e40f8448f891e05a220fc41f19dd357e2c684dc915f2f1c37988ae990f16147ca4c739abe321c1b18c729abf0dc41b28e869a9b357c6a681cb038e37aa6afcd5f1b613e5605681f09da301ac4cf4839907203326aac1c9039635526f0cf9522c5107e20f8cfe93b3158c4ec40c19d7607fc06080bf15923ffa6bccde11af12df617e82fb1c222df485c8ed102de093c605512193e6086a883c069011543ee93b85c8a1f301a487ac1e5225d357e6af81c91b0943ce3428150a1b30ad47b350d7838e333a86ac0cb0539434e92e8d85045636ca728cd731c5208bc7284eb993e6086272ec6bb0b2d288e34283d08ecb12c42578a228ae73ae43b285729a2f345c69684151a6d2fbe5f78e5c9d133a247e150d181362a52864c3eb07b6241241cc3eb1071431e2c887b9226d3dfe8dd8c9a8827104c6504aff9efe24e61f083f3127129be0708a6e8fb30f8457f405da19601743ec428d851a0b4a860d23d0b212aae121828702d124f62c68d968cab195449e430f861e2aac16289ee861f0adc18744878202121a85dc339071e140a09bc3d51f0504be09b812f02d1230646083f32481429e34a86870c21426e099812b02d139ee3488e7aa12739542394f7f92aa0f8c59949f3818e3dfa1bbc43d086a0dda4f4c9e913e5420e2bb8538966b196c2e6448f891e2cd2840d14d0b4a3bc606580c71de2085283bcd27074141be3dd8356a0db1acc3095069931a0f844c9505d802a132a829ca9704d226ea821d11510b9349e2a88d269e4f0fbc56649bba2fe44841ef89ba960715442aa8bf692573c9c49583e3160541068e0906ea06f196c80150238b861c52460c8c907c2230280fc5570aa6327280dc8bf07e626c2777ceef2469070e14881c304353df62358f7c9ddf4114777500d8962) (ReplayFast.packedGroup 6 0x400c0a8844b13a641e40ba8544817b0b4c05b896d054201d403d807f03fa09e437a84f709fa13bc280862305b61fac34581510e0a41e40c2823d03aa22942b484a8804702f401180ed04ea1acc05b80b9223e35ac32a42478d66202a076c023002602f40fc81af016e02e413c86550da227cc121824515922184076807d004e394412387db0b9e2ce2123c473067e11e208bc3bf0cdd03b632a82790486218407e81fd011600cc076869f07021f6c5028aa704fa453c5438d0107662e42076c27904862184045803303fa03b408b8473048e09f41bd8337056a41e213ec2b5154d091e264882f1a1503b62258279048a07f43d98eb9048e11e4239866f066e126c86c9078804702f412d82a1004607e413a86b305a218c40fa80b7017203b40c9828713e63bc456489b7072e09f403b807d236a1eb4377800b08fd09f61cb844b01be13ac27c81930d6607f48938a590cce336c2378439093629a48688d79140903b605c80b705a218c4359827d0b36178407691b5050503b616880ed00660a0e34f83811082497a13ec2d10c621acc5fb910b16621934033827d00fa46d424783a50be202c4141834f20aa2c1c60683311e92149c01b86e3004d0a0e24780b115a6415460691a11a6a3d2213ec2d10c622fdc8858d910d6613243334023817a07e40d781f5016e02e41688279155609e487082d10c621c2413e82830d021a447b5828b077e0ef434f83810a3a008c73d428384b244440c887a684fb0b4407680330702273492f40ed9f4203b2120c0691fdd03b604580690c9902f60fc8d67225e307c05e81f5016e02e44f980ed048209d480183571de231a44db84f90f821a7404b829d01fa09f434f838118e612aa13ec3bf0fb6135c6854241a25e359c05e80b7017227cc0768077032601f401381af04820284633424192821f6a076d12f1ace02f405c80b703ea307c0768275061e31a2076cc1f04f203b41218f2881db0e0434f81fd223502f66b3912f032607f4141807700fa090413a860f0c0e06bc0fa80b701722e9477889f318d237cc31a802701da0a740ac80bd08e10906141807d00ee44bc0c9825b04f209041218245159202dc05c80fd1bf23a6c0fe847501da09f2141cc1f1ace44bc5c1828304ea084c0fa830f8f8213344188d0a850707f45c1844b183e359c897825b04f2090c56481f5017239240198e61228a343c448837b070a0c3c08b883105050c3e0fe86bf04322864279919d1cb624dc187512f9ace195286fc1af0e1142861c08adc9d3711cc050c33f014132363228aea990714bc8ce435b86b60dc4641435b9d360d6c6464a89809603c23cfcb11154a2c3451b879f15112ff65fe90a08da3090c038816880772c8482a8b0721be149401d805315861b42424c8491b21446e4488d0e9db717842cd40a18dde451a04fc0a101463b6c04f5115a4563b1472f50ef88e6454c23c4435886a26526bccda703fa0fa44d1499f8f92267c3334b25a23e35e21edc3db164933d667a8cf6a023185c92c85cc9fcb20041a543dd95ce0f745664fe1a1c23cfc1a64e559caa3bfa7efc5070b1a0fe40c647dd812e2efc27c8ef089572a644fe84ab1721129e2538b4680af015c60683b50fba35227ecc18f009a009a747c1f51df139468a38df898df146c9014ac795660f84563483f89ce20fa038c07105223f8475c44d389a6112202bc48f18de015a6f9c9f31be537e688d8f0a950f1aa47ef4a0594020fa44fc4637838a072c6fc427d8c6e1aa413e4057981a015c82a49e59d1e0dc463c42b1950e281415889e49be7394488a89b69acf07e416c41f19f3a07c464391409a6b00dc0134ac59f3a06c22dfc2851a6a4392284c5090b7d143e5618db90a1e36ea561c50d0a12141c6de4637952e44ec6ee44919eee3d340e08637092116fe2f985be838705a44f981c293ef394487790d4932f05f46b342839e32136c5618f19050627dc4cb8fd915892aa641581331be6426a187c30f155137960e38de49af319a46bc8f9a98e331c463c4b8f8aee17a2220cb8f08813a9e28f834c9677022409a8ae2848f3a9c2398279048e1122482c90507e6404253ac27508e5039653a80e516752cae4a583e31655101644d8f0d080a195479982d29d7f35d47f24d6782f6359a4dbcebf136d124e0448031225d0e761ce8492a2e71a44870825901d648f2083c107028103960728f8e90d7019405745eb8bd621aa8b6c00d003228524bac975131944fe57f85b709053e5642881ac9e8b0dd41e94a91882232820ffc1ff152137160848dc49c4b05e47a280b49aeb0f6c1f5893094fb07b453e44199c4a10624c0cd75227e08ac1148db683ff118c4c040d583fe3e5406a513d893e12cc59f4a3da2da28f23e8c26d0fa13a262258e8895bb470456e4573889615ca0e1c0710385114613784509fd302ac7f441b98d4a4752052c0a503712f061658bc09597064c565423b8476052a0eac1d5029522960a581fd11491fee0a581fd0ff508f611e814a90f3052c0fe8878913b052c0fe889c95531ff45544def8d3237ba66dc4f319b5100e275840296370b9458d4e9d85c23a723e2c17f0f892f6635d8bd89717063c5c5482780d6209a774c6b31dd137d61b2913c8d2b1a546fa4a4d862a226a50fc25b14991d963b28a1e974b43d402f448389060fcc5d25171a0be)) (q (ReplayFast.packedGroup 6 0x15c685c8b308a7b01d409486f5159114260fc82d083bf15c40ef44e18be61424270853c97531bfc3364b9f877e3e02089c4410225130e261916296f304d421a87a8942b04ec26749ff87560edc74f83a516f20eac694440389f2100a052c01313fd007e00f80a490c7056c43144938076124a00dc01b14292e56256913c950f12bc5434b878596486a53ec04514f922ae0188083026200ec45545298a522e7a5b0c52f1bdd1456225851489db141c2764987a4023ac2411c823130d2cc61718dac8f9b05fc3e644038a02100a50ac00d14292c860098f9a962715cc68b44858c3e12842424abf85523ea2548c38d02a10e4e281839314412a1e0bb84631d410f6e1f483da874f0ed41d983a68d9b1b3470e8c3e9507105c6144a67994a32ac20b8ca089a7134c5e34a5b9d2209e2350c1f90819053e350814e87bf2d841ef83ef166523ee6178363184d228e45e83f3134500a60148082907b0fcc54e475d8eba38da3b1c6b921811a660e38de28b17071c6694283890612bc57f419f995635246a38c33038e072c66b8d11033e28641414331807200b4288813d06d6149c39b92431e9239f41988edd0b1605cc8c78bb88507412c1418cfe833f06bc0cf8caa8507087c14280c0833f00ac1b88cbf0a4e143401c8b951a9216340b28b01087e1dfc3c380b103a63b74365819f107a08dc12f81c7039633fc66b8d11050609e488586c90fba2fdc76344d38072143401583710dee3b74365873f0efe014c3b383ed01750d1e2d1843483e33e74643834703e1106e37784d284a73e0c129441181d609421eec905057a2bfa1b3c13b0cdd05767e9828b0e2900ee5b28b6b02ba00040cc81630d1e0b8c06b813b027200ec17282e314fe228a0aec2e716ca413c0ae82e304f21a6406b91fb207601fc7c6838082bb00040cc815d170e413c0d8415d98de112c1b382e7000e0574637876308220b9417382e314b62a0c47d83dc82bb2eec0ae82e30272206a208c41b082200c41e3902d181119263248e311c5619147174a599dbe2ee2525c4410811286e8198f12895712ac6514a138956087c66e841119c116b60858a12852f042c2d68296943307840d84a13a1020a7a29ad1190a6921a65a183f31285218e0ac815d1815201e15a8ea28917004c150886910c6122c40342958b520a5208ac115081512062408fec93ff043c7a7467d88c63c8c33e414f8ae2158c0a7492783fa41a2052c5030afe0292452c91707d62b3244bc82b224a0222418c51b0665202e3298f9c8fd7149c286802b007215043c382010d963c023eec20105ee06c2060cceb1ade030470f81cb1c4d1eb62f1906c818304e45ee80c08e0f05bc27a8fe70e0d1e8e7f385cb0e0e168c5d8479f8896487c59c47938d3e25c23baca4b1f563eb23a9c68118310fee1da83fa8e7b05e405a470587e22492375c94117bd0eb61d68e5e8dc72e9c10c46cf8c6242f235fc4f109d23f9c535464d924a249c45f8749120518d65d380f0875b1b3c31b8d5d038a072c1d68e028c47068c10045f98eea09e22fbc2010b9f079c0d8459b886a05a22c7c1c1037613c42a982e90e2915565a286668a8b004c79d452b8402141613b927689fb183481244f7a1ba17e42fb8dba899b09340d64295852a3bc2255ca91193512a67868f77202d10fe1b89060880b0664000818f20450f761028bd2872f163c8e7438981362a720dfc1bf10350e167be8acc86ab40748b2430f84d203ea16ec17d14250b6e2f08a668533215c1f7823a85171a0c7364283912e33fa13ec2dd01221baa11ec16f048a220a11cc4391511075682f8b1303590616262866e8047008c0c2817f016e1a6c01f418b80fe03020c2c0d70045051e2ab81be81db1acc88f8db316fd02f64ae89ff172e27f2030d15d0711016e22e8a0a80af0fbc507403b9ed6474c84b4023804605fc02b81f5016e00ec0768013016e01d403d86f50f5219ba01dc0b703ea06bc0fc802300ae18f403a807b00fe05fc05882a1027e0b34798904b017a17c413a86b318d200ec2478ad320aa2c1c606806107022f3c1bd8607151203245f9889b20ee1e4c83f87370e7a1ce401c87530f221b142958d431b9e370c02d8dd080c317c40fe80b1154e018421f81470b35018682a8c0d005a2c1c2478355164201843a487a2828f10e4238403b816e0b340bf8c69027e01ec03f8147030a2c1c82a8ad30be202c43a18b210a0a2ea42ce91d300761dfc902855500561b0c64f818b192106161ba900323a5051e03f8fb6817b07f413c86f5048604840a381b51b49015e011817f03f207d405b8057017a09d4076c65518d23bc408586350fba0a72072cbbf0216412a05ec013016e07f403f807500f605fc13c86f50f52214c05e86550f663ae444d84f911f644543cf40bd8caa41d475c4057816e07d40fc802300ea01ec03f817f04b607f44b6813f017a09d4076805703263c344f98abf0dde226c544823906f629a41ee405784b602f407680b700ea01fc0fe80571c22442c7f78c072141015e169813f025602dc4b682a103fa01fc0588e8124720a646c88f1b0c3a1a2c80181510896015c6068add20f20dec5e78175065610148dc80e50ad20ecc50d40ed816e01ec03f817f030a03b483a8ef0830b427404b40ed816e25b406f82d302560a840fe807f24720a646c88f1b0d16) (ReplayFast.packedGroup 6 0xcdc520838d24e12ebe5d48a4512d609bc5144ba994860bd41f988e2945f28bc17a83f111c528a60fd8a2896fb3ed40b442f583ea0bd22abc55709e925de134825d12ed27766b2887c85eb27740fe8a4305ea0fa451b42f5975228bc4b58b7d04d22df40fe8a430d5e25ac0ba82f50e5a1b6c5d784fb147d2ebe0fe8a4308de423c1f08a3a93bb2df40fe8a430d5e25ac0ba8a4504de2ebc5d982f50e621dbc3ea845d07c228fc51d80a300fe0cdc8bb89dd1c4229025d9ca3703fa0fa45214baf945e2ea60fe83ef14852e961558fdc96fb07e40fa8a28894f2d042538a248a733f4c29c8ba896f3052c100857f06352dd60f48200877319bc1dc866696b72d6c697819e96d72d941004b67992e067c1138cd896cb160c8b44a83833e2a0c6164b5b9a6e067c20b8d2c823b03cc08e453d85820022000c0010a792cee0008b3a96b300045bc4b57800244821a3c001068d223e000888e82bb00040ae48978002225a44ac00111292d4e0008e128e0f00043834b4f80022df20c5c00103150d5600083548a8b00042a240ed800203b211ec00104792d360008fe48da30004368429580020a52555c00115552cfe0008ed694f7000453d4071800201c221ac00108692c8e0008c68955300045544b1d80023b624fbc00113ed070e00081c281ab000406a4b0380022e9202fc00100bd10ce000843290df00044374b0180023aa2571c00122491ea600087a895bf00045714add80023ae2564c00120ed27ce00089f2825f000409747cd80021f3253cc00116052996000901e932b00044ca4a598002426a51ec0011a4d271e000904292eb0004798465d800219724b6c0011be125260008c0691db00044a448d980022f9a441c001193922060008bf690fb0004591487780022b7a43ac00111b121960008ac890970004425400b8002002a400c001100113d600084f490c30004441485d8002220242dc00110f9215600088768fd7000443a47a3800221923c4c00110c11e0e000885c8f03000442d45a9800216a23b2c00110a9032600080c88e9b00043c0471580021c52386c0010e191a6e000869a82df00040b74169800205a22d3c0010b4d1b1e08086c68b3700042cd46d38da62d6c3d046d387e21e82353ca19175a025a347c37f06651a1e1ba83c08cef1d9425184b1096e2cfa33ac22d033d18a6181860d0cdd17d60658f728b97000483180af10ed15763148adc89ef07e413884f711da0fcc53244f7a03609dc27b8b1d07e624b227bc17701c2176427b86a921fe2c3227bc17709ed150617b800889ef1a9c2ec80e121fe313a271c0d705c5138612e897288d309a4608442181c61ac422c9102883b00441058fc4878711a48a743afa1762d321c5c10917ad0cc682f8ef71f0500260048d0c831b0eec8fb40098662342c64c8c250056343c289813d1a0216341b883b7038e33141e18d050a9206343bf87870f061d34365878d0ad618f4322819f155a341c93490a907160024271418d9932309468781c7198a01a487a813d1a020cc41e1803305c63bcc5a886f906e216342898013031a137405d8d030be232cc39a81af23da3e0c2748fed06ea1e8a198c3311a1e326409e8d0105c6071c66280331e490cc609e83bf1a010c1620e84e085d317cc0cf413d827a3092173c3b5066104f664c8d0f0a2234341b582e7027a1ce436282e9060a32cc198c58d1da90c166848d0f035e33b42c6902e85d334341738d0f038e331403490f508960ba465981e10e6a051c00084f909d206bc7f684f50b950ba609e87390d8a1cdc1b581870a220c1476a85270662113c2ae91f485cf343c0e38cc51a1a0dac28883af0aca341447f92351ffe32ca172c421033d0b8e17180b70172309464c802b069e02c46878d0d0b1a38241af8cb31a06071c662806911fe07840d7884d0376417c4568f8285c730940fe80b11a1e34341b8858d134607e41718a9d04d233b2171cd0f0a0e06bc6598e6f1931008e0008022843b08a410e8c9484ff13dc2fa8d7284cb0f6c8dc416582ca2dd44bb8265131d059633a89c680a71d3c1c0403b9d2a3f62001cfd506f500065b28053000620c417282e90076000460d81c720962f42000c03b0002304c17282e9038e412c5e54001807600045a78b6b16ad00061b8800082c7480c2759034800300ec0b2844b02c60b9c1718227045e412417180010072149c015825b00a60b941748a590a821fac3c385890d962c04830805502e6038407c86d70db61c4c38d872d047e0bb433b827f14f1059617382e3214e09e201dc03b16cd058e2868c1680a740f40b18b5300022ecc293803b20d600e41a780b100a61b4c3c48165176d059e51e89751379058e01d834f000206640b182e502ce0b8c81e80b1210e06c4343896d14fe2fd45f88b590b1a3822343c2e7207a0b8c13c868f05ca1a1c5bf8baf23a51a1e00180330d1e0b9434382e30a3641643a1866d00fe0b422fdc5d90bf51cbe26281408a17142c397497194a60fbc4b840038076000a619c4312109306660c81cb038a335260ccca90392324a598c6b91f45227e598889e981b2b344cc846321a1302e40a83d2981313e41d04bdf88ae3b3a5eec36b248529be0718a6e96772e745648b3a91f7467c1b888fa97a70d943b34bbb89d20cca5dcc1cb194d2cc659881cb1bc92cc66ac81c91af9))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe045d081508e0f1c1c50391fd14211c1e0fe83e311a51b7620490c51e190a365f3828d11051b4633a8ca48bd7020403c85ea8d7f216444086359f2a06c21bec37d0a3625aa2fec04510d517ae20e80268b1f1a242f08b4c8adb07f40a58e0a8a3f05bc3198ac881830814060421b9dee086a26ac02b184d130e26a84b70946254224ac417033d109e60f888d14fd0e86084885c85c718cc24a83ff0fc10126022804884af0adc0044215a32620b2065c1f9003e16940658279048602e405b821513e62b744298ebb18320b8a119cd4b1b81032e00f85a50c0a1acc13a8217019600745814215817202dc038886481bb0bec56e401f803e03742d28fdb10ca092c12181b0832740a4136901a81bb169477a8fdb10ca007a028c96504d6256a021c5a50a36064c38e851b2445007e330865b0082169410a82cb14e6085c01481a1040217ac021851b003e44ca021c041042a29cc16585a5042e00a40d082850402321c0448665078201ac48e83810b4a085c7ed86650cc206c41bd8b1d186603745b840298b4a010410a8a73042e3ebc04482cb050a3f6c33286610cb60a840c985b30b12291c6028be70ada15ec38e85790a363aec1e0806b1e5600a406e8f33084e010c1bd8c330701010e11b83a5040623b45348a4b089638e402182330e221c3c37286dd0e5a3e4402889888087234450189ed13b617f455c92430086344a11ed00511a108562d2804114e60862020c5a50326048402082cf0cc2199416692670432085400e801901ce08f452c81eb17ce093460290390d7e0e8a11ec0410b4a0b3410c821501ce006400e86610cb60b3c12b823d14b207ae0f584c322b1095e2d28041059a085410c80e70032007433082cf14b20e845f3825703d245643dc80ae8743010416685a50432007410a80e714b209145d38665032639ec28d83c0848b078c0dd40418b4a147c28d82450f66086410a858f008218d42748bf3003a039c1d083c1174d0e861d084c51fa60a2c12b881903411b3e2258e228083091402086cf0cb22d44345851f0b1e13a440c86d08d9f147c122858f008213a4367828b1ebe2d44368c62506351b3e12285a5043218d62628ba68b1f169410a81810d6e09c418144c38af202ba122c51f09d21694318858f048a06040f9827113ed09167eb824500d2130a122c58f0242147c13c820b0a3613a42d28f530d9e18d412246cf9fae07dc04b424588e609e41228243132e18c47eb90210da208040f2816f02621ea434e87070f9a1b3c4c9912315751f365898ab68e0f2c4c55e46cf87de0fcc1c089008c6b048459c847304b616cc7c7872d0f361ac401e869f07022a2c57683f31231130e31a863109863d7c090851f0b1e09e410585a508162f5c1228f0f04b6146c2d2840b040616cc3678f8f222e1c1a367c905200e1b3a3a1c44b237e2502383c2b504651b3e20690ef23b118d62c7812104f2082c0c98ef7162a11e419b833f004e3f5c28f84e9012e02040fb892a8b1f3f5c28f84e91432025a28fc12120490f1e05b87cc862f07f40a5871c83e31d3c0089084835748145174195909e09a44bb844d12f104860ca86b30cb6170c2e081ab046a291c18b888303ea21645f385e103a604843df812b026606c450c85cf10ea156c52c80f11d6e0e045d3838f123906ae0ca812b0266196c35981ab1106216446c81b08357065416785c10b8607c40a581aa83e3065418b82cd059e01ec03f85c30e861a7c1c081f1024221b443c88432312215a18bc1950cb60b342e085c30d66183430184f51c8e08d4295817f00f601d405b812b15ba0b7e0d88fc511b108d60e981210afd07b60f290b8832b1acc0ca86cf098a3f5c815863100d204d487a888302de21640d885df210207b458d41ab8e3a08020cac1950026170c0d5813b02ba04c40188a470362069442a80b70a5506ae11a8195035649dc00985c3148e17dc10081a116ea188c0d2815d080a13143d485e10c6906ae0ca85c102fe02dc56e81f505be07d403a807b02fe180c0d58fc5051604b406942df8d6649647a18fd30bc604b446c41ab8026170c35986030e0e1c5432c81ab0f8908d60ca81b083e31eec2ae419584ee06540f88a650c4907c652385c303e201fc5de889f183204f20f8c605002617042e186b304022de42bf8bd116a106565238277035e1834302825b0d663c7400985c30b660ff47b183c7007e04a42c7828b02ba14e492880bf0a3e21944cb820103a607c41a78d4d18ae432c42791810e5a1c3c1f982b505be08d401c8195062d2fc6877920a97cf198432d816e97af130c85f87b297a319640b74bcb95963f1223ec63108f92ede3598554976718c4878436782720d9a172ce891f860b9469b48a5914a1c161f38704975f2a8c423826f1ff622fa5d4d00d1dd62baa523c6b903fa052c2e085c30e3a1642522c2bd0da50a5614a865494870dd47e3416386ea058a520c0a30f99270641b86c10ef9115623584551381070e4298adc809301240d381c2947f3f8c7834a3b82160b240a04a37882a34ca517d0450401284e7db8a68895733d42558a13043e338a17ac1d305e928a613b8e5c91c715e431347d58faa0bd447183f307c6290c8fe8a3a92d71a3c1be47d5975228a45d48a2f0faa25ac5d78a4505ea238c1f583e3146e28ec2bc8819072e026c5238a3f0942) (ReplayFast.packedGroup 6 0x393c1298b5f1b8e35cc0108e43038e376c0e5806903c238a40dd8285101639048cd8b54804323fc01042539c9e094c1c08d73038e00cc6ed81cb1e0a3bca129c37f036235cc0fa804d20be393c05c80b7038e376c0348241037621ec129439f805e2fba1cec0d700110ca603a86f514b10be630782f885eb2b0c6df408b80661d3c045412d82de0a243d1408b80660bd40458131007e215405f80b70925040e7c2885481170bd40458bbd09d604d40198103025a102c00e80190f8a021a096c08b177a13a478d8fb7026a0bd40818b511e8a13ac019833316a249cc7f68655038602e4792892b180a3f8c2248a7521a9040e17a808b177a13a478d84ef09d604d47db8033066604ac09985c702c2166c7a28103065204b40c643298b8e299c33a83a90319040e09581330b8e05842cd8f1b06520edc1ce8a67092a19d41cf83a9020634921d4c62500d20cd400890f50f9a1bd44a48b66873f125469841038a92071c0818fdf0b7a38121cec3b71e3604b45858afd073a11ec1e28102873b327c0e38cca86530ca46998d2b08f60ea45854329892a34ca17ac135011600cc88380d7105e063209ac08b026a132214ac2951fd904d6045832909d23c6c27784e71df600cc3a78333027604d409f84c71c76447c59d83d102c224ac03a86ef08e63ba43188add0ca904b679282f5012d040e6ce81c71bf5022e019833301161d3c1948efb09d213bc081813b026a04b409f839d016e01d4388886516b21bbc23985ab00ea0e7c1eb8023100516ae7d98b570ca90e760458033073a058459d439d8162022c0818efb16b23edc7a285ab17b5040e044803301162e74045803306522e0c05c80b709de3bec2cd839d10ea009c0358102873b00cc3a7843a8117022c1998bbd09d60e740588ffd1f3e16ae7f1892a873b043405b80b900ea166c5c287210739022e01991870112022c8938ba1016e02e403384971e2a16ac2cd45c792ea04cc56f4491845e067a233c07309222f8221dc02303610cce1ba8fb6860b3e0c21d83308433208c13c418d99a232940e38d4081cf120c2339046816300cc0c6404381ce33bc67e8043076e33e482c82188087325c67d8cfd0a0e16340738cef008613a428d819f01620eec1df8cf319f21524322856b0f161b141828735038e330a182ccfb19fa141c2c683051961010e0738cef177a039c6778cfb07760efc0218332860b1fec05d40b181ce02c467740e7862a33f467783b5192e071c6618c230b8e039a021ccf919fa16341d2834f0a0e33cc1e0875119e20dd467b88430f1e1e2c3c886c5105a010c182819e808733f4283858d017632c426e8ff722ea07dc0218652908715242c685070ad620b631e8645033e1a9c66181c7192d1d462c68507078a0e1c3a38b5518450e1e2a487510f1a0e1c250856a8ff733ec1b88c2285cf0d8c173435fa1ee3aaa058ccfd184633ec2c68c97006602c467881b122f601340e38cc303963c9450c910719da123482f40b186be071c0588f2519851f861428b668b8f325c1b2851117a61ce4362802f19f606c42c6873509da137427484f90c7a17c42e340e7992e071c0738cc28fa707cc7ca47cd830228ea10ccfed075647fc67940e79fda2d9c008c2850c4a01a460784f9048a08647ed8add0022039c43287d280c72d541e280630e8d1dd62de819e8e3b035c32a457f8c0a2f9c2e085c30afd1afe60e8675184514ce018869b1fb1027e1dd803300d6013429b818f1742021c1e381090172027c0fa8b8a84a73bfc1a6853304a508ee1368ab282cf0f8c0b3405b84b6016c090823b180a41b211dc05b04b604845a28b7f04b649dc02d81210f5a294c2aa86b323de08ec15083f307d219322aac05b0d66048412d87ad03ea15548bd861710062d1411d92770e3a45b435f471d94a60fa44e9907907c2098c530455580b6048412d8617082304848ee4251931a097c527423b898a016c09086b304b6155202dc25b24ee016c11d84c5010201e403f814b0dea104434086911fa63dac00f82510b220682208d277010201e403f84c50f7a3f140d08041147d08ee12d92772272016c12d927702fe1dd43fe84ad03ea1c747f3823b00261c4418481bd1b6908ee12d805b003e104411d818f09191c7612d805b0e3a04fc7b5910d1692123238ec66f0026016c388c12d00f601d437a88648e0f196432f816e8477096c02d8411202a096c93b8f4b07d21fec134823a8823069c208448d92ea039c7a5405b84b649dc4be4057895e26aa001c05713de257c383800300b5015e90a83f30919000e00189f907e2015c0fe88d2891b07ec50740038e0e000c469871113de257c137846d07e6026c1f18a0f140e0cdc938848d0e3a2782246c3370af217b458a882f126e123435a816e8e3b000c469871113de1c1c4af826f08da03848ef471183f6283c38e80038e0e07f44af85f102ee0854236833703f227bc137809b239e1cb414089e1162a282441780d70b760ffc001819e8e0f462c4af871104b61c1c5078a110f9a27bc71b83ef0e5a27e410a875b0fc209d44f0837f06560cdc41647e18fc2234c3888a110c1a008a416cfb114151f8638383f3141d1c4638887cd8e0e283c0fc871d87e6234a388d18b0e2227bc508895f0e0e283c02b8a0508de49ec505471194221c1c507821507e6015c50288d3235a)) (q (ReplayFast.packedGroup 6 0x5461668150860b34f4182424580da0912224c1fd0aa910d601784d4883b007420e44338a36180218dc15310c501c60ad80708037058418d40198032006a1c9c1fd0a210de60958aa886a33b9c1c9434782662d4a199c013164903563d580d48143003405043258866169a191c161068d01c60a980708637055421a42e38fc23fb2096c9b7049a04b2110c22119290b76224891e857f34fc68d84151a610abe37c868b1f3d070615781fd0382157426b849b05ba04340bf8323057e4814171831b234a21fc43884b910d90c6e0bf800b09363edc44780a303fa290423889951c663d2c05f869f0ea22b32171c4f309d61404171896c857f126c26b81c1055e0b74191810d1f6e1574447868b0b022e147cf91c906360ffc2388e3306a20afa18dc17f0aba028c4478435132a0c6c2a24323821a1574447817f01462fcc064832321ce4814341858105160c9421a8995063703bc18d432589d6140490b8a6a864710f46f491c885bb0abc0fe82dd096a0f9c50242dd855e07f4001918d09623c9a157c55d081a15e440c82af07e20fac15fcad7095e2b32157c2af09660f9c49042af925e12bc49241c1855e07f40e083e707de20d2157c1c107ce0fc4494849d124907060e08ad1093a2b320e0c3eb07d2127c48d81fd15e5064e0f281c10c5a05ba0a4c76d0ed61b6c37080f90292047a0c4c0a3066e3e4c5d0837880af015c4d88193136a0c8c4c581890006259c15f8f6707de274c225899906fe0cdc41b4189832626d4191898b057a06240d983231316064c4da805713622a3439586fd0ac6073a0c4c0571362064c4da856300ae26c40c483e11351062619182dd1316064c4da805713621fc4157896907e622fc0bf807b00ea028c15e86fb0372260c39588530f2a1bd40c489af20e6364409f84a8855f07d419241f18b7a1d1a0c9c1931332015c1f789b08327015c4d882af032626cc02b89b10646262c0f88003182a1cc43b787e913550c8e02b81f9203507c602d819303e20c8c1668bc10cde262c3be91c283e307c42d9805b032626cc5e189ad0efa3e3c396879b00ae1fc473189d312e644dc520432383e2260c02b82a313a6260c02d81f5004625a418381b50f6237620c9c3330646064c4c1433380ae1fc40018325066626ac0fc898b056e3de441b89d30f76189a199c32503f2000c4c582bb064a064c4c186310d66199c24d8f670896008c30b432580ae406a191c631059a04845bf419380ae26c40c982af87e622fa0c9c9ab0326048435982af03f2262c1518f670936127478189ae855f0484359844b106e008c3e141f183f2262a0c9c00304f6015c4d882af07e622fc28484e282a340ac0fe80411e71015e0fd805704b605444c589ab1382064c4da84af057a3d9a0c9c05704b605444e089ab1316016c7bd800280af07f445f83e3135215e440c898b0326015c04d41938efa20dc0a881fd117e0f8c47189a880af015c4da415183fa22fc1f88998819b027c3be808b004207ec066809f06fe31ec85a40cd866607f406681fb013e44e40a840cd813e1034495837f066e0334010809f032505463be8020813f022c8d691fb013e406c04f832306fe46b48fd8f43036201340a881f10d763fcc3e941f184d223d20a8c6171f1a010a04fc32306fe185c0f891ad036207d4198809f02a107c65568f6103e10c8e4178323064a0ccc509844b159a3fb41508da10d661aec56b8f89152920be19186168fa71f4c0d8482d80d244ca27ec51b09f9059e0b388e8827b08a409e480b845a32a2202c40520d91fee1f289be89c342ac134826b13a911a6608846909c11ef64b2826913e9107e20f80208d4301343d14695a296052c605464f81ae04845d644e789ce13cc2ef90108baf035c0bf88548a5b146c2d283168793026c550431b8d3a1a847db813f026604ac09c869d0ff647e4005896d06921a5452c83c9087a119c18d869f0f790c6e296831b00462904090860b0c9d14b6296869f1122202c2eb8f8715991fee09f81390d3a3bbc18687bd0ff614b4448880b0042135c729480ba1662c648bc452d824214b23fdc13f0ff640dc09091d28ff704cc169840d0aba008c05b92050d1616b23deca5f04f23e1c1e180208d3b1a740fe87cb01621a7c6028fe300d607ec3fd81f7246a1ef43058a4704ea3cac2548bcc8f7b07dc91a81fd01621a7c602806b03f61fec0d7814b0b92198400f87bd1e563644168808114b51fee0fd9065128238e4010469d83fa1f2c058806b08520a8417287fb0d3a1af435a86b90d3e2bac48b8ae9153205ec76683eb0e622b343b783e315b20e3457284a112823b3a3fdc1fd016201ac21487cb05ca1a7c3dc88448f7b01ac86344e580d213940c58f5c8f63016402147a3869211bc1a6478f8bc61ef201dd0c50076111a2bdc0e3004914462bd857921c50dae1b5802d0a221bdc76e873f0efe0c642b280ba8b1f1acc7ce858f080a47ba3c5c47900411d4644884710bad1d1e35287b11ad116c61e88c0b018616c2390c0131eca01a409481311596009c5df81e30d351c461c78a228b8f00245dc8d448b5734740e58c9a89df169400f85cc898f42bc1f990ac892b0bdc5e6447b93d20fbc8cb444987e62bda1ebc479128200821e2c0d700850ea652b83e914b90e1e2e48774845708ac0cf4253870e1d1a010cc5f1c9a) (ReplayFast.packedGroup 6 0x5ec07b86d70db21b6c37084830eda1cb43ac8001127e05ec2598b3d07922d0c25a8a1d0946040408f44b5913a016c7c78abb17da0604167868b00320204084872e89671db4000893f02f63e641c687d505c2024437480fd18062d0c3da8e3f143a126c15786fb1ffa10ac59b448d938a037c07080e314e22cdc77f91bf066e1edc84984c10df506260c4848d093604fc3e88e5d168112360e9904b151e22742468b3d17fe0e347388633063e0f02246c1b5094233420c4c00300020fac49f400183f206243a389c5157609a415a8bfb09661cb45a1871700021acc0908bb309c6008c5478a710d32402c59b40019576271413481890e8e1364001889d168241ec88e809b14e20f6c24d913700f6000424687c48967062426c8003138a0af425983571e310626333875d143a13640018189219620420c4ca1d09b2000c25a926f09b21d1c0c482648ebb07e455d475181fe2a3a3a3cae709b20f9c001471185a20e72382c3571ecd136626c807f03f22aec50e8b6f1389136626b84d900fe07e455d89c5143a440c134915c8df70cdc1c68ffc8d3311bc55d89c50d3209a4010469986ae27121bbc2771ce50d5e225907b219611ac57383570d320ddc241807f04c90dde2f087b7221e2ab41bb43578c2e0d5c011862709051a660908eda8ccf27140fc82691575175e13489c48b1f11f40044505831e11e223ec0d901ad11761a78475139a31ea1ecc2ff03050e1e4f18631183d089631e838683471acc904418f8a0a0484359818f123a1034262847d040240e42c29045034a068c0d7858e831f01cc262818e80e73fac2ae4003800624941ec8acd044a2c3475f857903f62a9422e8073161e20645888ff91612150619b805288bb000c039877c867709a45b784d71f2108960018589189d083e13685408007000c0fe83d9159a014c19b826480a708941bf40038676000c0fc8aa500ae014c587820f16110cee0298b0f03f22a9402b81fd07b22b34442826508ba2c2403a807b0dde175a029c3d9159a07f4132866700f60cec011860d00a50cee1ec8acd02fe028c0fc8aa500ae07f45868885013e0e041bd844b08de0cac19d8b091e96219c53182630eba3ec2333c1f9154a07f41ec8acd04ca015c4428003237a199c04f838108de1084584466783f2008c1ce860d0c0a0b648378be687b30f641f78b0c87b307f43824073989e47f475f406d80da01cc1ec464f8d7a1ee22aac6bb0aa9142634c8e58885b0eec1e8440181b23d921e4c4a11c7d05de2de8c7e81d303a472e847881832dcc06040a782ee24840fc8aa104de11b4053417788da05dc550826f014f17c405383c882ef07ec28440a795d62ea40bb892115f6269c55091cf08da1cb4398875b0ede029c5cb8af482ef2bec57589a702ee1dcc39991cf03f22a820bbc1770d52118426d807f0381029e354817709b6126c0e0887f07e60f8c57c8ae114aa0e3405580a71ffa385c1958081085a009c2008af08c8b0fa4270462d87e20fbc4644115837637b482f40c982d2032408a46118a2646ba300c32108063da22f2cb39004114ee29d88d68a83150402143af875e2dea2ebc07f225a0cdc458888e8b6321a42508b3c84432d9c0cf822d0441169e4e58563139d16064ec89d48adb07cc3ea45558f7e1862221c8c9119a22e40a788b48833040474e44079cb6392a1d1c2f7021b060408680d902810e8609086b3098a3dac308439386ea0c7c8418502861300cc4168bb5053d0b6e0348354844b022c1bd4223964204fc535421982960e820c7c121147d040e0c7838106fe0c7c190804d0a6e01dc1dd8fd903ea02dc05c80c9035a0cc409190f281b3086413b8219026200c442a82230242446405b80e9205a03649288103044a02b4797837d12390896098803110aa02dc08182008447008c0188139026221540819091027604a41b38223015a2efc8b34219843200c48164219806242440748139027608641fe82790d9e08940098fd3035e3a4210cc0e9006242441fe8219167204e409888550276089418482451a9908962e48224843304e4098803110aa004c09d88a908863f4c2e480b703e6172c19b89410449040e0fd81310062215406c8393180a47ec0d7821881d304c401880e9020607f4239860f23fa3e8c8aa80790b95040e074810308e507ae73d8e908207040c05b81030062175a081c0e9020645543068367006204e409d84f914f213a43069091002611c434387110445040e07491550c1a0d9c01890910272004c09d81eb020602c41ba831f080e16c4111c2830445040e0f5860d0a3a123c1a79155074a17c40188139002604ec0988bd9035e080481688550206074c0568483083208cc44f85271dc2142a0f5c47101d307ac074803e83d700c4816812910ca00c409887890272004c0f582db08f2424486f81f30b960dec058920c83d704a4432849302621e2409c8013027610dc0f583010aaa11e41ba8687066e0cf451e83a316ee3c745c6851c8aab09dc0f5c0310252219484881390262002c390878902d2437c0f5846f0aaa15b48fd82008adb321c0fb891c8aab079c44c445788ae2a2c7b78bde8a8b214c591435b8c8a0d6a288c4071c2d14261f98af88a030d8c1da924289e7193c7f34135877e04d2271c2750f5913562bc856c897300b45ee449f83c22d3a201c5e50805))) (q (q (ReplayFast.packedGroup 6 0x1404500456d84ee172215cc4d714020ae4280c0d900110ae615182b9150a2be481580cb0081135e160811b07390b3681582cd008219ba20bc3f5090d102625e812487f3163426e850707f10ece17e8da084bf25dc4c7825f14a10cee746837118e90ca61b2836307663222129c58d0a01091e36d86e50675058e02685370f4503ae03d832880e3362c00380711b0a16340759059077e002409d84092192091c83d40eb80e2361426b8d8680e3002404583bf1b0e362c1dd83a5006630ec003837100e2058c1ba8a431b06363408b8417191901c62c685071b0235fc58b825316a9001e73b877900d23624004803108fa38b410f822d1c3639e45658071000e03ac4328f65115601047c280450f1e2eaa29dc0310e4114b655a83e31221145e444890e8a2310b453444559f92115442044fb8d7213663dc855c898f035c47282d9001112de0fe8e8685230a443f544b580d22eac93644978296125c7cf8fae89673d9406c81b0809304c4024436b86d62f1a247c91f1242245c15c817d08c212bc884448d8f721e8223bc3fd0b95024e0488093145911c6522821c887707dc82f4413956a29b413189be879318b4451438b86ea0e2a182c6531f050ace23985e4855b0ff41e4427b86fe0c140d8421d8c2a38f2102c009043a010a060c1fd108a09ec2ae8ee7180a47ec7f18b310aee15d40608ec720ca005412d8e3d055a104c4dc85a30f66173476591c711d60814159823d21d248d434e88248827030413d8ee723f615d42bb8ec7002a2cc40fd82d31082083a060c471082607f442286b90aba096c30680c1031e1f24864823d16da0bdc04e86d2818307f43068e3d04b6211413d85bd08761b4c74980c111d510ee22590ec882711c48fd85750aee2cc413d8ee703fa35944028e3d055a06c489581fb20c60b4c00442938a2e18420b9c413194503e67bf849100123dfc33a8cb7236e0bdc150848f1136126c3ce843b235210d414987dd0b120dc42ff8dbf1c1205cc070823704f203e409f8da70d7247ec36d8faf0f721cb46ea82ed13d9116e0e08f6688b309d4809442b939a11dc010438988c60e2220fc02304f2032c8ad441b9dee3b2c0778b7c8817102c5ad429785920a5a1c5c1b1071614dc7c183d50359006e0fc801a88130efc50a43c9883611ca1cbc1e703590e2e026837e86af47ec2968ec685e72eac53286a684d709ac4de422b843e33a20f2c59d1245012639080490361070e0e18fed20c60ff401a8acb1c29070e0f281f903f6185c06b8181045638546f586cf149616bc204856f0dba1d0c21e8a7d038508ae1158f0d1c2908ae263845a83cb492c115841e80bf079402f422f833e08bc60e425d85e6256c12e895885e709a412f89de80a3014413687bc85e313e42d085a51a450b86019808681eb03d466742af80b2353213ec7bb0e2909ce0098fd50b4216942cf85c91d223cf413c420fa09635320dacc3d039631e20b6c01300660e2a0a7cc190011049e82388c104da010a086c6c71025041682b84731756106a07bcc8518e1038e3dd8be6803703dc000810511ae006c4a180e3024e24ec08680ef09060fbc3db8916824f12dc175898f08b20aba00dc01b0596041446b811d81ae14f200dc56d020a00040e988f911ae1aec06b82ab00120fa40da8003021a178c13985711cd21704332801f17ce334457791ad0a76056400d924c821b0bac4c788ef04be09dc1e2410581ee000435d827703e63a2c93b87d511f2250c0a783e9093620ec24183ef00062ffc1c689171e861a1c7fe40f787e60002071c2c511ad00060828a1d000224fc0718abb05761ac413e8ecc81c7049c5a1820f020a2874000893f02da09dc4e281f30faa0b8404883eb07e2000c5738377021a2cdc07183c501ae0b0407b8009023a0b2c3a84127820a2874000893f0c7a0b1c25b83f1024e2b9c55d810d055f1ed4140c76b0dc20492107cb41020a2874160820f020a28741608b41000224fc0b68abb04d60bc413ec72d0e621b6c372833b1389083e4e280d7041d06262388020821b41ec1bb90ca820b000449f81891686041455d848307d60fc40018ae7138a09f40868b3706ae026c24d84b4821b000449f83f115ce0fac0018483020a2aec0c48b4301c6116408684fb04fb175c55d410d800224fc36b86db0eb21db425983c916790416000893f07d6000c0828189138a0d5c5148b430d46000449f817b1682043424d84c109b62cf43b5861f0f2a1fba086cb41138a2d0c00085c905861f4413685b1021a19220c4c001127e120c0bd83eb020a062400192771f7613145c389c5167a2a3c0c28121168241ec0f987d5036a09c455f8a7105021c7a0c4c001127e0fc4573805b138a120c55d82011f1e0d5c396875b000224fc8e89045166e0cac1cb8fb1168229c409084e2820b000449f83f115ce0fac0018483020a2d0c16784c5059a40e410084d9035e47442398121176d04164e281050542000455d8357127e0fc457383eb0006120c17987050e5a126c250875b167a1bec1c68ffd166e0abc071842a820b0a84000893f07e22b9c1f5800309060b244e282f7091a15b45478621000224fc0bd889d04fa041459e84c10df60e34288818889b3000424189c500b60b3c166903906ae06bc01044b589421bec59e4127968612dc3518127138903de4e28001127e) (ReplayFast.packedGroup 6 0x1cc01481fd011212fc04e83bf10321ad47d187b9070207f47d7886b213e02241df851d14e6052c23980a705ee0f648778bcf0e4602645068168814f07f404483bf1f5e07ec28e831703fa052c87781b10e460834168409d9fc63af4523807303fa206487c8be9013a07ec5f1853d00a102760d7807303fa00a440c90f901122fa41df83a50b12227c62b82330972171a039c0290d6a07f4262813f03ee027403987b9112e029c0458efc814f00a409f80731c760e02039c029098a01ca04eca47219100a6014828b103100a651f865b0d6a00a40fe8089013a029c0fe882b03ee200426c87b907020d1c21c834c814f1ad402984d8813b00a42a68a3e8053027405388190d6a1ee40fe859d051600a42bb868b007a07f40fd80b31f5e0b445b4830914d102ce040813302563f1c4258a68814f1ad40fb81fd180a3f8c40c8a3f03f619b487c8029014e01e4040813302560b7a053c81b05a2056418482551df1027605386b503fa02747f18819147e07ec0d7866d005209e487091730d25027601e80a70d6a1ee44a08479013a20648a08c7a813b07ec0538479128207dc04e81fd030604cc0a8820e813b029c23c86b50f7207dc0fe809d02b621ac5b18818814f291c7f191d2813b1ad43dc8479083609e204cc07903061e22048ced1078100f60fb809d01820bac71c81fd0b12024415081f10e5a1ca4387870101323f8c01e80b502ee029c05d8941016605e40be40b3829a02cc07d417d84121f943b8867b0baa174c2b3855f03ba14fc40f872482f316e415081b3216e2f320bbc091013202d40bb803d03fa027406082eb1c720a840f8872d0e1e1ad40a887b91f4e21144a0847903ae0abc86b8d3a82ef02740bb8073014d05de060858902ed02d601e82a1016a03040fe809d05d638e40f887310ede136435a817d017605e441088a482fb24841f58ad6816b07f404e80c105d638e415081f10e521c0405a88e10176248435a81510f7226748c28914817718f424740b5807a3f8c04e80c105d638e41f1899b0af22ffc40c89a11f82029a01ec09d0542269404e803d15f603043f18ae8813302440fe809d01820bac71c82a103e21cc43b782d90d6a1ee404e81fd047a40c43f488448123030415a809d01820bac71c8589000e02445f181af18ae08cc0dc80938a1a141c6c5409183fa027406082eb1c7207c439586fd0e521c0400381b3246a025c2a38099039e141c04888e11f9e2454049808f240d024e06081fd013a0bac71c81f10e521c04470817d0e561bf40e6891f0f9e061c00381cf0a0e16240ec81dd0a4e02ec33d877f0de216d45e2846d117902460d981fd013a03041758e3903e21ca438087310daa001c2c481790126024405a81b903b1024e04b910b03b6023c120809283b7030404e8a330d56001c1758e390b1238948308819035e2eac51a85b91b99026604b910b036607f404e80c105d638e40f887290e02001c2c48d710362316c286802b03320264519881917563cb451a409983b2076c04880990a422d720f8c2ef05da05e448f41b998ee36fa053cafb014e269a060c09d018207ec5508a9f03fa240471c88e5101e2a62060c1fb03fa1ad4246409d8d7213640fe858910f207ec11b8997013a23940dc86b90f7207dc060821d108a3f8c602899d095e07c42608b8510923c3413a8b490bd507c610e884503e22db211bc09d03f6131a0dcc6b90f7207ec0fe86d2813b1ae43dc81fb03fa1b4c0fe818f0d721ee411e81fb03fa063c0dc86b90f722db442291fb1c8e096c04e41b983ee1ae43e4862f097e170c7af84ef10920b420bbc0ff09f605dc07f81fd046e06e41f5891e837305dc11b817503721cc43b78872846f0bac71c817503721cb43cd8ad514ae176468a8acc82ef05d40bb82bd046e15a41e1845a846f05d40bb82bd046e479c722423782ea05dc17582ab02ea05dc11b81b90e561e5415e863d057218fc2e48eb51ba60bd464742b98c7a186c32b42ab81fe38e415582b90c7e06bc72984b700850ae60d78e58855718f42e4417781fe06e439587950e521c0415e86b903ee09d42f1907d0b6606c40cc81771c8a187442c85790ab905de2d980ff057a1a940fe8569122628ac2cc86790382194207fc0ff0552268c15583c505721aec154800124ee3a2c0bb8af8855703fc15480011346118c01082b9153a0e247ac84af1402104457c40ff8002268c23184d7140203fc7bd8a9c81ff135c50089a3058a2be42048a8501fe0004258867d174a0aac33986df03e61c6c7df8a3088132804165811c858b268c00084d7150e1dac3708a0100020b1420444d793460ae4154800100b62be426b86bb1d1605de0bb8a8489af268c1348a9c85732bdc4d1826d0552268c51c878a8553000412d82b9153a3e3c0be87310ede135c50082a915ee20843cb8af9093a07045798fbb00fe2472154c4d71402096c15c8a9d1f1e1cc43b782a9054200044d185db150e2e5c57c81c115e61acc09087c889af096c15c800109620e244d142b985ee0aa615489a31b2a140426b8a0100020aa40fc850515f22e3406c87748553268c15482b90a032a742b6850115f115b612d80010cde126c1c445018c96000215cc2a91346135c50081f901b200043ba900f15f2063c57b42a989ae280415c8a9d0a0207e42b6804120560aa4542450189ae)) (q (ReplayFast.packedGroup 6 0xa8412d8b911e32203423187e680f7005401180a103f20b6406582d10cca07d442491450b66096c2e8860504f217b403d87f309162f1408688a680f7005405081f90046181413c85ed00ee02dc168807d021e17e403d85e708e6146c05e407b802a02840fc80230c0a09e42f681af05b2032c03b81591e7e1a442e881f50636196c8a282a10b66096c0fe855b17420e3c075834500f604747c78bc50e5a1cc44ea82471449047600a81f90046181413c85ed04b607f44938ac71f7a2b0203dc0150d2202840fa80770636008c0fc82d90cb6156c5d080eb071e181413c85ed04b607f41f0807b124e2b1c7de8aae80f700540fc80230c0a09e42f685d1228a16cc12d8bc51652285c21089bc80ef07d400a8023014207e416c8661019601dc03e881b10ca06fc0c882db00f61bbc27884f914ca17ba050c1f9024a02dc05c8015004606bc08e80a50c1a004c03b807d08e6365421b80a11e16413208ec0150046183408e4125802a008c05e83bf024a182c1ce8c1f070e19b2092c015035e005401180bd023b0efc03b807d04e501ee03d801482070bdc00a40bd870202f2075c44b06c20e0402840bd8d3e0142052ca6906f6014600a81fd00a20aa2051c32901f60edc19d407b80d20d54124886480a300540fc825b03fa01444dd8a9702ea4604398876f07c215740fe807b07be01fc0fc8a971376028c56d8b9715b1028e4fd801504b612fc56c80d70e823d6203dc1fd13762a1c8d3407587061212028c01503f2096c0fe805100260a6480c87ed05423e3c03f872d0e62091c4044051802a07e412d83e9014601fc03d80750382434422583c300a22b3a051c6ad03f207f40518aa713da029425180bd15350296052801503f226244f6914504b6052426d40a583f24652051c3e9002a07e412d814d002a01dc03e80a304b602940ec838d15221a2c05e809b01d619ac07e849901721d92075c95d08c627f205ec1f903fa126c7cb847b0e21029600a825b1f1e1cc43b780bd002a096c7c787310dca0aec8a1812480a30f1c2f08343088d00560528051002a038e1f38094814b0fa4028401580a20e940298051002a07e4052833708e62ce40bb8020814b01441d280a5002a07e40fe907913a6085440e84bb07b5029602883a500a605fc0fa807500f645ec0d880b70a6e01340848b8a802b01441d28053002a05fc03d807503ea06c405b905f10ce3f6200ac051074a0054019808b19bd005602883a500a607d40d8905f0bc614dc893917b07021e8c05280e3002a1eb2071c051074a2e0c75d81f901770b6405d40a5836201441d281f909d213e4153857d21e6147c20284cf0c120b6449b898080a307e4052818b03fa13841f08051013e09ac493409f84d208ea028c051013e01fc168818b014a25f4104917b0362040c071831f22bd038e3d3913703ea08dc27c820d1d55029604f8051031607e4052822b22f607d477c831f01c601fc11b8d1f02a1038e0c581f9014a08ac04f80510362040c225825f03fa294c1f082a104a23d9c7bd84af04ba112420940a5813e1f7c052818b0892178c5a481f900a20b4c20e81d6814b027c3ef87a715de07e402882d9003e138a04fc051014a07e408e85e3013e1f7c0bc8f75070206c41bd86a101d60b6407184e281d7028c075417983f2015c02882a102fa118c1c2411d831607e43fe40a583f2015c02882a10316099c04f8e8f03fa2a9c22d826308d60ea2028c0a5031601440fc807f08d10296028807f00a205fc0fc801303161ff40bc85e301462d244338f4a80a307c40ca81dd031607e4052811d00a102960fc80130bc6138c5a485c301ae3dd44ee871504fa37542a98179064202944f1800883e306540ee81f90026062c0f882090146178c359861324c2170c1a0827c847b01241b88006832b07e40c5822b03ba07e4009818b03fa09744be846914a6068c35985c107c2097c2e18887096208dc12882bb032a3d9a11bc0a3075d08ae0fe8970841307f427083ef1c7107760ee839c83e307f482941dd83f2307a0edc33f078d062e0ee81db0066062c37583268317062c0ed41dd83b607740c5c18b013d077605c81db006607d40ee802116720dfc19e833f066e45ec0d881ad04f6194c12587890075062e0c5804283bb02dc05c808b00fe2cfc02141db8f62077405b80b903ea31745f18ec30482412c0ed809483bb02dc0fc80b903ea07f41508be30482412c0ed8a970aba0aec03f8ddc83b707d40d88ef9115a43320ecc0a322ed075e03b807d004d073631285531c3106e62848d7a831307f43ec418785923b24745417d83fa116c553417983fa274c134907882ef07f432241518c2e200c1ba9204829b070460640ff88aa062207dc9e506c6430a060c565000502ee60f8008816b33f41158ca88167011c1bf40a791460b74136842a813b158c04ac03d01fd012661d8c5700920254200800880e708043e6904a8093025462b8073143200cc41680e50092002204acc5700e602dc2c780b900d200cc0fa81b1012e412c2788b8b0216441c0c5800880e731ac632802f1cc2315c003858d05ce0ed47698c490e721cec0f086c50f1a025c2a380950c7a06bc62d8d5f045a17c45d58c6c805301cc01486b503fa02247d783bf013a1ee47f188ed14d200f204ec02903fa01cc04483bf1f5e1ad43dc88191baa) (ReplayFast.packedGroup 6 0x4f402143578516138219dc39f086a326a192c40d0a820da217cc9f10011098e826869f232e0e720e0c07d035e022409f81c1059a0bdc1318368848304847f341c1838201f417c807d02be0bdc044813f026609041b442db94b22d945e7834c8483161424680ad07aa0c9423341c183820e0403e82f700660ae424683688383103403ec02907be0bdc7f18c0500fa1ae48fd84d90f720b6c2bb8bcd00a637543d1835680fb3f8c044813f026600a417b80d900fa0704045803305c202c415c8065240e09042d682d2848300cc0588239855a0a645de846b09d6102a0e0c1c100a601f4044813f03ee00a414c80d907021724120833b074e08e41bc433b800643bc5264241811204fc06c8d191a3a00a40e083810b92022409f80d9076e000c877889a838301f4044813f03ee0a6406c803d0aba15e483382e10482070419d424180520d8c1b28c550b7e12d4569407d980a06bc120816100ca0964170801100fa00f48ab8b27038e27941b1836518a901f61ef81f70482142403282e100f9090617b802905a63f8c044813303ee296455580ef179a01a412082e11b261572053c9ff19163a641ae89ff1d59004e00980a680e7004c039409980260262184c013061114160098504859b004c166453b802614ea296c0130a5915660098bae8a2f004c28b455580262daa1e4c0130791125e0098b2a88e3004c23842ad8026125a10ec0130439005600a82ac8967004c2594477802611da2a9c0151b890b7600982dc824f004c093427d802a09f2042c01301090b8600982e08a8f004c71a4539802a1552082c0150209063e009818e8447005411141eb802a07aa0b3c01302cd14de00a86008193005406444438026110a0afc01302bd08660098218872700541c943dd80260f7201dc015007514ae009882c8163004c05840e78026039a261c013098514a600a85ea8a3f00542bf4509802621aa283c0130bf9010600980408a07004c6aa450180262dd227dc01513b9138600a853889b7004c75243af802a0eba26bc013115513460098b9e8343004c0d0428380260a0a267c0132265057600a815c898f004c3ee434780260d1a25dc0130bed12e600a8e90896f004c3114499802614aa249c0130c99123e00986e2891b004c8b3448b802a2a02242c013227d0de600983788907004c4cb447b8026124a235c0131d7d035600980d488d3004c482445b802a3d6a22ac0131ae9114600988f48893004c41c440d80261032223c0151d8110de00a8e0a8857004c78f4429802a2052210c0131181107e0099134883700542944413802629ca208c01318c1102600a8b76880b005485d440180262b8a1f3c0150c710f7e009882a87b7005486943d9802a288a1e3c013108d0f0e0098fae8753004c49c4389802613421c3c01315fd0e1600a905c86d3004c495436180260da21a2c01309050d0e0098bf8868300545d8433d80262a8a194c0151cf50c9e00a8f20863700546ab42f5802610a2177c01510f90bae009855885bf004c5da42c5802620ea15cc0131e490abe00987ca8557004c42e42a9802a3da2153c0150c65042600a81088533004c5d3427b802a1f1a139c0150f7d099600a87ba84c7004c81c425d80264582128c0150d09092600987a4848f004c857423d8026247211dc01311cd08de00990468457005438a4215802a1c32106c0150dfd08260098ef28403005437a41fd802a1bba043c013010d020e00980828113004c04440af802602ba0fcc0130401060e009818283eb004c46141f180262322013c015004d077600988fc83b7004c47b41d9802622e20ebc0150a0506fe0098932832b004c46641918026245a0c5c01312010626009892082ff004c48d417d802624520bcc01311c105de00988f082eb004c498416b8026235a0a8c013120d053600989468297004c4864149802624b2092c0131189047600988b6821f004c465410d8026255a081c013119d03f600988da81f7004c45940eb80262372065c01311a102f600989528173004c4aa40b7802622ea052c0131211028e00988de8143004c481407f8026252a03dc013122101de009892e80bb004c4a640518026231a011c013121500560a58013802601ec1d28fb700a2017405180fb164e04fc0e5823c8027004c03d83a50141004e009810300ed004e0098015004601ec1d2805d0a9a014c05e81db08e501de03d83a5002a008c2a6807708e602f203dc05d00fe01ec0508479014a3edc05e407b80f6029603f805c80f701ec050c0150046153430680bc80f707e403d80150046153403ece6700a501ee00a81fd20f2015c001881d08a206240118077802a107c2e4405d80ba0054011825b03fa153405280bd0c1a11cc0758d95066e08544e9881d04ca05ac3f484b10291017600a802303fa0e9403e80d7014207e416c82d10c7a032c33280b9016e07d40d7884900ee056403d8ba317ce413413c80bd0be217042e18fc70d1e1a5c1a7924501fa1eec894854700ba34e41fc8d3a81fb005401180a103f20b6433280cb05a207d44248077035e01ec5d18279209a056405c85c1016e2f9c34b924503fa1bb43eb80bd062a45142d986ad01fa217c40b842481fb005401180a103f20b6433280cb05a207d44248077035e01ec5d18279209a056405c85c1016e2f9c34b924503fa1bb435687d701fa)))) (q (q (q (ReplayFast.packedGroup 6 0x2fc0538d7703f63f8c00c837b063e0c5c0c98e85001a16940d190f5179a00d20d1c3fd194d064e0b38693162a0ffc72a415d814e06c405f803d029235dc0fd801923f6059c0d481a702ba0dec3498321063e2c5477f8e5501de033c2d78409004e0d440c1889482bb02fc05381491aee07ec00c91fb02ce20640d881f7060a092c01d812f8a0e10ac0c18c1f025e001a01dc1490032029c0d88f83007a07dc18280bf1aee07ec0b381a902ba0e046d7833106420c7c3cf90f700760e64193415d817e00f40a480a71aee07ec00c8167036207dc182824b0d0e01ac07f84d7194d052605f8589012a05242bc91fb18820dbc23c8dae8293029c0d891ed0b12025436680bf83f602fc0a4802905b1052600381fb017e00a460f40bf817e029c72b81490452001a0a4c0bf02723512090c875010201e439a904b09e206b45c58529083a141a05fc0a7017e08b410f81cb000e071c0908dd719a6383c0fd801f07350486272801119cd02fe0e58007038e377c2728cfa814f038c09080a70396001a053c12103f607dc23e858b08fa3f8c6028029012e442c05380be824311f46a240e388fa329a05fc0bf160d03365d58096807b022401e80d90382171a05fc8831755029e872874d212902860078c1e807b028401e858901c502860508019036200f401483df014e022c05881f7096a27fc1988e571b62287c11d40a1811206c400c803d0702029c49a81f71f06141c5e7845508f61ea415f403d83f600f41a780cd0aba15e462e91fb00ae028413783f1029100f601e801903620334014838103f6014c86681630ab20a42053c58900a6025405f80a701620c3205fc58900a602540458a68806b109c0034015817e11f411e80d707fa00541bd8031026206c423b81e70a65005627983450896108428d80351486150c00a800d0c120e1c2e689c703e611a413490ec817f08f41b4838106fe40fc06b83fd20c613cc05f8537069a44641d0883e81ff01bc2a340ed98c630e407681cb009103b602184e51899028605080ed01420fc454a40ed9b1e006422840a5801a1acc845408d801a1acc1dc4085801a185a036c00d176d003e007800d04ea03b432a800d06ce0034007827501da1c72007c1a3001b003c0368ff3001a02341db400d801e09dc007806d014a00343178a470b82170c3598f610c3214e486782b7072a0da2006c00f00da3fcc35980851f8e00340468f430fa5023613b800e810b003c13b82a300da003c0528b871fe62e6c12f8f61128a12aa036c2a30d6618340368b010b86180c115800f014a2e1c2238155040a1164430406d948e170c2e08251046a1acc345800f014a0a2c151801f098e21440468b87217218f411e860d0be2010c05a806d043e071c660406d869e329c17c8c9e801f003c151806d148e048412b406d80da003c07f80851ec23e0c0d84085948e021207fc06d001e291c1bf823c810b147c0fc406d948e17042e1860300da2f9c11a81f880db183405285c30d6619b407f80a50d6619b431885c302ba0a2c30682a306ae06a44308204801f02942e186b304ca003c3068b0109ea18c404280ff06ae01b40f08fcc81ff1fdc0d84085801e291c306860304fa12ec2aa400f84ca17042e181210d66064c44188591ec2003c1c0879301fd003e0b782731106139c42c8263001e07540d8400f801e02b41d7808484c73f1c907800d0ab6286431a419384ca291c35986890c623d0c131800f03261232007c00f003a1d3c22d8fc684c73d0c318865b04ca0a8c09086b304ea218413d826284af0d8412b846884f7196c052825f04f63a0c46a8573165d0296052866502420e7217cc54907560fe2052c2c10b82170c17c831704a204841b04023814a008a17cc6590242220c06b80430cb21acc09080d702de178427a825f04520b04651844d08c62582151c12101ad097e15186b305f2006c44188590242097c1e242f98b861704128831706890ade2f0922704e50a8e151801b83f6006a151c6310cb6048406b82b70546002215bc0d705f10a8e15182b713cd115e3548456896b07dc43b40f581ea330a13ec5c304f9121e5ca88328903036475d424184822eb222cc5df08b10c8e0aa832288d70b3c35b8f1c851b1814146446789020882223c6b30c510d461538350887707ec27b4347868e022201dc5ed007510d680088310cdd107634087b88817162c6534343858a0d0a07ec3ef01f910160c0927304310ede0d881f322e102961fb80a4874f19d46514379943207e20bcc3f302f10d96243802281fb0fc407e41bb907a062a0c9c19303750d76020902a83230fcc0c842d58b422cd2148c37b06ba10ec0778eff003207ec0c1804d03ee0aac14882d517c50d7600c8bcf036207dc28381b106ba0bac021435d94b22f8a062ca59078500661ae83810af200641ae837f067203140fb81b103aa3f8c602803306ca033418f84d5003a10740918307080a28821b2c3a520ce0b82062c5790032031440c8c0506ba193c1c081af23fa09e4833803305c202c4267802709720efc37c820b18022d421aed1fd22be0dd40589270818b00c42bc80190f720d7434081f7036203141bf905f20ce2f2a062c0310f721a048fe857922be0dd422380c524150d763dc86bd0d0247f42bc8279035e208c01a8bf1070104be09781692202132a09ecd19194a) (ReplayFast.packedGroup 6 0x5a00cc3bf0111005e01e8017005200d400e8037003207dc1bf84db035e0e042958097221612cc27891fb05e62ce41a6804b14b21f6a01bc035005200dc209848105b2053a01bc03501b2053c0fb803d002e0dfc00c8035003a0e04019803700f2151c52c804b04021d8c13c40379fc60f7c03e876302120a74224820e803b00d400e8037011201f406c814e806f00f400e801700aa0e0200ec017003a301401e838106420d042228155003200a40fb807901aa02ea00ecfe3007a005c1c08035035e2e3c023806303ee00641bf843d006e0c7c204833f0642042400e8321063e02c403c84031441007626d8a59248e0a6c00e8fd10379018e023803d002e0dfc21e833f007a006400b838100663f8c0fb874f0162100423d8238808f02240c1803d002e0dfc21e833f070200640fb83210132151c20180c8806b00f400b837f070200640148c0503ee41940d88331060a3e0c21e8db1008e00d41908037130e0b647f64035804230148328035078e17cc0dc805580d20b8201bc5af006d011e602801720ca00f400c803a806f458c44582a8802f00dc01e8019005206c400b837b219a058c04f401783ee00f400c80370362141c00b80291fc630141ba80b1006604d404582ad008e01e403180551b46356c0e480710492296409981fd04021a4c06991fa80c706c4353904b012e41f408584f109f211cc0908e550266198c5df405580aa38040e28e6500b2348202ac1c70396379c02c8cc8808f3f8c0588033026a0ab401e8375002e00a429586771d2e367c0e38dfc802f00dc01e8019069e00a40fb80350b120cac0d88507002e0dec02980b1063e0154286802b211a1dfc3c386c30d962d542a780a7008e09a46794055874a00cc05880350a4a0cac02a807900c61dfc3618b551b52327c09c82eb0ce1018e01a858909ba14fc2f881051585015605880350a56035c64f8063192500de01b80b3007a00a40fb847d001202ac86f4037816611f400491fb21f200f423e804704b602cc24182ed0e561bf4396870f0db60d3c2c480350be213743c287910f0e1b2c306857504ea11bc35c8017035e112c00c80291fc6301416982d900fa42c45e6807901023ccc1018f0d1e5642941c985930422009c01b80bf00aa08c40e8832f01350156015805514de1fe205fca67005601543a48775092d02ce15a804681573f8c00c82d3050e42c403e82d9010201e409980b304f202ac34980ff155502ce0fe827905560cfc1bd909301620ab2055c07d21621a1c349409f80760a42023c03d00320e24023837b005214b40fb82c3014e0894004809f23f5029e01880d7026211da04fc05905b20894095813316c1011e01e8019067a00a47f183210712011c8fd80b1077e43e41568d6d1b6a0e6c0c64047805200f400c852d067a0e2428b85b706423f8c0fb80b1077e0ab46b680471b6a025c5d58db71d66072c73a4047805200f400c83890a5a0e6c1124017808e005c01e801903ee00cc04f910b012e412c15c859109d213e41df85c5014e13941429054814f0ae404b888b009203948b1909115060ad41c4409f98ae005c05880471fc604fc7cf8029073604cc1508033007a00640fb8bcd05a6027c18f90891b362a0c1c486bf04b6029c10c8a590166023c225848305da1cc436a873d0685029e12d807901be07f412180c71512120c1bf82ed08961cc4187876f1392270c750409f868e070421781b0808f00a416c8c1f0091005e053803d06f600640148fe323f6375400b804b008e43d41e18a59013d029e01e834f005200d42c480a70156310c01780bf018a06c46259243074a01f462b40c5807a00640d7803b01d902fe621837b00320d3c0fb80350b1248d426d809700d203dc76a8c4b035e43341758bad022a3fb2055c0a7007a0dec00c834f005207dc01a8589076a02ac06284db025e13b405f80490c8e0334622412f873e0bac25940c5807a006401481f7006a162461b80bf876a0b641bd834f025604e4099833b00160aac5828bcf1d4d02ae1da80350b1200bc0e38be5039613b4024873905a60b643628d5f0b7202ac2e48c58815707dc91a8285214a0c140e081b0814f00f41bd801903ee31e461e81c718a2025c27880a707be0d340da8bcf068e0122053c1f7246a00a40da8049214a0b6204fc427009100f601e857923f600d42c4809506e200a47f181f720ce027c05383bb077e00cc26792070852056c0ab80ab017e03145dd8096818b0b4c28c850304f203b205fc049028214ec21340a7807a162404a857920ce00d41b88363014e06d473040a78b12025417a88fa813f162404a8579013e419c01a837106c607dc17081b5164e39844f281c700fa455c0d881151589027e8338a690a220b8201ec0350b1202541ac8371005200f435c855d043a027c5348c81077e17241ad8c7c813f00d42c4809506e200a423880490aba07dc16c8079010204ac099854711e605a201ec5910aee00d42c4809506b20dc487c8c57007a0d24898804b018900f66298c80807709741f1809f04d6263201ac0a7036200f40a481f7003205742bb8575006a0c147c1803b086243dc18f8380807700d40a480a7003206c47c186c1007607dc82f8305049605742ba80bf188236e40fd834f0b120cc41ba8d97025e1cd46b1412f805a152c1fd863d025d00d60ae803d0292)) (q (ReplayFast.packedGroup 6 0x3aba05ec0e5017606542dd85f10b92067c1fe80d708c202f408e82470e1617642fd8ff503b21e640a282c902160a5c389823f04060574116829b23a2051a05ec0ef0bda057411691bf22de150c87740bb823e11842dd817b0f2e1db43ab879b0846045c1fa83f301760574116916b01ca0fcc03785bb0be217240cf8473017a3e2c4c840bd87e605ec08f85f101ca17242dd8473017a115c12d81c282473bdc2f680ef08f245bc3fd411f81ca12bc0ca80fd87e601ba072c01701ca1274256805701fa02e41f980fa81fb05747dd812281cb16ec2f880e5045a05ec241841101da03f41f4805681cb08b40ae84610d5217c421283152291005e23086a90b7617c408d817109621fa406b819f084a1db43b585c9062a1d5c370842322260fd40ae822d002e457c69b40178236005c08f805709920fac1f48fb301c9047e0b884bf023e0404091c05107e6029a08bc2610bf504461c18416821300ec8734107871a300c3e484bf17d6044437d9084820b00ec1ea40ff8f6e05847c9407588de1edc908833702c20fd403a83d281fb0b3c5f684c5030a18ac01d8fd5078103a60f480fe81a32f1c01c830a81231634000406d84420b8c8284053927a366201dc03b059e1adc2358053030a1d4c0358ac880a700ec23582cf24ee060400b87550516014c058808101b20244083845a80a70b3c23586b7104d00ee01d806d029a01cc7eb8185098a04e4058808100da01ac4cf86b3026604ac07b837b00160b6c02987b31136052201dc06d002a010400680b10076010c0d78709070101ce34682cd1e9901b6036807301621472036c06d00e702c407b91d107020034239406d81ee16140d5833904461acc058915080a701ac0438185059e03dc1de8f6b02c2079c12c827906ce0882027c053009e022c1dd811507aa03da029c04f00663f1c02982f70765014e029808b0776013c1df811500663f1c039806d0df203a45a8406d83020454341852f079e165c7f880d904e2151432a405381160eec027811500a600cc20983c3099e14ac06b82df0d2a10a421b8de10d1610e43c482fb053a002415880fd058e08ea029c0331f8e022c1df84350b3a0b3c83384ce809f01b41ba808b077e01cc068804f00a6045c7e98b870d6e00540e6814e81a30344027c375009d0346045831f06ea01b4039847d03e603dc0d78277060204140e48333037a067a039c3bb077e10b45c9904507a61a0c26780f716a211f42cb406d86ea022c18f83bb006601b42168b93208a0f647f4815f03e2048c895406d811601cc1ba831f009e05241df82f70d6e01b402c81050b7607cc0e4819e80e70dd402982f7009d014e045831f016200cc0298047011605241df807300d201e406b823d031901ce0d881f3099e060404583bf01a221d4094812b00e607dc6da40d18a0e133c0c0808b077e00cc1398109042a10145c5847305fa14d2029ce71172641141ec8fe902464102027c047035e0344029837b08fa0c7c09a80f7208a013c0f5848b02ad07ae023837b026a02c40d782790e12366c58a869282af05243ba815681a303dc2c183130bd21a4a027c4fd0c1a11f409a80b1006603dc068807903d6078c027904d041b080452c404f835e49cc02784330aa507ae0d781eb20990346019852b05be206c0a7404781ee4114225826b03620dec0298a19034200cc82c851b008e0b7c0b680d117c505b6277881a81a3059c036820c808f07740d881d7006609cc28d80f7034a02c40f48a19089601e4084802702da05540688047041905b60d881d7006601e4013810903ba09cc28d80f7034a28640b689f3042a0f9c12082d309f611ca139c0d702622152135c26b01ae00c409881dd10a909ae13580f7208a112c106c1f7041a3d9c0dc426b81ee0dec09a8bb703ba28642ce856104cb25f402142638ac603b204ec09d03110306060800080c31abc03041898312097e1f9809484770fc411d425784d2114c2bd423d829612f40ab423b87de02aa0c8c1910129005e1de8016847331042c68c42802f197c33280171e3a022200bc00d1fce3c6a00ac017002908de00b83788377005c0dd4231802e0c92039c01700e5004e00b8012845b005c1e4422b802e0b72093c017024d000600b8000843b005c2d34219802e2ff2108c0170885057e00b815e841f005c2c0420d802e0f72073c01701cd06ae00b81aa83fb005c28041fb802e129a0d0c017034107e600b832c83ef005c14141f1802e131a0eec0170975075e00b84b683ab005c24c41d1802e12320e4c01714f506f600b84848373005c23441a3802e114207ec01701f9064e00b8c828307005c206415d802e10820abc017070d053600b83688297005c1b04149802e0d120a0c01720f504be00b90ca8243005c53b4115802e08f2082c017046d03fe00b858681ef005c0fc40ed802e07c2072c01703b9037e00b898481ab005c59640cd802e2ac2064c01713a9031600b814c817f005c0a540bd802e272a05dc01712f502e600b89628167005c52440af802e02f2055c0170171029e00b89d08143005c5a3409f802e264a04cc017144d01f600b8a2480df005c4eb4063802e2c7a02ec0171665015600b8b4a8097005c02e4047841a156c0eb403d8cea202c6de40378542028201ac9371f3e121a014c06f015d007604481c114b210e4562401783f6) (ReplayFast.packedGroup 6 0xf340b480ef0b924894045847e80eb01dc0d7806d00ea07740f3804524ee0bf403e86891f2a178c2e4407d80ea01b403b81af03ba0bf43c182c9091e079c022927702c2095488c81ac80eb01dc52c807503420f7c14c823101e101d603b8a5907be07cc17e80750d12093c7ca407580ee0bf40d7927700da05bc03a8f430b9101d603681af24ee01d42e4407791fe01ac0438031029d01d63068089007e006e00d804280db06bc035808700623fb403a81a100d901d60358087006202c404488ff00de0e0404c406d80d6021c0188299055e0704110821709523022031c2fd00af04b4110405180a2015a00dc06f00da04fc93b8181007e01542e4801b00ea0a64851807d095a12bc03183f300ed01d62e491190256013c1d280750f66168c191859b15de023c050821f19ce337465780db1841028602783a51936329c64880db1839023e022839680fb339410f8ca480eb0904312813f009e3d5c0c6804f027e01d41208625129e10540e38ccc80eb350451b8d1c80df01b409f812b24ee013c01f805504421ecc44d806f00ea01f47d2814880fb00fc036813f009e015411087b3113601bc368800124ee0fcc1624075843200f2037c03f008501b693b803f1cba029a01fc47d00b2035c72e9277007e030c2e48e1480d31244004405580da0b241658413078601bc02a86bb1d7601a47a1807500fa0a7c7f9914d0bb901f6353846680eb1aec0ac807480d301b416480550d7601bc1e1806902b20a3c03ac28703e62bbc31a406980da0b24165806f00aa104c75d806900ea1aec4498b4521b626dc14f407580da013c16484131d76015403782cb00ea1a2c31d82890d76006c42d84cb0cee010c7ab821f19c901d6036806f05f607cc0d881990b660b24165805508263aec034804f08960f0c044829f09ea10bc1558169011e0f3c1e6801b06f60f045348bd5093602540bc83f50e06077a034c33500d2119c0d881ef09e9015603680550592104c7844055814601b416582c90112029403e803d00de1afc05d81f3024e028402a807503f1015616582c900a9028605b847280ab01d402d80f300a901f6037804280ab016c136805500fa02bc0598419014102ee051806f00da0b2c02180b98cea00f4414827f041d0296051806f08f225041d383d6813308b404bc82901ea19d40e38cfc80eb158c03a405580b609b402a4075813209b41f9810c80df0bdc036c075021628a4037806d04e207cc0d783010e963c342e48097053226dc88584fe812f03643e683bf11f603e40c89149029101b603a81f302163a2c33f829d012e1a040c38a2900de02940348b4904162eac29d90fd00d9029603a810b1d1619fc14e81f3012e13c40c08781096601d40f9810b1d1619fc14e8097145201bc5d58fec80eb035c0f9807508263fb405286bb0606054c0aa874b229a3fcc7a381a9009e02e488586c909e902e60078fed20e63f2c1c286770279029e2e48fec814b01d47f680a380de172203ac1f304e21f042098ebb04ee01bc03a8017013f0fcc02d409987e6005a03ac25b082214f403a80a301d6130c23682c3221101d629e80750586002203ac3f3013101be35b82cb0c623cf4334835d05962f041e181f300de3d540a9874b1e9e442c04b8707036213c4266406f85960bc413885f51fce025a02dc07500de016c05c82c7002e0294028805702ba08b404f80a7016e04bc1408e3e816f0e3419b920d07a20ffc79a8250813f000403a806f00b602e400b822d013e1a8c16386e70ec22f2410e83770281027e03a806f00b602e40ae805100ae03dc04f8f9908ca029a02dc0a500ea01bc02d80f7013e0af47b3815d045a04bc0a085850c4d016e03a806f00a2015c02d86bb016e187c31080a701be13041d18e8a816f000403a806f0b7a0b0c00b817b014a3b8c097845f06ee0252052c07500de12bc000407582ba08b402d8075017204140ea407580a2015c02d800f054200341168075014e046c3638595013e1b7c17b82cb0e36035c1e280df2012067a02dc00101760322028c3eb002f07d407e80a5016e02f400b805100b603ec076815d045a11940ca800f05422a347b387310896107c39380ff0222484205ec01700a2016c25180fa814b016c07d8171002e014425180ed0d5a04040fa80a50ef61dac3709278814b08b4076841f08c20ddc0874017817a0654317805b01f607d400b810f014a022205ec05b01f60b040b880ed0ac60fa40ae822d00ae0e340fa80d70b7a08945c080ff083d01d625f815d200e041a02dc07503e603f403a86bb045a016c084819504ee3a2c072821080eb08b402d8109032a0b0c05e80b680b703f407686ad00a201d40ca805b001a003c3598bb305420b3c0ec80b709c63c5c50d811c80eb098c02881f502ba128430f80fd045a03b435685bd094a1ebc3938075024a107c1fb87ff0286122207ec10f017607d2072c4af03e902f607b81f501da12bc7b3815d045a474420f40bb88c216ec072811f0176120c3cb876d0ee61d5c3cd87330846045c1fa80bd01fa065445080b681fb17c407e88a112de027c2f680ef1dee11e41f2916f131903f6037812312fd02f605d80e50be202f407e85f101ca02ec05e811f09061e5c3b9873311420fcc04f40bd832a02dc12e9253024902ee2dd85f101ca172423080bb01da065405e84730ac6))) (q (q (ReplayFast.packedGroup 6 0x3dc009847323a20f8c0664025804603dc239844b00060004325802504b6431409040259ef6004c04d83e3093a474406a814b02120172011c0f70026112c01180bf004a02bc137809b08e600f48e8864b1ef612740a580ab0212012a012c6b1089611bc40380c4804703dc009844b004600dc022864b004a11cc02391d10751011e07b801321b212741f091d1029604240df4025808a00dc07b8013089611bc023800d04d2095c271802501c205da023c0f7002611bc01b80450c96095c03f4045806e008c07b80130896436415a83e9007a05ac0a4849307aa3e6401d82c4806f0544011810301ee004c01b856305862e2201bc07b00760f540dc40238d5a03dc009844b006e05447b687690ebe12c40dc81a307aa47447cc838300460d9201bc44b1ef60aec01b825b00c100f68e88148806f0f840ba80f700062864643403581ee004c001858507aa47448228339071e06c423983751f720bba013c58d20c1004e00e80130d3e02c41ea8114802707cc04a83f30316025400183e102fa321c056801305760af415280cb0312076c03981b71099004e0018095004e062c00985f11c723e3c1f0817d190e06cc39586fd039d009e0c18115037602740018c8707aa3e64039825f02fe1b1c065401da0b6004e01a80f7004e000c08a83d5190e16147728035004e0074009800303620a3423e8ad2806b009c018c2f70029009e00e800f0026000c018836d036209dc15a82c3004d00c600e8013000600d4027803f00aa3c4431281ed048a155c0184035836203dc027801d00261834307860704ea3c4402f802988fa1952013c3f100f5008682a8b0706e6497a00ec01307de0fc40574013800608ac009818f013a00740108c431aa636e400d850f235631bc65440218456004c0c7801d002a02740cb847d000630c46a2801b1979007613b8015800606c2009c0150456000c0d8827701ee00dc0e9801305b2199400e80d7160e42646438114803b08ac01b80f703a6004c04a858d05b21994561801d003611f4618401d8006035c65e401b81ee074c2938206802b08ac00181b104ee03dc01b81d30026023416c40138006003c0038049013a362c6e5844f0de62f1a001c0210026016400e82f70006006c04440038042000c00e8055002a00a485283c10cca0b5a00ec0f703ce008400980150052009c0448a59003a2f3c09b401d803a35842ae4027802a00840148027214a0b42013c021002a00a485280f703c2008400181e700d6364400a8029213e0f02009c013002a0e02009c1af0026078411b80552095004e0018021035e004c7a18085004e07740358bcc804f004c0d781f31fe600d2009c1af002a009c02a81f3006a069c6ff81a906960d4c009403580420bf402a803f002a000c5cd905f016a0d4c04e92770cb60f0c7ca4027804206bc0d0805904c900860d78003004200fc102805521462e6c209910521f5008607b81e10b9e01d40a74015802a008401380f703c2053a013c021002a01540f9904b029d00860d780030a9a00cc12480150006146c02790590052009c02a82fb093e21d401a803d03523fcc194831b204e3bfc7e28b3900f2008470380b51a72163402d826d03f500f628d804f20be1a3a01ac1f3004f00cc001802901ee075c0d085cf03c23f1c01982490a36013c1be816d071604cc03c8214802b000c014803f01ee0f5400a4003805206bc0018fed007e03dc0d081e1004e013c5f18617007e03dc1ea8166804f06bc0018fed007e03dc0f081dd0342075c01480d71fda00fc098836702761a6c0138be3075a36d41338b450069000e0d78029008a03dc0fe81d7034207740d281e1008e04e409f8a590442031c02b867f00a2013c01382210ab6147487b889b0006030401e83b0804f020403c802680a30144172806480a300cc0138079012e0142023c05900c606bc02281a101ee00a41ea804312fa058c023811480c701140d7806280cb185c0b2804280c7185c0d0897d0789011615081af005207cc01f805505fa0884033815b02c2011428380651cfe01b40d48063079e15f403784cf14d20dec28e835f21d60f6c23a8311152501be01f8221027e01bc089844116b60dfc22e819080c706bc01f822103e60bf4033806d049a011473f80550b5201dc0319277019e01bc10d80b9056501de0d7803f044207cc17e82fb00ce01b4126816f0b5206a403280290112104c26787f50a3a0a9c26583c080db01548384067835e00fc11082fb05fa01540f9806702d2092c069886e80cf06bc01f822105f627cc02a806702560464044806d097e0b5a036c12b0112019c2678029078100c67f6830105fe0a52014c06d077600c447f8029198e326a014c07700da0eec8d5803106760e9447f88fb06321ce401486c5081616346af84ed0be2089203bc06d077646ac018833b074a23fc18e80290122102a014c8ff006201b40a787390d8a01f41dd91ab035e0cec6a28c310e8a348401e80b5005201da03ec1af0062010a03bc5a500d6015406e406b803e068416c804d82664202014c04d03ce0f2c014403180d601b41c8803f0062020c07b81af03ae009c09885cf0d3501ae035811480eb00c4139406b80ea00fc07b81af070243342e7837b087201ac26b4075877601b604481af00da01d434881fd0aa214c40f480e90326060493b8ec50f02) (ReplayFast.packedGroup 5 0x460188005800a00240098010800b0024008851b0b4a007c813803d000a182c30280f71ea208d40b7401180220024019909100d1004600a80f700121344008804f006606bc23e81d1005e00142ce8923019e00b2017c00909a200440e8847d009e3c34016cb5b0291004e28d800e801300240168012801f409400790888013002423e802e801300bc02180f70012124402a8b9a801300dc004404384e203da017c03701ee00fc0178042806f00741c08037002900f60d8801f05b207740d0804c80730e0400b403785ee005a01ac433001a2ab2017c229001100b60018380804f0dfc59c833701ce0572012c009092205ca011c34f002d0076001801c802f004c07b40078922329a002c2430382300416c815f041602040548a588007000c0d88005006e02241e1804f0076005c359800f001a181c01a83b91baa1972002c003036200142c78003000e06c423e8cbd009e000c01d81b108fa0cec1a78007235635140e083a501ee074c293802318f20c6428587370be2066c13c402383820e9423e80f703a62f1c37b873f0ece3472003c003007603dc0e98025000e013c61e80231a9d001e0e38513000e0094001803b036203dc0e9834f009e00bc0168df7004e3142017c47d009e000c65a4007804a00140018007009e3722003c0050092001c049803b01ee074c1a78026804b00ec07b81d3004a000c0d8802f00720dac0714039800611f4648402d81ee00b416c402f804a000c01d800501ee074c017800706d6352c2598008805f00ec16c803b000606c407b802d08fa071c65682e719a50096001803b0362001407b8049004a00bc0e382d9005a31541298c46805b0704040807921f20cd40f1820d1291009600181b11882000c61a831508fa0cec1294005807603dc0e980030542013c0128c57036a12cc61881cb076a30d46208239000900960278003004a00b46cc8637096616aa016c025009e46ac01d80f703a600b401c8db9087e2f1c77686f707da1cfc5e940398076000c012802d054203dc0e981c509a6383425985c6805b0a840018233096632f2012c04f000606c412d834f0896072c0128d511732353c2c6802d1da60ed42768b050e72191c32186410a46148436287771cd6357a012c1cb009e00ec07b81d30072008c6fa802d076a00ec02791ab01ee074c1a78f370e6e1cec76e878d033a137c16183f30ad5008e8d58d9700a610fa00bc03b002e009404f40178046005a01dc1f3002a0154825803f05ee053a01bc505007600f401b80f7029a49dc167843b009e00fc02a8407060e306201ec01300760f540a680378076131402783c0804b008c1f980250046)) (q (ReplayFast.packedGroup 4 0x74002800105ee000c1c080d90a36003c13b80128007001406c800105ee09dc0064001800600140d78007070203dc040807901b20efc18f83bb07aa00041d081570c16181400c908905aa0d5424a4001800225ac13c8201002204cc0958a59001602a47f09257019e409459c8dab0291001e00280d9070200040e080330a9a01c415c86550012001c2b7802501210066000908900e23dc438c81fe80230364009800d0082106a006c0270fb500260008ca8800b000c00282f704ee09c423e80550826084c009400581ae0e04002803304120024008800d204e004e0138f7080230004038851b13d63d042e6400985b2196c00f830905a1001600081af069e002403887db045e03dc0e98004801306bc07b82d90032104c295803303c900160008ca7000a3244457819e800b00041748ca68003005401d8013000a4164027803508fa00246158c2f186230a42c68001081e30b2004c00520b200d405880f707aa11f402781af005600441b781970042006c69f81f7001a0022010c009001a07dc65d401b83a60344236801a802303dc0e98d3b1a72144c011858d20c232e2002c00500220bdc01440118022004e00e8038802306bc0278293000a11f482a8b07033e497c01082270be6006c6574009804e1452002c011000a00fc004801300d1) (ReplayFast.packedGroup 0 0xa803b002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27233 : (runProg 6 (evenMask 217) (s27233,get4 s27233 0) p27233).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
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
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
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
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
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
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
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
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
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
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h22 h26 h40 h48 h68 h70 h76 h82 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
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
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s27233 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4118 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5154,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2122,(R Z6594 u118 118),Z2122,Z2122⟩,⟨Z3097,(R Z7459 u118 118),Z3097,Z3097⟩⟩,⟨⟨(R u70 Z291 70),Z4588,(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1470,Z5664,Z1470,Z1470⟩,⟨Z2312,(R (R Z6854 u68 68) u118 118),Z2312,Z2312⟩,⟨(R u127 Z3249 127),(R Z7739 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4849,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u88 Z1650 88),Z5791,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2538 113),(R Z7118 u10 10),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3536⟩,⟨⟨(R u79 Z787 79),(R Z4991 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z6140 u10 10),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2849 127),(R Z7240 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4332,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z1292 26),Z5184,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2153,(R (R Z6735 u10 10) u68 68),Z2153,Z2153⟩,⟨(R u63 Z3128 63),Z7592,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4668 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1500,Z5716,Z1500,Z1500⟩,⟨(R u48 Z2351 48),(R (R Z7047 u10 10) u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3266 63),(R Z7813 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z694 u10 10),Z4867,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1751,(R Z5817 u106 106),Z1751,Z1751⟩,⟨(R u49 Z2595 49),(R (R Z7143 u10 10) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3594⟩,⟨⟨(R u84 Z948 84),(R Z5016 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1922,(R Z6186 u82 82),Z1922,Z1922⟩,⟨(R u113 Z2943 113),(R (R Z7262 u82 82) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4470,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1369,(R Z5489 u106 106),Z1369,Z1369⟩,⟨Z2236,(R (R (R Z6761 u68 68) u82 82) u116 116),Z2236,Z2236⟩,⟨Z3186,Z7655,Z3186,Z3186⟩⟩,⟨⟨(R u65 Z437 65),(R Z4743 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 (R u22 Z1517 22) 26),Z5740,(R u26 (R u22 Z1517 22) 26),(R u26 (R u22 Z1517 22) 26)⟩,⟨Z2383,(R Z7069 u10 10),Z2383,Z2383⟩,Z3317⟩,⟨⟨Z720,(R Z4887 u106 106),Z720,Z720⟩,⟨Z1808,(R Z5850 u106 106),Z1808,Z1808⟩,⟨(R Z2671 u20 20),(R (R Z7168 u10 10) u118 118),(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3641⟩,⟨⟨(R Z1074 u86 86),(R (R Z5036 u76 76) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6298,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z2992,(R Z7305 u118 118),Z2992,Z2992⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4530,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u26 Z1398 26),Z5617,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u48 Z2254 48),(R (R Z6826 u68 68) u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3216,(R Z7694 u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z518 15),Z4803,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5767,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2515 49),(R Z7101 u10 10),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3452⟩,⟨⟨(R u79 Z751 79),(R Z4915 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u40 Z1829 40),(R (R Z6018 u68 68) u116 116),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u22 Z2766 22),(R Z7198 u82 82),(R u22 Z2766 22),(R u22 Z2766 22)⟩,Z3735⟩,⟨⟨(R u88 Z1156 88),Z5118,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6476,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u127 Z3050 127),(R Z7432 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4150,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1247,(R Z5158 u106 106),Z1247,Z1247⟩,⟨(R Z2133 u106 106),Z6658,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3109,(R Z7481 u118 118),Z3109,Z3109⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z4614,(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1480,(R Z5673 u106 106),Z1480,Z1480⟩,⟨(R Z2318 u47 47),(R (R Z6878 u68 68) u116 116),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3253 127),(R Z7761 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4853,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5796 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2543 49),(R Z7123 u10 10),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3542⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5002 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1894,(R Z6152 u10 10),Z1894,Z1894⟩,⟨Z2859,(R (R Z7245 u82 82) u116 116),Z2859,Z2859⟩,Z3800⟩⟩,⟨⟨⟨Z35,Z4350,Z35,Z35⟩,⟨(R u26 Z1299 26),(R Z5457 u106 106),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2203,(R (R Z6742 u10 10) u68 68),Z2203,Z2203⟩,⟨(R u63 Z3140 63),Z7638,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4706,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 (R u22 Z1505 22) 26),Z5723,(R u26 (R u22 Z1505 22) 26),(R u26 (R u22 Z1505 22) 26)⟩,⟨Z2356,(R (R (R Z7051 u10 10) u82 82) u118 118),Z2356,Z2356⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7844 u118 118),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u70 Z702 70),Z4871,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1763 u106 106),Z5826,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2606 49),(R (R Z7149 u10 10) u116 116),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3614⟩,⟨⟨(R u84 Z952 84),(R Z5021 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u40 Z1926 40),(R Z6202 u82 82),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2953 113),(R (R Z7270 u82 82) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4482,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1377,Z5506,Z1377,Z1377⟩,⟨Z2241,(R Z6768 u68 68),Z2241,Z2241⟩,⟨Z3196,Z7673,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z447 65),(R Z4748 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1529,Z5751,Z1529,Z1529⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z7073 u10 10),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3327⟩,⟨⟨(R u15 Z731 15),Z4892,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1814,Z5867,Z1814,Z1814⟩,⟨(R u49 Z2706 49),(R (R Z7172 u10 10) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3649⟩,⟨⟨(R u22 Z1085 22),(R (R Z5041 u76 76) u106 106),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2015,Z6334,Z2015,Z2015⟩,⟨(R (R Z3014 u90 90) u106 106),Z7343,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,Z4002⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z4546,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u26 Z1406 26),(R Z5625 u106 106),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u48 Z2259 48),(R (R Z6836 u68 68) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3225 u118 118),(R Z7710 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z551 79),Z4827,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5772 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2526 113),(R (R Z7105 u10 10) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3460⟩,⟨⟨(R u79 Z757 79),(R Z4957 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1833,(R (R Z6104 u10 10) u82 82),Z1833,Z1833⟩,⟨(R u22 Z2773 22),(R Z7222 u82 82),(R u22 Z2773 22),(R u22 Z2773 22)⟩,Z3758⟩,⟨⟨(R u88 Z1162 88),Z5135,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6494,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u127 Z3061 127),Z7438,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4178,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1280,Z5163,Z1280,Z1280⟩,⟨Z2138,(R Z6696 u118 118),Z2138,Z2138⟩,⟨(R Z3118 u116 116),Z7567,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4622 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1490,(R Z5692 u106 106),Z1490,Z1490⟩,⟨Z2342,(R (R Z7037 u10 10) u82 82),Z2342,Z2342⟩,⟨(R u127 Z3257 127),(R Z7767 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4858,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5801 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2547 49),(R Z7127 u10 10),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3569⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5006 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1901,(R (R Z6162 u10 10) u118 118),Z1901,Z1901⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z7249 u82 82),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,Z3823⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4422,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u26 Z1310 26),Z5470,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2217,(R (R (R Z6746 u10 10) u68 68) u118 118),Z2217,Z2217⟩,⟨(R u127 Z3154 127),Z7642,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z353,Z4730,Z353,Z353⟩,⟨(R u22 Z1509 22),Z5729,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u48 Z2361 48),(R Z7056 u10 10),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7850 u116 116),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4876 u106 106),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1785,Z5835,Z1785,Z1785⟩,⟨(R u113 Z2633 113),(R (R Z7160 u10 10) u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3618⟩,⟨⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R Z5026 u76 76),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u116 116)⟩,⟨Z1932,(R Z6220 u82 82),Z1932,Z1932⟩,⟨Z2961,(R (R Z7285 u82 82) u118 118),Z2961,Z2961⟩,Z3879⟩⟩,⟨⟨⟨Z159,Z4502,Z159,Z159⟩,⟨Z1388,(R Z5601 u106 106),Z1388,Z1388⟩,⟨Z2245,(R Z6783 u68 68),Z2245,Z2245⟩,⟨Z3200,Z7681,Z3200,Z3200⟩⟩,⟨⟨Z455,Z4758,Z455,Z455⟩,⟨(R (R Z1547 u86 86) u90 90),Z5756,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7078 u10 10),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3357⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4897,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u40 Z1819 40),(R (R Z5960 u10 10) u68 68),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2738 113),(R (R Z7185 u82 82) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3665⟩,⟨⟨(R (R u22 (R Z1102 u6 6) 22) u24 24),(R Z5048 u76 76),(R (R u22 (R Z1102 u6 6) 22) u24 24),(R (R u22 (R Z1102 u6 6) 22) u24 24)⟩,⟨(R Z2024 u104 104),Z6346,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3018,Z7387,Z3018,Z3018⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4562 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u84 Z1425 84),(R Z5635 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z6840 u68 68),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R Z3229 u118 118),Z7726,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R Z562 u76 76),Z4832,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1629,Z5778,Z1629,Z1629⟩,⟨(R u113 Z2530 113),(R Z7109 u10 10),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3467⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4981 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u40 Z1837 40),(R Z6112 u10 10),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u63 Z2815 63),(R Z7227 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3763⟩,⟨⟨Z1181,(R Z5141 u106 106),Z1181,Z1181⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z6522 u116 116),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z3071,(R Z7442 u118 118),Z3071,Z3071⟩,(R Z4086 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4322,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1286 u90 90),(R Z5172 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2144,(R Z6708 u116 116),Z2144,Z2144⟩,⟨(R Z3122 u116 116),Z7584,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4653 u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1495,(R Z5710 u106 106),Z1495,Z1495⟩,⟨Z2347,(R (R Z7042 u10 10) u82 82),Z2347,Z2347⟩,⟨(R u127 Z3261 127),(R (R Z7794 u116 116) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z669,Z4862,Z669,Z669⟩,⟨Z1735,Z5809,Z1735,Z1735⟩,⟨(R u49 Z2551 49),(R Z7133 u10 10),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3579⟩,⟨⟨Z917,(R Z5012 u76 76),Z917,Z917⟩,⟨Z1917,(R Z6169 u82 82),Z1917,Z1917⟩,⟨(R u49 Z2927 49),(R (R Z7255 u82 82) u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4450,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1343,Z5479,Z1343,Z1343⟩,⟨Z2224,(R (R Z6752 u68 68) u82 82),Z2224,Z2224⟩,⟨(R u127 Z3165 127),Z7648,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4739 u76 76),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨(R u26 Z1513 26),(R Z5733 u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨Z2365,(R Z7063 u10 10),Z2365,Z2365⟩,(R u127 Z3295 127)⟩,⟨⟨(R u70 Z714 70),Z4882,(R u70 Z714 70),(R u70 Z714 70)⟩,⟨Z1797,(R Z5841 u106 106),Z1797,Z1797⟩,⟨(R Z2645 u116 116),(R (R Z7164 u10 10) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3633⟩,⟨⟨Z1065,(R Z5030 u76 76),Z1065,Z1065⟩,⟨Z1941,(R Z6230 u82 82),Z1941,Z1941⟩,⟨(R u26 Z2978 26),(R (R (R Z7290 u82 82) u116 116) u118 118),(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z3885⟩⟩,⟨⟨⟨Z194,Z4518,Z194,Z194⟩,⟨Z1393,Z5609,Z1393,Z1393⟩,⟨(R u48 Z2249 48),(R Z6792 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3209,(R Z7687 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4763,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5761 u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u48 (R u40 Z2468 40) 48),(R Z7095 u10 10),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,Z3433⟩,⟨⟨(R u79 Z747 79),(R Z4908 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 Z1824 40),(R Z5986 u68 68),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2745 113),(R Z7192 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3716⟩,⟨⟨(R Z1150 u24 24),(R Z5056 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2029,(R Z6440 u116 116),Z2029,Z2029⟩,⟨(R u63 Z3025 63),Z7423,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4030⟩⟩,⟨⟨⟨(R u70 Z282 70),Z4578,(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5653,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R Z6846 u68 68) u118 118),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3238 63),(R Z7731 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z588 u10 10),(R Z4842 u106 106),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1645,Z5787,Z1645,Z1645⟩,⟨(R u113 Z2534 113),(R Z7114 u10 10),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3506⟩,⟨⟨(R u15 Z766 15),(R Z4985 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z6130 u10 10),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u127 Z2840 127),(R (R Z7236 u82 82) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3769⟩,⟨⟨(R u88 (R u84 Z1225 84) 88),Z5148,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2095,(R Z6558 u116 116),Z2095,Z2095⟩,⟨Z3091,(R Z7451 u118 118),Z3091,Z3091⟩,(R Z4100 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4130,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1235,Z5155,Z1235,Z1235⟩,⟨Z2125,(R Z6620 u116 116),Z2125,Z2125⟩,⟨Z3100,(R Z7466 u118 118),Z3100,Z3100⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z4590,(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1471,(R Z5665 u106 106),Z1471,Z1471⟩,⟨Z2313,(R Z6855 u68 68),Z2313,Z2313⟩,⟨(R u127 Z3250 127),(R Z7756 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4850,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1655,Z5793,Z1655,Z1655⟩,⟨(R u113 Z2540 113),(R Z7119 u10 10),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3538⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4993 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1871,(R Z6146 u10 10),Z1871,Z1871⟩,⟨(R u127 Z2850 127),(R Z7242 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4338,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1293 26),Z5186,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2159 u10 10),(R (R Z6736 u10 10) u68 68),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u63 Z3137 63),Z7626,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4682,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1501 26),Z5717,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u48 Z2352 48),(R (R Z7048 u10 10) u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7836,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R Z695 u6 6),Z4868,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R Z1759 u106 106),(R Z5818 u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2596 49),(R Z7144 u10 10),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3595⟩,⟨⟨(R u84 Z949 84),(R Z5018 u76 76),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1923,(R Z6190 u82 82),Z1923,Z1923⟩,⟨(R u113 Z2946 113),(R (R Z7263 u82 82) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4474,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1370,(R Z5491 u106 106),Z1370,Z1370⟩,⟨Z2237,(R (R (R Z6762 u68 68) u82 82) u118 118),Z2237,Z2237⟩,⟨Z3192,Z7662,Z3192,Z3192⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4744 u76 76) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 (R u22 Z1518 22) 26),Z5745,(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,⟨Z2384,(R Z7070 u10 10),Z2384,Z2384⟩,Z3318⟩,⟨⟨(R u15 Z726 15),(R Z4888 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1809,(R Z5851 u106 106),Z1809,Z1809⟩,⟨(R Z2672 u20 20),(R Z7169 u10 10),(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3642⟩,⟨⟨Z1075,(R (R Z5037 u76 76) u106 106),Z1075,Z1075⟩,⟨Z1977,Z6310,Z1977,Z1977⟩,⟨Z3002,Z7331,Z3002,Z3002⟩,Z3978⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4534,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1400,(R Z5618 u106 106),Z1400,Z1400⟩,⟨(R u48 Z2255 48),(R (R Z6827 u68 68) u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3219,(R Z7695 u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z519 15),(R Z4806 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5768 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2520 49),(R Z7102 u10 10),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3454⟩,⟨⟨(R u79 Z752 79),(R Z4918 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u40 Z1830 40),(R (R Z6020 u68 68) u116 116),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u22 Z2768 22),(R (R Z7199 u82 82) u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3739⟩,⟨⟨(R u88 Z1158 88),Z5127,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z6482 u116 116),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u127 Z3051 127),Z7433,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4152,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1273,Z5159,Z1273,Z1273⟩,⟨(R Z2134 u106 106),(R Z6664 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3110,(R Z7484 u118 118),Z3110,Z3110⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z4615,(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1481,Z5678,Z1481,Z1481⟩,⟨(R Z2319 u47 47),(R (R (R Z6881 u68 68) u116 116) u118 118),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3254 127),Z7762,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4854,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5797 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),(R Z7124 u10 10),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3563⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5003 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1896,(R Z6156 u10 10),Z1896,Z1896⟩,⟨Z2870,(R (R Z7246 u82 82) u118 118),Z2870,Z2870⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4358,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u26 Z1301 26),Z5464,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2211 u47 47),(R (R Z6743 u10 10) u68 68),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3151 127),Z7639,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4722,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1506 26),Z5724,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2358,(R (R Z7052 u10 10) u82 82),Z2358,Z2358⟩,⟨(R u63 Z3271 63),Z7845,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u70 Z705 70),Z4873,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1765,Z5827,Z1765,Z1765⟩,⟨(R u49 Z2609 49),(R (R Z7150 u10 10) u118 118),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3615⟩,⟨⟨(R u84 Z953 84),(R (R Z5022 u76 76) u106 106),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R u40 Z1927 40),(R Z6210 u82 82),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2955 113),(R Z7278 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4486 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1381,Z5598,Z1381,Z1381⟩,⟨Z2242,(R (R Z6777 u68 68) u118 118),Z2242,Z2242⟩,⟨Z3197,Z7677,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z449 65),(R Z4749 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1530,Z5753,Z1530,Z1530⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7074 u10 10),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3328⟩,⟨⟨(R u15 Z732 15),Z4893,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1815,Z5872,Z1815,Z1815⟩,⟨(R u49 Z2707 49),(R Z7173 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3651⟩,⟨⟨(R u22 Z1094 22),(R Z5044 u76 76),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2016,(R Z6338 u116 116),Z2016,Z2016⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z7351 u118 118),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z4006⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z4550,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u26 Z1407 26),Z5630,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u48 Z2260 48),(R (R Z6837 u68 68) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3226,Z7719,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z555 79),Z4828,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1606,(R Z5773 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2527 113),(R Z7106 u10 10),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3462⟩,⟨⟨(R u15 Z759 15),(R (R Z4959 u76 76) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1834,(R Z6106 u10 10),Z1834,Z1834⟩,⟨Z2774,(R Z7223 u82 82),Z2774,Z2774⟩,Z3759⟩,⟨⟨(R u88 Z1165 88),Z5137,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z6498,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u127 Z3062 127),Z7439,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4078 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4182,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1282 u90 90),Z5164,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2139,(R (R Z6702 u116 116) u118 118),Z2139,Z2139⟩,⟨(R Z3119 u116 116),(R Z7576 u118 118),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z309 15),Z4638,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1491,Z5705,Z1491,Z1491⟩,⟨Z2343,(R (R Z7038 u10 10) u82 82),Z2343,Z2343⟩,⟨(R u127 Z3258 127),(R Z7768 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4859,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5804,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2548 49),(R Z7128 u10 10),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3572⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5009 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1905,(R (R Z6164 u10 10) u118 118),Z1905,Z1905⟩,⟨Z2912,(R Z7252 u82 82),Z2912,Z2912⟩,Z3830⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4426,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u26 (R Z1311 u10 10) 26),Z5471,(R u26 (R Z1311 u10 10) 26),(R u26 (R Z1311 u10 10) 26)⟩,⟨Z2218,(R (R Z6747 u10 10) u68 68),Z2218,Z2218⟩,⟨(R u127 Z3162 127),Z7644,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4733 u76 76),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1510,Z5730,Z1510,Z1510⟩,⟨(R u48 Z2362 48),(R Z7057 u10 10),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3291 127),(R Z7851 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u70 Z711 70),Z4878,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1788,Z5836,Z1788,Z1788⟩,⟨(R u113 Z2634 113),(R (R Z7161 u10 10) u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3619⟩,⟨⟨Z1023,(R Z5027 u76 76),Z1023,Z1023⟩,⟨(R u40 Z1935 40),(R (R Z6222 u82 82) u116 116),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2965,(R Z7286 u82 82),Z2965,Z2965⟩,Z3880⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4506,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1389,Z5605,Z1389,Z1389⟩,⟨Z2246,(R Z6784 u68 68),Z2246,Z2246⟩,⟨Z3201,(R Z7683 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4759,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5758,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7079 u10 10) u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3359⟩,⟨⟨(R u79 Z742 79),Z4901,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1821,(R (R Z5962 u68 68) u82 82),Z1821,Z1821⟩,⟨(R u113 Z2739 113),(R (R Z7186 u82 82) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3697⟩,⟨⟨Z1129,(R Z5050 u76 76),Z1129,Z1129⟩,⟨(R Z2025 u104 104),Z6406,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3019 63),(R Z7397 u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4564 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1427,(R Z5636 u106 106),Z1427,Z1427⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z6843 u68 68),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3232 63),(R Z7728 u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z573,Z4833,Z573,Z573⟩,⟨(R Z1630 u24 24),Z5780,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2531 113),(R Z7110 u10 10),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3498⟩,⟨⟨(R u15 Z763 15),(R Z4982 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1838,(R Z6120 u10 10),Z1838,Z1838⟩,⟨(R u63 Z2826 63),(R Z7233 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3764⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),Z5145,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z6524 u116 116),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z3085,Z7443,Z3085,Z3085⟩,(R (R Z4094 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4326,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1287,(R Z5173 u106 106),Z1287,Z1287⟩,⟨Z2147,(R Z6710 u118 118),Z2147,Z2147⟩,⟨(R Z3123 u116 116),(R Z7585 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4654 u106 106),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1496,Z5712,Z1496,Z1496⟩,⟨Z2348,(R (R Z7043 u10 10) u82 82),Z2348,Z2348⟩,⟨(R u127 Z3263 127),(R Z7795 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,Z4863,Z671,Z671⟩,⟨Z1736,Z5810,Z1736,Z1736⟩,⟨(R u113 Z2575 113),(R (R Z7134 u10 10) u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3589⟩,⟨⟨(R Z939 u20 20),(R Z5013 u76 76),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1918,(R Z6170 u82 82),Z1918,Z1918⟩,⟨(R u49 Z2929 49),(R Z7256 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4458,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1355,(R Z5481 u106 106),Z1355,Z1355⟩,⟨Z2229,(R (R Z6753 u68 68) u82 82),Z2229,Z2229⟩,⟨(R u127 Z3166 127),(R Z7649 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z406,(R Z4740 u76 76),Z406,Z406⟩,⟨(R u22 Z1514 22),(R Z5735 u106 106),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2366,(R Z7064 u10 10),Z2366,Z2366⟩,(R u127 Z3297 127)⟩,⟨⟨(R u70 Z715 70),(R Z4883 u106 106),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1798,(R Z5842 u106 106),Z1798,Z1798⟩,⟨Z2668,(R (R Z7165 u10 10) u118 118),Z2668,Z2668⟩,Z3635⟩,⟨⟨(R Z1070 u86 86),(R Z5033 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u70 Z1957 70),Z6242,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u26 Z2981 26),(R (R Z7291 u82 82) u116 116),(R u26 Z2981 26),(R u26 Z2981 26)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4522,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1394,(R Z5610 u106 106),Z1394,Z1394⟩,⟨Z2251,(R Z6818 u68 68),Z2251,Z2251⟩,⟨Z3210,Z7689,Z3210,Z3210⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4765,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5763,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z7096 u10 10),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,Z3434⟩,⟨⟨(R u79 Z748 79),(R Z4910 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 Z1825 40),(R Z5990 u68 68),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2750 u118 118),(R Z7193 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3719⟩,⟨⟨(R Z1151 u24 24),Z5092,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z6442 u118 118),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u63 Z3037 63),Z7429,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4032⟩⟩,⟨⟨⟨(R u70 Z284 70),Z4580,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1447,(R Z5656 u106 106),Z1447,Z1447⟩,⟨Z2300,(R Z6851 u68 68),Z2300,Z2300⟩,⟨(R u63 Z3241 63),(R Z7732 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z590,Z4844,Z590,Z590⟩,⟨(R u88 Z1646 88),Z5788,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2535 113),(R (R Z7115 u10 10) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3527⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4988 u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R Z6132 u10 10),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2841 127),(R Z7237 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3773⟩,⟨⟨(R u88 (R u84 Z1226 84) 88),Z5149,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2107,(R Z6560 u116 116),Z2107,Z2107⟩,⟨Z3094,Z7455,Z3094,Z3094⟩,(R Z4110 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4142,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z1236 26),Z5156,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2130 u106 106),(R Z6622 u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3101,Z7478,Z3101,Z3101⟩⟩,⟨⟨(R u70 Z295 70),(R Z4594 u106 106),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1478,Z5669,Z1478,Z1478⟩,⟨(R Z2316 u47 47),(R (R Z6861 u68 68) u118 118),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u127 Z3251 127),Z7759,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4851,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5794,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,(R Z7120 u10 10),Z2541,Z2541⟩,Z3539⟩,⟨⟨Z811,(R Z4999 u76 76),Z811,Z811⟩,⟨Z1886,(R Z6148 u10 10),Z1886,Z1886⟩,⟨(R u127 Z2852 127),(R Z7243 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3797⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4342 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1295 26),Z5190,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R Z2162 u10 10),(R (R Z6737 u10 10) u68 68),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u63 Z3138 63),Z7629,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4698,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u22 Z1502 22),(R Z5718 u106 106),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2354,(R (R Z7049 u10 10) u82 82),Z2354,Z2354⟩,⟨(R u63 Z3268 63),(R Z7837 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z696 u6 6) u10 10),(R Z4869 u106 106),(R (R Z696 u6 6) u10 10),(R (R Z696 u6 6) u10 10)⟩,⟨(R Z1760 u106 106),(R Z5820 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2597 49),(R Z7146 u10 10),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3596⟩,⟨⟨(R u84 Z950 84),(R Z5019 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1924,(R Z6194 u82 82),Z1924,Z1924⟩,⟨(R u113 Z2947 113),(R Z7267 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4476,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1371,(R Z5492 u106 106),Z1371,Z1371⟩,⟨Z2238,(R (R Z6763 u68 68) u82 82),Z2238,Z2238⟩,⟨Z3194,Z7663,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z441 65),(R Z4745 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1519 26),Z5746,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2394,(R Z7071 u10 10),Z2394,Z2394⟩,Z3320⟩,⟨⟨(R u15 Z727 15),Z4889,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1812,Z5860,Z1812,Z1812⟩,⟨(R Z2673 u20 20),(R (R (R Z7170 u10 10) u116 116) u118 118),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3644⟩,⟨⟨(R u22 Z1081 22),(R (R Z5039 u76 76) u106 106),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u40 Z1978 40),Z6314,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z3012 u106 106),Z7332,(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3980⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z4542,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1401,Z5622,Z1401,Z1401⟩,⟨Z2257,(R Z6829 u68 68),Z2257,Z2257⟩,⟨Z3222,(R Z7703 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z531 15),Z4808,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5769 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2524 49),(R Z7103 u10 10),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3456⟩,⟨⟨(R u79 Z753 79),(R Z4919 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u40 Z1831 40),(R (R Z6022 u68 68) u118 118),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u22 Z2769 22),(R Z7215 u82 82),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3741⟩,⟨⟨(R u88 Z1159 88),Z5128,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z2040 40),(R Z6484 u116 116),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3056 127),Z7434,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4162 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1274,Z5160,Z1274,Z1274⟩,⟨Z2135,(R Z6680 u116 116),Z2135,Z2135⟩,⟨Z3113,(R (R Z7486 u116 116) u118 118),Z3113,Z3113⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z4616,(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨Z1482,Z5685,Z1482,Z1482⟩,⟨Z2338,(R (R Z6882 u68 68) u116 116),Z2338,Z2338⟩,⟨(R u127 Z3255 127),(R Z7763 u116 116),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4856,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5799 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2545 49),(R (R Z7125 u10 10) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3564⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5004 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1899,(R (R Z6158 u10 10) u116 116),Z1899,Z1899⟩,⟨(R u40 Z2871 40),(R Z7247 u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4362,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u26 Z1303 26),Z5465,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2214 u47 47),(R (R Z6744 u10 10) u68 68),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3152 127),(R Z7640 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4724,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1507 26),(R Z5725 u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u48 Z2359 48),(R Z7053 u10 10),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7846 u116 116) u118 118),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u70 Z706 70),Z4874,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1782,Z5829,Z1782,Z1782⟩,⟨(R u49 Z2610 49),(R Z7158 u10 10),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3616⟩,⟨⟨Z969,(R Z5023 u76 76),Z969,Z969⟩,⟨Z1929,(R Z6214 u82 82),Z1929,Z1929⟩,⟨(R u113 Z2956 113),(R Z7283 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4490,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1382,Z5599,Z1382,Z1382⟩,⟨(R u48 Z2243 48),(R Z6781 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3198,(R Z7679 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u65 Z450 65),(R Z4750 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1536,(R Z5754 u106 106),Z1536,Z1536⟩,⟨(R Z2398 u112 112),(R Z7076 u10 10),(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3351⟩,⟨⟨(R u15 Z735 15),Z4895,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1817,(R Z5942 u116 116),Z1817,Z1817⟩,⟨(R u49 Z2713 49),(R Z7177 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3661⟩,⟨⟨(R (R u22 (R Z1097 u6 6) 22) u24 24),(R Z5045 u76 76),(R (R u22 (R Z1097 u6 6) 22) u24 24),(R (R u22 (R Z1097 u6 6) 22) u24 24)⟩,⟨Z2019,(R Z6340 u116 116),Z2019,Z2019⟩,⟨(R (R Z3016 u90 90) u106 106),Z7352,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4554,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u26 Z1410 26),Z5631,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u48 Z2261 48),(R Z6838 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3227 u118 118),(R Z7724 u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z556 79),Z4829,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1627 u24 24),Z5776,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2528 113),(R Z7107 u10 10),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3463⟩,⟨⟨(R u15 Z760 15),(R Z4964 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1835 40),(R Z6108 u10 10),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2806,(R (R Z7225 u82 82) u118 118),Z2806,Z2806⟩,Z3760⟩,⟨⟨Z1167,Z5138,Z1167,Z1167⟩,⟨(R u40 Z2046 40),Z6514,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R u127 Z3063 127),Z7440,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4082 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4186,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1283 u90 90),Z5169,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2141,(R (R Z6704 u116 116) u118 118),Z2141,Z2141⟩,⟨Z3120,Z7577,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z314 15),Z4640,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1492,Z5708,Z1492,Z1492⟩,⟨Z2344,(R (R Z7040 u10 10) u82 82),Z2344,Z2344⟩,⟨(R u127 Z3259 127),(R Z7788 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4860,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1712,Z5805,Z1712,Z1712⟩,⟨(R u49 Z2549 49),(R Z7131 u10 10),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3574⟩,⟨⟨(R u26 (R u22 Z881 22) 26),(R Z5010 u76 76),(R u26 (R u22 Z881 22) 26),(R u26 (R u22 Z881 22) 26)⟩,⟨Z1911,(R Z6166 u10 10),Z1911,Z1911⟩,⟨(R u49 Z2920 49),(R Z7253 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4432,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u26 (R Z1314 u10 10) 26),Z5472,(R u26 (R Z1314 u10 10) 26),(R u26 (R Z1314 u10 10) 26)⟩,⟨Z2219,(R (R Z6748 u68 68) u82 82),Z2219,Z2219⟩,⟨(R u127 Z3163 127),Z7646,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4736 u76 76),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨(R u26 (R u22 Z1511 22) 26),Z5731,(R u26 (R u22 Z1511 22) 26),(R u26 (R u22 Z1511 22) 26)⟩,⟨(R u48 Z2363 48),(R Z7058 u10 10),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3292 127),(R (R Z7852 u116 116) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u70 Z712 70),Z4880,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1789,(R Z5838 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2635 113),(R Z7162 u10 10),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3620⟩,⟨⟨(R u22 Z1025 22),(R Z5028 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u40 Z1936 40),(R (R Z6224 u82 82) u116 116),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u26 Z2969 26),(R (R Z7288 u82 82) u118 118),(R u26 Z2969 26),(R u26 Z2969 26)⟩,Z3881⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4510,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1390,Z5606,Z1390,Z1390⟩,⟨(R u48 Z2247 48),(R (R Z6790 u68 68) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3202,Z7684,Z3202,Z3202⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4760,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1550 u86 86),Z5759,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7080 u10 10) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3397⟩,⟨⟨(R u79 Z743 79),Z4902,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1822,(R Z5970 u68 68),Z1822,Z1822⟩,⟨(R u113 Z2743 113),(R Z7190 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3708⟩,⟨⟨Z1141,(R Z5054 u76 76),Z1141,Z1141⟩,⟨(R Z2027 u104 104),Z6414,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z3023 63),Z7412,(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4568,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u84 Z1429 84),(R Z5637 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6844 u68 68),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3233 63),Z7729,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z585,Z4836,Z585,Z585⟩,⟨(R Z1631 u24 24),Z5782,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2532 113),(R Z7112 u10 10),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3500⟩,⟨⟨(R u15 Z764 15),(R Z4983 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1846,(R Z6122 u10 10),Z1846,Z1846⟩,⟨(R u127 Z2834 127),(R Z7234 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3765⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),Z5146,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2083,(R Z6526 u118 118),Z2083,Z2083⟩,⟨Z3086,Z7444,Z3086,Z3086⟩,(R (R Z4096 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4329,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z1289 26),(R Z5175 u106 106),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2148,(R (R (R Z6731 u10 10) u68 68) u82 82),Z2148,Z2148⟩,⟨Z3124,(R Z7586 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z320 15),(R Z4662 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1497,Z5714,Z1497,Z1497⟩,⟨(R u48 Z2349 48),(R (R Z7044 u10 10) u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3264,Z7811,Z3264,Z3264⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z4865,(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨Z1737,Z5814,Z1737,Z1737⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R Z7135 u10 10) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,Z3591⟩,⟨⟨(R Z940 u20 20),(R (R Z5014 u76 76) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1919,(R Z6174 u82 82),Z1919,Z1919⟩,⟨(R u49 Z2932 49),(R Z7259 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4460,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1356,Z5486,Z1356,Z1356⟩,⟨Z2230,(R (R Z6754 u68 68) u82 82),Z2230,Z2230⟩,⟨Z3177,(R Z7650 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z426 1),(R Z4741 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u22 Z1515 22),(R Z5736 u106 106),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2367,(R (R Z7066 u10 10) u118 118),Z2367,Z2367⟩,(R u127 Z3299 127)⟩,⟨⟨Z716,(R Z4884 u106 106),Z716,Z716⟩,⟨Z1799,(R Z5844 u106 106),Z1799,Z1799⟩,⟨(R Z2669 u20 20),(R Z7166 u10 10),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3637⟩,⟨⟨(R Z1071 u86 86),(R Z5034 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u70 Z1959 70),Z6250,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u26 Z2984 26),(R (R Z7292 u82 82) u118 118),(R u26 Z2984 26),(R u26 Z2984 26)⟩,Z3903⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4524,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u26 Z1395 26),Z5614,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2252,(R Z6819 u68 68),Z2252,Z2252⟩,⟨Z3213,Z7692,Z3213,Z3213⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),Z4766,(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5765,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2509 49),(R Z7097 u10 10),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3437⟩,⟨⟨(R u79 Z749 79),(R Z4911 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1827,(R Z5994 u68 68),Z1827,Z1827⟩,⟨(R u22 Z2757 22),(R Z7194 u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩,Z3722⟩,⟨⟨(R Z1153 u24 24),(R Z5095 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2033 40),Z6446,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z3045 127),Z7430,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4038⟩⟩,⟨⟨⟨(R u70 Z286 70),Z4584,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1468,Z5660,Z1468,Z1468⟩,⟨Z2301,(R Z6852 u68 68),Z2301,Z2301⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7736,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z618,Z4846,Z618,Z618⟩,⟨(R u88 Z1647 88),(R Z5789 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2536 113),(R (R Z7116 u10 10) u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3528⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4989 u76 76),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6134 u10 10),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u127 Z2846 127),(R Z7238 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3774⟩,⟨⟨(R u88 (R u84 Z1227 84) 88),(R Z5150 u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2108,(R Z6562 u118 118),Z2108,Z2108⟩,⟨Z3095,Z7457,Z3095,Z3095⟩,(R Z4112 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4146,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z1239 26),Z5157,(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R Z2131 u106 106),(R Z6624 u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3107,Z7479,Z3107,Z3107⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z4610,(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1479,Z5671,Z1479,Z1479⟩,⟨(R Z2317 u47 47),(R (R Z6875 u68 68) u116 116),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u127 Z3252 127),(R Z7760 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4852 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5795,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2542 49),(R Z7122 u10 10),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3540⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5001 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1892,(R Z6150 u10 10),Z1892,Z1892⟩,⟨Z2855,(R Z7244 u82 82),Z2855,Z2855⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4346,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z1297 26),Z5191,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2189,(R (R Z6738 u10 10) u68 68),Z2189,Z2189⟩,⟨(R u63 Z3139 63),(R Z7632 u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4702,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1503,Z5722,Z1503,Z1503⟩,⟨Z2355,(R (R (R Z7050 u10 10) u82 82) u116 116),Z2355,Z2355⟩,⟨(R u63 Z3269 63),(R Z7841 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4870,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R Z1762 u106 106),(R Z5822 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2598 49),(R Z7147 u10 10),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3613⟩,⟨⟨(R u84 Z951 84),(R Z5020 u76 76),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u40 Z1925 40),(R Z6198 u82 82),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2952 113),(R Z7268 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4478,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1375,(R Z5493 u106 106),Z1375,Z1375⟩,⟨Z2240,(R Z6764 u68 68),Z2240,Z2240⟩,⟨Z3195,(R Z7665 u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z446 65),(R Z4746 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u22 Z1520 22),Z5750,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7072 u10 10),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3325⟩,⟨⟨(R u15 Z728 15),Z4891,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1813,Z5866,Z1813,Z1813⟩,⟨Z2700,(R (R Z7171 u10 10) u116 116),Z2700,Z2700⟩,Z3645⟩,⟨⟨(R u22 Z1083 22),(R (R Z5040 u76 76) u106 106),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u40 Z1983 40),Z6318,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R Z3013 u90 90),Z7338,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z3998⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z4544,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1404,Z5623,Z1404,Z1404⟩,⟨Z2258,(R Z6834 u68 68),Z2258,Z2258⟩,⟨(R Z3224 u118 118),Z7708,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z550 79),Z4811,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5771 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2525 113),(R (R Z7104 u10 10) u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3458⟩,⟨⟨(R u79 Z754 79),(R Z4920 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1832,(R (R Z6102 u10 10) u82 82),Z1832,Z1832⟩,⟨(R u22 Z2771 22),(R Z7216 u82 82),(R u22 Z2771 22),(R u22 Z2771 22)⟩,Z3756⟩,⟨⟨(R u88 Z1161 88),(R Z5131 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z6486 u118 118),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R u127 Z3057 127),Z7435,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4050 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4170,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1277,Z5162,Z1277,Z1277⟩,⟨Z2137,(R Z6692 u116 116),Z2137,Z2137⟩,⟨Z3116,(R Z7487 u116 116),Z3116,Z3116⟩⟩,⟨⟨Z300,(R Z4621 u106 106),Z300,Z300⟩,⟨Z1483,(R Z5690 u106 106),Z1483,Z1483⟩,⟨Z2340,(R (R Z6883 u68 68) u118 118),Z2340,Z2340⟩,⟨(R u127 Z3256 127),(R (R Z7766 u116 116) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4857,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5800 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2546 49),(R (R Z7126 u10 10) u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5005 u76 76) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1900,(R (R Z6160 u10 10) u116 116),Z1900,Z1900⟩,⟨(R u40 Z2873 40),(R Z7248 u82 82),(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3814⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4366,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u26 Z1306 26),(R Z5466 u106 106),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2215 u47 47),(R (R (R Z6745 u10 10) u68 68) u116 116),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u127 Z3153 127),(R Z7641 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z349,Z4726,Z349,Z349⟩,⟨(R u22 Z1508 22),Z5726,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u48 Z2360 48),(R Z7055 u10 10),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3273 63),(R Z7848 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z707,Z4875,Z707,Z707⟩,⟨Z1783,Z5831,Z1783,Z1783⟩,⟨(R u113 Z2632 113),(R Z7159 u10 10),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3617⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z5024 u76 76),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1930,(R Z6218 u82 82),Z1930,Z1930⟩,⟨(R u113 Z2958 113),(R (R Z7284 u82 82) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3878⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4494,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1387,Z5600,Z1387,Z1387⟩,⟨Z2244,(R Z6782 u68 68),Z2244,Z2244⟩,⟨Z3199,(R Z7680 u118 118),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z452 65),Z4757,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1542,Z5755,Z1542,Z1542⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z7077 u10 10),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3352⟩,⟨⟨(R u15 Z738 15),Z4896,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1818,(R (R Z5958 u10 10) u68 68),Z1818,Z1818⟩,⟨(R u49 Z2719 49),(R Z7178 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3663⟩,⟨⟨(R (R u22 (R Z1100 u6 6) 22) u24 24),(R Z5046 u76 76),(R (R u22 (R Z1100 u6 6) 22) u24 24),(R (R u22 (R Z1100 u6 6) 22) u24 24)⟩,⟨Z2022,(R Z6342 u118 118),Z2022,Z2022⟩,⟨(R (R Z3017 u90 90) u106 106),Z7376,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,Z4011⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4560,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1413,(R Z5632 u106 106),Z1413,Z1413⟩,⟨Z2276,(R Z6839 u68 68),Z2276,Z2276⟩,⟨(R Z3228 u118 118),(R Z7725 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4831 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1628 u24 24),Z5777,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2529 113),(R Z7108 u10 10),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3465⟩,⟨⟨(R u15 Z761 15),(R Z4980 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1836 40),(R Z6110 u10 10),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u63 Z2814 63),(R Z7226 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3762⟩,⟨⟨Z1168,Z5139,Z1168,Z1168⟩,⟨(R u48 (R u40 Z2047 40) 48),Z6520,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z3068,(R Z7441 u116 116),Z3068,Z3068⟩,(R Z4084 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4318,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1285 u90 90),Z5170,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2142,(R Z6706 u116 116),Z2142,Z2142⟩,⟨(R Z3121 u116 116),Z7583,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4652 u106 106),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1494,Z5709,Z1494,Z1494⟩,⟨Z2345,(R (R Z7041 u10 10) u82 82),Z2345,Z2345⟩,⟨(R u127 Z3260 127),(R Z7792 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4861 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1733,Z5808,Z1733,Z1733⟩,⟨(R u49 Z2550 49),(R Z7132 u10 10),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3575⟩,⟨⟨(R u26 (R u22 Z882 22) 26),(R Z5011 u76 76),(R u26 (R u22 Z882 22) 26),(R u26 (R u22 Z882 22) 26)⟩,⟨Z1913,(R Z6168 u10 10),Z1913,Z1913⟩,⟨(R u49 Z2921 49),(R (R Z7254 u82 82) u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3854⟩⟩,⟨⟨⟨Z88,Z4434,Z88,Z88⟩,⟨Z1341,(R Z5474 u106 106),Z1341,Z1341⟩,⟨Z2223,(R (R Z6749 u68 68) u82 82),Z2223,Z2223⟩,⟨(R u127 Z3164 127),Z7647,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z4738 u76 76),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨(R u26 Z1512 26),(R Z5732 u106 106),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u48 Z2364 48),(R Z7062 u10 10),(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u127 Z3294 127)⟩,⟨⟨Z713,Z4881,Z713,Z713⟩,⟨Z1796,(R Z5840 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2636 113),(R Z7163 u10 10),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3632⟩,⟨⟨Z1063,(R (R Z5029 u76 76) u106 106),Z1063,Z1063⟩,⟨(R u40 Z1938 40),(R (R Z6226 u82 82) u118 118),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2977,(R Z7289 u82 82),Z2977,Z2977⟩,Z3883⟩⟩,⟨⟨⟨(R Z167 u20 20),Z4514,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1392,Z5608,Z1392,Z1392⟩,⟨(R u48 Z2248 48),(R (R Z6791 u68 68) u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3203,(R (R Z7685 u116 116) u118 118),Z3203,Z3203⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R Z4761 u106 106),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5760,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z7081 u10 10),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,Z3432⟩,⟨⟨(R u79 Z744 79),Z4903,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 Z1823 40),(R Z5978 u68 68),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2744 113),(R Z7191 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3710⟩,⟨⟨Z1142,(R Z5055 u76 76),Z1142,Z1142⟩,⟨(R Z2028 u104 104),Z6430,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z3024 63),(R Z7420 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4572,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z1438 84),Z5650,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2293 u76 76) u112 112),(R (R Z6845 u68 68) u116 116),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u63 Z3237 63),(R (R Z7730 u116 116) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z587 u10 10),Z4839,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u88 Z1643 88),Z5786,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2533 113),(R Z7113 u10 10),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3505⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z4984 u76 76) u106 106),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6128 u10 10),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u127 Z2837 127),(R (R Z7235 u82 82) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3767⟩,⟨⟨(R u88 (R u84 Z1215 84) 88),Z5147,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2084,Z6530,Z2084,Z2084⟩,⟨Z3087,(R Z7450 u116 116),Z3087,Z3087⟩,(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4331,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z1290 26),(R Z5177 u106 106),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2150,(R (R Z6733 u10 10) u68 68),Z2150,Z2150⟩,⟨(R u63 Z3127 63),Z7587,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4666 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1499,Z5715,Z1499,Z1499⟩,⟨(R u48 Z2350 48),(R (R Z7045 u10 10) u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u63 Z3265 63),(R Z7812 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z693 u6 6) u10 10),Z4866,(R (R Z693 u6 6) u10 10),(R (R Z693 u6 6) u10 10)⟩,⟨Z1750,Z5815,Z1750,Z1750⟩,⟨Z2594,(R Z7136 u10 10),Z2594,Z2594⟩,Z3593⟩,⟨⟨(R Z941 u20 20),(R Z5015 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1920,(R Z6182 u82 82),Z1920,Z1920⟩,⟨(R u113 Z2940 113),(R Z7261 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4466,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1364,(R Z5488 u106 106),Z1364,Z1364⟩,⟨Z2235,(R (R Z6755 u68 68) u82 82),Z2235,Z2235⟩,⟨Z3183,Z7651,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z434 65),(R Z4742 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1516,(R Z5737 u106 106),Z1516,Z1516⟩,⟨Z2382,(R Z7067 u10 10),Z2382,Z2382⟩,(R Z3316 u112 112)⟩,⟨⟨(R u70 Z717 70),(R Z4886 u106 106),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1800,(R Z5846 u106 106),Z1800,Z1800⟩,⟨(R Z2670 u20 20),(R (R Z7167 u10 10) u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3639⟩,⟨⟨(R Z1072 u86 86),(R Z5035 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u70 Z1968 70),(R Z6284 u116 116),(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2986,Z7296,Z2986,Z2986⟩,Z3927⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4526 u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u26 Z1397 26),Z5615,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u48 Z2253 48),(R Z6824 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3215,Z7693,Z3215,Z3215⟩⟩,⟨⟨Z512,Z4767,Z512,Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5766,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2514 49),(R Z7098 u10 10),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3451⟩,⟨⟨(R u79 Z750 79),(R Z4912 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1828,(R Z5998 u68 68),Z1828,Z1828⟩,⟨(R u22 Z2762 22),(R Z7197 u82 82),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3733⟩,⟨⟨(R Z1154 u24 24),Z5116,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z6474,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u127 Z3049 127),(R Z7431 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4040⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4586,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1469,Z5662,Z1469,Z1469⟩,⟨Z2302,(R (R Z6853 u68 68) u116 116),Z2302,Z2302⟩,⟨(R u127 Z3248 127),(R Z7738 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4847,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1649 88),Z5790,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2537 113),(R Z7117 u10 10),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3531⟩,⟨⟨(R u79 Z786 79),(R Z4990 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z6136 u10 10),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2847 127),(R Z7239 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3793⟩,⟨⟨(R u88 Z1228 88),Z5152,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2121,(R Z6592 u116 116),Z2121,Z2121⟩,⟨Z3096,(R Z7458 u116 116),Z3096,Z3096⟩,(R Z4116 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27233 ok27233)
