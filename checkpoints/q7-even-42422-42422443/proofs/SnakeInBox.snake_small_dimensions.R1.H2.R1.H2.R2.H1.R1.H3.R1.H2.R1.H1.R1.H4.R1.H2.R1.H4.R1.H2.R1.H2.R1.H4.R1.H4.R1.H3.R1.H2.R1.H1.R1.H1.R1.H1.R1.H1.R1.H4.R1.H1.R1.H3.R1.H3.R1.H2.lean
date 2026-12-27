import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s29309 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440975) (lf 1062952873401057340) (lf 57349)) (node (lf 1368103) (lf 7516618776) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 103360468844580) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925227) (lf 1062926485121990668) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 3359103) (lf 134156257230956) (lf 10403029131)) (node (lf 4094009381) (lf 8265123215508996046876) (lf 4094009381) (lf 4094009381)) (node (lf 62127843434513) (lf 111057654505546) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662549) (lf 765703198936973348) (lf 16443662549) (lf 16443662549))) (node (node (lf 7748434236364146507923) (lf 107213927350316) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325524299813) (lf 900814488709169196) (lf 64325524299813) (lf 64325524299813)) (node (lf 990909030104334484) (lf 91266444738568) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058959936684220) (lf 990906273405468708) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 103914386186381) (lf 6715389541134645952528) (lf 103914386186381) (lf 103914386186381)) (node (lf 1126002723126591642) (lf 8043744296414825070664) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12987084341976450596896) (lf 8707529812508821061644) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3490079) (lf 120958225186866) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335435) (lf 3490133) (lf 120959433146436) (lf 1335435)) (node (lf 31338833174565) (lf 119854284357656) (lf 31338833174565) (lf 31338833174565)) (node (lf 7181262859) (lf 1004423674323501094) (lf 7181262859) (lf 7181262859)) (node (lf 7584194667) (lf 6936777493816350752788) (lf 7584194667) (lf 7584194667))) (node (node (lf 95117487743115) (lf 900827137522073616) (lf 95117487743115) (lf 95117487743115)) (node (lf 129754989961386) (lf 837761893560385576) (lf 129754989961386) (lf 129754989961386)) (node (lf 15034097808) (lf 14967079004) (lf 15034097808) (lf 15034097808)) (node (lf 16577880247) (lf 93465468026916) (lf 16577880247) (lf 16577880247))) (node (node (lf 116558702747794) (lf 109964249645128) (lf 116558702747794) (lf 116558702747794)) (node (lf 135801968320663) (lf 8043744281021662281772) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626206978123) (lf 12348489736) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105567) (lf 828753597881057318) (lf 2105567) (lf 2105567))) (node (node (lf 8117414157133615890572) (lf 7379517363785671557136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 565315) (lf 963886876006727764) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 6936741460621285212172) (lf 1990885) (lf 1990885)) (node (lf 3244331) (lf 7674728341350577111096) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 13288407110) (lf 10000375941)) (node (lf 7046766601) (lf 6715389547731715719196) (lf 7046766601) (lf 7046766601)) (node (lf 7315628107) (lf 1004413780195098684) (lf 7315628107) (lf 7315628107)) (node (lf 7584194641) (lf 103364025614356) (lf 7584194641) (lf 7584194641))) (node (node (lf 9731956875) (lf 756690503801831452) (lf 9731956875) (lf 9731956875)) (node (lf 335889) (lf 981877083783938088) (lf 335889) (lf 335889)) (node (lf 133605092909203) (lf 936825693675814920) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153058410315284664) (lf 936849882931986468) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 31337759285257) (lf 119857707090010) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639541) (lf 1116994970222805044) (lf 8120639541) (lf 8120639541)) (node (lf 6510321755) (lf 909835981346619400) (lf 6510321755) (lf 6510321755)) (node (lf 3162371) (lf 8707773023381373927466) (lf 3162371) (lf 3162371))) (node (node (lf 1826971) (lf 1116971880479064080) (lf 1826971) (lf 1826971)) (node (lf 1026937276696404162) (lf 122609640030216) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852630117) (lf 8117396131735627300876) (lf 7852630117) (lf 7852630117)) (node (lf 3277117) (lf 120958627840056) (lf 3277117) (lf 3277117)))) (node (node (node (lf 22541666230281) (lf 3441009) (lf 120960238452816) (lf 22541666230281)) (node (lf 102815948431499) (lf 1116978477548339228) (lf 102815948431499) (lf 102815948431499)) (node (lf 12249124504285802430476) (lf 107759119622212) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16846315731) (lf 936830093333495828) (lf 16846315731) (lf 16846315731))) (node (node (lf 114358941237388) (lf 900814494413422636) (lf 114358941237388) (lf 114358941237388)) (node (lf 31339638579237) (lf 954857684640104492) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327672045589) (lf 1062930883167813640) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846332093) (lf 936856480001851428) (lf 16846332093) (lf 16846332093))) (node (node (lf 14698373275) (lf 6198808649475800924176) (lf 14698373275) (lf 14698373275)) (node (lf 67624059232307) (lf 123152819290164) (lf 67624059232307) (lf 67624059232307)) (node (lf 123709890928797) (lf 15838576648) (lf 123709890928797) (lf 123709890928797)) (node (lf 3293461) (lf 846774593460338738) (lf 3293461) (lf 3293461))) (node (node (lf 15100813469) (lf 1116985074618007576) (lf 15100813469) (lf 15100813469)) (node (lf 118210990497927) (lf 14966423564) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 7748542315054057996300) (lf 16040911015) (lf 16040911015)) (node (lf 3211591) (lf 111063291478076) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3211601) (lf 891820485338775620) (lf 155659)) (node (lf 12282306727) (lf 1116992771199516696) (lf 12282306727) (lf 12282306727)) (node (lf 114362699792580) (lf 122609103093796) (lf 114362699792580) (lf 114362699792580)) (node (lf 7181262891) (lf 846758097832935444) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624270987) (lf 3473791) (lf 13624270987) (lf 13624270987)) (node (lf 7315365933) (lf 774711498374479912) (lf 7315365933) (lf 7315365933)) (node (lf 7584096337) (lf 13959422032) (lf 7584096337) (lf 7584096337)) (node (lf 16443547861) (lf 909818389160312868) (lf 16443547861) (lf 16443547861))) (node (node (lf 46732801122323) (lf 13087146036) (lf 46732801122323) (lf 46732801122323)) (node (lf 30239992635415) (lf 8265042159511796252716) (lf 30239992635415) (lf 30239992635415)) (node (lf 1761367) (lf 936842186350477320) (lf 1761367) (lf 1761367)) (node (lf 1056891) (lf 14093533220) (lf 1056891) (lf 1056891))) (node (node (lf 121506840682645) (lf 7822194185559232315408) (lf 121506840682645) (lf 121506840682645)) (node (lf 4094124061) (lf 1008916275210747976) (lf 4094124061) (lf 4094124061)) (node (lf 1153045214564941984) (lf 801717702841630732) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227941) (lf 1098976173398753330) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3473751) (lf 8707854102468317904964) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 6346436651858344083484) (lf 7046766631) (lf 7046766631)) (node (lf 129207314768011) (lf 14966669354) (lf 129207314768011) (lf 129207314768011)) (node (lf 15906726061) (lf 7674647256766074994708) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293082253) (lf 963859940119330832) (lf 95118293082253) (lf 95118293082253)) (node (lf 129754989961356) (lf 92366493351976) (lf 129754989961356) (lf 129754989961356)) (node (lf 50033618231379) (lf 15839518828) (lf 50033618231379) (lf 50033618231379)) (node (lf 9150697582724241866934) (lf 882803388063301668) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691192343) (lf 981894683016511560) (lf 3691192343) (lf 3691192343)) (node (lf 1107986675685179542) (lf 8265123224305089069100) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 104576584825608357357895706) (lf 882808885621522440) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023663) (lf 11140923430) (lf 2023663) (lf 2023663))) (node (node (lf 778273) (lf 900799097828081680) (lf 778273) (lf 778273)) (node (lf 1614019) (lf 8265123247394833252438) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 8117333081340843999244) (lf 1990887) (lf 1990887)) (node (lf 3244337) (lf 8707746009480191049784) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 8117504252211544850506) (lf 1006706695)) (node (lf 1384614) (lf 7822194192156302082076) (lf 1384614) (lf 1384614)) (node (lf 7315529797) (lf 14966816828) (lf 7315529797) (lf 7315529797)) (node (lf 8255348851) (lf 7305793440084505690132) (lf 8255348851) (lf 8255348851))) (node (node (lf 1171591) (lf 89620667285532) (lf 1171591) (lf 1171591)) (node (lf 1466419) (lf 954855487496159272) (lf 1466419) (lf 1466419)) (node (lf 8929188018558074372242) (lf 1062926485121237000) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255135803) (lf 1062950674377408548) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 702640708586242064) (lf 1269787) (lf 1269787)) (node (lf 8120639529) (lf 119852807864372) (lf 8120639529) (lf 8120639529)) (node (lf 6241869853) (lf 1062958370958917640) (lf 6241869853) (lf 6241869853)) (node (lf 3285391) (lf 129753781469226) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 819740897712504856) (lf 1318945) (lf 1318945)) (node (lf 1026937276495052932) (lf 6980100104) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564517) (lf 103363488743436) (lf 7852564517) (lf 7852564517)) (node (lf 3440961) (lf 8707854095871248138296) (lf 3440961) (lf 3440961)))) (node (node (node (lf 79791760605864921497911300) (lf 3277173) (lf 8707854109065387671632) (lf 79791760605864921497911300)) (node (lf 8633913990596238000266) (lf 7822257242551085383708) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100949364644900102929465358) (lf 945864779774967878) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007157) (lf 8117513229723985657876) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 107213927071788) (lf 3422724115) (lf 3422724115)) (node (lf 33538661834773) (lf 94565516607532) (lf 33538661834773) (lf 33538661834773)) (node (lf 12544308438262509764628) (lf 97859890610184) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 17248985325) (lf 107759119400996) (lf 17248985325) (lf 17248985325))) (node (node (lf 51129237020685) (lf 7822122127965194256400) (lf 51129237020685) (lf 51129237020685)) (node (lf 11585104750433446281242) (lf 954863184077553718) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1826911) (lf 129749620686856) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 107764085456946) (lf 3424537) (lf 3424537))) (node (node (lf 319523) (lf 94563234840600) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 747678908379611156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1108016365720617126) (lf 8707773006888699510796) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342663) (lf 114361826410556) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 909834883848290372) (lf 1204357)) (node (lf 127005875314855) (lf 119852807864344) (lf 127005875314855) (lf 127005875314855)) (node (lf 13960290502) (lf 1826852) (lf 13960290502) (lf 13960290502)) (node (lf 15906726059) (lf 936830091722522644) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 774708755769425936) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 774711500119310376) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750363153) (lf 14093639762) (lf 53331750363153) (lf 53331750363153)) (node (lf 8121147447) (lf 828755793682972708) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801187861) (lf 100066497511478) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512781245968695318) (lf 963864884029276204) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 135804116164759) (lf 936846584397053960) (lf 135804116164759) (lf 135804116164759)) (node (lf 1007735) (lf 15838576676) (lf 1007735) (lf 1007735))) (node (node (lf 121506572181645) (lf 9150359758868735950864) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094009373) (lf 1117009263874179150) (lf 4094009373) (lf 4094009373)) (node (lf 876645) (lf 909804095509135372) (lf 876645) (lf 876645)) (node (lf 3162407) (lf 7453331383668640809016) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 7748542346939895201862) (lf 2483101701)) (node (lf 3825541157) (lf 7379454319987958022172) (lf 3825541157) (lf 3825541157)) (node (lf 1053962173196812426) (lf 11946156082) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211051) (lf 9002812830075578630164) (lf 7584211051) (lf 7584211051))) (node (node (lf 774698310208405636) (lf 107212048302096) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15973302438) (lf 7379535391378320605224) (lf 15973302438) (lf 15973302438)) (node (lf 102158438002440724053245970) (lf 1099000919389798492) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259515448) (lf 11945787428) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282159251) (lf 117658683621454) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813337) (lf 1116987273641852972) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003542139083) (lf 1062952873400696840) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658034785) (lf 7674692304856976687146) (lf 8658034785) (lf 8658034785))) (node (node (lf 778263) (lf 79172354031632) (lf 778263) (lf 778263)) (node (lf 1613893) (lf 1117012562409291866) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 7674647252368028483596) (lf 1990851) (lf 1990851)) (node (lf 3277107) (lf 7674755362948341383224) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208351879) (lf 3178857) (lf 120959835799626) (lf 11208351879)) (node (lf 1400875) (lf 9150359765465805717532) (lf 1400875) (lf 1400875)) (node (lf 7315529741) (lf 909834883244310596) (lf 7315529741) (lf 7315529741)) (node (lf 8255332435) (lf 882786897804951572) (lf 8255332435) (lf 8255332435))) (node (node (lf 1140957193) (lf 107212853608476) (lf 1140957193) (lf 1140957193)) (node (lf 133603213631667) (lf 981877085260431400) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995625029) (lf 801722100888010760) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056379) (lf 909830483788398628) (lf 2056379) (lf 2056379))) (node (node (lf 10537361555) (lf 837748699420622864) (lf 10537361555) (lf 10537361555)) (node (lf 12416630952) (lf 981901273039798324) (lf 12416630952) (lf 12416630952)) (node (lf 6241820701) (lf 1098989367538040840) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 101167015591986) (lf 3350935) (lf 3350935))) (node (node (lf 6509830173) (lf 1116978477548142616) (lf 6509830173) (lf 6509830173)) (node (lf 47834057990151) (lf 122604942032908) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443547845) (lf 7453367388276404027404) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 8117450201319434911804) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2885787659) (lf 3375481) (lf 14093713490) (lf 2885787659)) (node (lf 3020251149) (lf 7822320292945868685340) (lf 3020251149) (lf 3020251149)) (node (lf 6510223439) (lf 108858631249990) (lf 6510223439) (lf 6510223439)) (node (lf 13724918087124272316500) (lf 129752305074196) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10403094675) (lf 981879287706239020) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412501) (lf 819749695416352812) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704470319301) (lf 111055640756232) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248919741) (lf 13288128548) (lf 17248919741) (lf 17248919741))) (node (node (lf 85837127537679366701088780) (lf 756683905725431824) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103916399583387) (lf 7822320309438543102010) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 6272559594774731063308) (lf 778319) (lf 778319)) (node (lf 3375389) (lf 9002902918560800620594) (lf 3375389) (lf 3375389))) (node (node (lf 1400995) (lf 1116987273641295896) (lf 1400995) (lf 1400995)) (node (lf 57729259987013) (lf 909808494965243924) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642313) (lf 8707800028486463782924) (lf 66528037642313) (lf 66528037642313)) (node (lf 3244363) (lf 9002947960054632546364) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204359) (lf 3293523) (lf 936856481612562500) (lf 1204359)) (node (lf 127005875298439) (lf 1008922871206674456) (lf 127005875298439) (lf 127005875298439)) (node (lf 7181295691) (lf 1004410480183771174) (lf 7181295691) (lf 7181295691)) (node (lf 16846250155) (lf 81370840072212) (lf 16846250155) (lf 16846250155))) (node (node (lf 3020038157) (lf 107212047810576) (lf 3020038157) (lf 3020038157)) (node (lf 130304812884139) (lf 8264916056523206393896) (lf 130304812884139) (lf 130304812884139)) (node (lf 123709085524113) (lf 115455701016658) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712130791) (lf 909820588183601188) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670547) (lf 900827140340645946) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107859607) (lf 7896161321232462676012) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553853078) (lf 846777889042399240) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14093889000144529899614) (lf 129749620686884) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 8117288054694580748428) (lf 954842291477315600) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12684992669) (lf 119854284357710) (lf 12684992669) (lf 12684992669)) (node (lf 942115) (lf 76972793561100) (lf 942115) (lf 942115)) (node (lf 3309863) (lf 846777891995222072) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 936857581124190278) (lf 4630618117)) (node (lf 57728185999397) (lf 8264898035527627112476) (lf 57728185999397) (lf 57728185999397)) (node (lf 5436432397) (lf 12348809272) (lf 5436432397) (lf 5436432397)) (node (lf 1958119) (lf 8117396136133673811988) (lf 1958119) (lf 1958119))) (node (node (lf 1171471) (lf 10939662360) (lf 1171471) (lf 1171471)) (node (lf 368681) (lf 9150422822457658785832) (lf 368681) (lf 368681)) (node (lf 118211795902611) (lf 828739301008310280) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905775554745) (lf 846777889042399268) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429905047) (lf 13087146062) (lf 14429905047) (lf 14429905047)) (node (lf 8120639543) (lf 1116992771199516724) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029609626) (lf 13153894408) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056865) (lf 891806191687614506) (lf 1056865) (lf 1056865))) (node (node (lf 1319055) (lf 8265105194513416765456) (lf 1319055) (lf 1319055)) (node (lf 125908377215173) (lf 6375637000) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 7231952416195958210572) (lf 7315726437) (lf 7315726437)) (node (lf 3522871) (lf 114361557975096) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13356032135) (lf 3178861) (lf 8707854105766852788298) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 85767141883932) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7315628045) (lf 1004418178778546244) (lf 7315628045) (lf 7315628045)) (node (lf 16443662547) (lf 9002902902068126203924) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697059469) (lf 1008898686447255592) (lf 114908697059469) (lf 114908697059469)) (node (lf 1089971177395601554) (lf 819749693805723692) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 46734814781461) (lf 909808493555515400) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250171) (lf 103361072824356) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 981863889643962384) (lf 12550627475) (lf 12550627475)) (node (lf 136351858475176) (lf 1008923970718318644) (lf 136351858475176) (lf 136351858475176)) (node (lf 14832853205) (lf 1098992666072973320) (lf 14832853205) (lf 14832853205)) (node (lf 3293449) (lf 7231970451485188653106) (lf 3293449) (lf 3293449))) (node (node (lf 270353) (lf 900812289282998296) (lf 270353) (lf 270353)) (node (lf 98531217785703672605851654) (lf 909804096918732812) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 882782499758440460) (lf 7047274567) (lf 7047274567)) (node (lf 3260741) (lf 7674737350748855124028) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2885902347) (lf 3539321) (lf 129757136912476) (lf 2885902347)) (node (lf 59926403964965) (lf 8043735265026314502172) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434569) (lf 13556768842) (lf 62127843434569) (lf 62127843434569)) (node (lf 13724904574675183108148) (lf 9003001981259928535060) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 14161207443) (lf 1008913530458210348) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 819749697698054188) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 6979616776) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443482301) (lf 13556596772) (lf 16443482301) (lf 16443482301))) (node (node (lf 85837127663781805736230924) (lf 8264898028930557345808) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 846779546229620890) (lf 981894675969982536) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1843297) (lf 7305577262904345001996) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 8117504239017405317170) (lf 3490077) (lf 3490077))) (node (node (lf 88255274414894044227608610) (lf 116553870114840) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 57729259986953) (lf 14966489108) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751488355205487820840) (lf 129751768203276) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3457357) (lf 12617318460) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 155653) (lf 3457359) (lf 9003074060844199149628) (lf 155653)) (node (lf 10847144912192706764834) (lf 136347495333912) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 12101532530700077023300) (lf 107758515421220) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7315742795) (lf 9003074034455920082956) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3383707) (lf 11476770955) (lf 11476770955)) (node (lf 3020201997) (lf 981870488190664732) (lf 3020201997) (lf 3020201997)) (node (lf 6510223433) (lf 1062960569982378058) (lf 6510223433) (lf 6510223433)) (node (lf 16712114405) (lf 828753594659684388) (lf 16712114405) (lf 16712114405))) (node (node (lf 1220629) (lf 1116987276527599660) (lf 1220629) (lf 1220629)) (node (lf 64325524299797) (lf 7822320301741961707564) (lf 64325524299797) (lf 64325524299797)) (node (lf 1098999269653364884) (lf 1062940778772611080) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153058959399813308) (lf 114356189265956) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 121506572230797) (lf 6862963493724590800912) (lf 121506572230797) (lf 121506572230797)) (node (lf 1548349) (lf 963880278936961096) (lf 1548349) (lf 1548349)) (node (lf 123709890896033) (lf 9002677717688710758412) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522847) (lf 11946229810) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1597579) (lf 3359063) (lf 13154189380) (lf 1597579)) (node (lf 22542605918217) (lf 123152819290136) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979639883) (lf 882798991828877354) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584194661) (lf 7231925398996240449556) (lf 7584194661) (lf 7584194661))) (node (node (lf 95118293049483) (lf 89619861979152) (lf 95118293049483) (lf 95118293049483)) (node (lf 129753983303820) (lf 900812289283096616) (lf 129753983303820) (lf 129753983303820)) (node (lf 123159329702032) (lf 852063) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577781975) (lf 1062942977795899428) (lf 16577781975) (lf 16577781975))) (node (node (lf 116558232961156) (lf 954873077803057187) (lf 116558232961156) (lf 116558232961156)) (node (lf 828762948696850582) (lf 8265105209906579554348) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 51133398212635) (lf 990893079265738760) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056439) (lf 7674692302657953431590) (lf 2056439) (lf 2056439))) (node (node (lf 270363) (lf 819734304535265296) (lf 270363) (lf 270363)) (node (lf 581699) (lf 8265123246295321624660) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 7231889365801174908940) (lf 1876163) (lf 1876163)) (node (lf 3326251) (lf 107764488110136) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 129755660517446) (lf 13221601413)) (node (lf 57728185999369) (lf 6862963500321660567580) (lf 57728185999369) (lf 57728185999369)) (node (lf 6241738765) (lf 936852082962071612) (lf 6241738765) (lf 6241738765)) (node (lf 7584161873) (lf 846758100785922068) (lf 7584161873) (lf 7584161873))) (node (node (lf 9731956871) (lf 774708756574732316) (lf 9731956871) (lf 9731956871)) (node (lf 925737) (lf 1008898681950814248) (lf 925737) (lf 925737)) (node (lf 133605361344659) (lf 9395339272) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905708437688) (lf 12348489764) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 84626873552489231146975240) (lf 123156241973344) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339638497305) (lf 954873077803057204) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332555816989) (lf 936857579513495560) (lf 53332555816989) (lf 53332555816989)) (node (lf 3187075) (lf 936842187961401386) (lf 3187075) (lf 3187075))) (node (node (lf 1237135) (lf 756690501989793816) (lf 1237135) (lf 1237135)) (node (lf 954873085387358340) (lf 778248) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315693637) (lf 8707691942095406694412) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 12348883000) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852274697) (lf 3457393) (lf 13959495760) (lf 40133852274697)) (node (lf 129205167038635) (lf 6863008536317934354460) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523139655) (lf 1062957271447494724) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846315699) (lf 8707800032884510294036) (lf 16846315699) (lf 16846315699))) (node (node (lf 936836693155233932) (lf 900814488306475052) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339638579221) (lf 963864884029063212) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 1098959680723648520) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846266589) (lf 945863679390810148) (lf 16846266589) (lf 16846266589))) (node (node (lf 8043618171440365453450) (lf 6346382602065745772560) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 32439015923739) (lf 1117015860944044084) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101304989) (lf 16375513096) (lf 15101304989) (lf 15101304989)) (node (lf 3326229) (lf 8707709977384637136946) (lf 3326229) (lf 3326229))) (node (node (lf 15100813457) (lf 94561490010136) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575462789314) (lf 990868890211549196) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577781959) (lf 111060070252556) (lf 16577781959) (lf 16577781959)) (node (lf 3227975) (lf 8117477222917199183932) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 7674755369545411149892) (lf 77978150488493595035746308)) (node (lf 11342766215) (lf 954873077803057176) (lf 11342766215) (lf 11342766215)) (node (lf 114362699792580) (lf 114355585286180) (lf 114362699792580) (lf 114362699792580)) (node (lf 16040960235) (lf 882786895388770324) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476885643) (lf 3506559) (lf 11476885643) (lf 11476885643)) (node (lf 7315234829) (lf 6715389554328785485864) (lf 7315234829) (lf 7315234829)) (node (lf 6510223377) (lf 14966980688) (lf 6510223377) (lf 6510223377)) (node (lf 1117027414004498644) (lf 11140382756) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 29139004497941) (lf 136350381572148) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633258023) (lf 900814490990870572) (lf 65424633258023) (lf 65424633258023)) (node (lf 12618104422856248672278) (lf 11408850952) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1056887) (lf 990907372917112868) (lf 1056887) (lf 1056887))) (node (node (lf 103914654638221) (lf 7895981161854204739600) (lf 103914654638221) (lf 103914654638221)) (node (lf 33539064504349) (lf 1117002666804641864) (lf 33539064504349) (lf 33539064504349)) (node (lf 9445746397716005126304) (lf 828739301008506892) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260709) (lf 9003074055346641010738) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3490135) (lf 1062957271447568452) (lf 1089541)) (node (lf 31338833174537) (lf 756690502795198492) (lf 31338833174537) (lf 31338833174537)) (node (lf 128657491845314) (lf 93465468461098) (lf 128657491845314) (lf 128657491845314)) (node (lf 15906676909) (lf 97866467393556) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049477) (lf 981874338628845584) (lf 95118293049477) (lf 95118293049477)) (node (lf 11476983951) (lf 1116985074618105896) (lf 11476983951) (lf 11476983951)) (node (lf 63227757764691) (lf 16375513183) (lf 63227757764691) (lf 63227757764691)) (node (lf 2039929) (lf 891810587452260388) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 1008916280780783688) (lf 5838675991) (lf 5838675991)) (node (lf 1107986125593821334) (lf 981879284283686956) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510733439179) (lf 936852081955274760) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958111) (lf 97867943788586) (lf 1958111) (lf 1958111))) (node (node (lf 221207) (lf 963849490866487312) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 1008923971792142422) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 765688909446594572) (lf 1892515) (lf 1892515)) (node (lf 3326257) (lf 7674737348549831868472) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 936859780147445834) (lf 2617319431)) (node (lf 12349415590) (lf 7895981168451274506268) (lf 12349415590) (lf 12349415590)) (node (lf 5436383245) (lf 990895278490615868) (lf 5436383245) (lf 5436383245)) (node (lf 7852679251) (lf 7748515297854340235284) (lf 7852679251) (lf 7852679251))) (node (node (lf 1187857) (lf 954852741669879836) (lf 1187857) (lf 1187857)) (node (lf 32439284441139) (lf 8265105207707556298792) (lf 32439284441139) (lf 32439284441139)) (node (lf 8929206032956583854226) (lf 81366276538376) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2056435) (lf 1098979471933243428) (lf 2056435) (lf 2056435))) (node (node (lf 3959660571) (lf 756683904919994384) (lf 3959660571) (lf 3959660571)) (node (lf 8120639513) (lf 123151745400884) (lf 8120639513) (lf 8120639513)) (node (lf 6510321749) (lf 13556596744) (lf 6510321749) (lf 6510321749)) (node (lf 3293443) (lf 1062942977796407338) (lf 3293443) (lf 3293443))) (node (node (lf 2214830105) (lf 900805692213133336) (lf 2214830105) (lf 2214830105)) (node (lf 1630279) (lf 134155384815624) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 8117414146134136815628) (lf 6778560549) (lf 6778560549)) (node (lf 3473729) (lf 7453367414664683094076) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79791760605869319544422404) (lf 3309941) (lf 1062963868517335120) (lf 79791760605869319544422404)) (node (lf 1417261) (lf 8264979100320919928860) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929432590) (lf 13288333382) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528306159669) (lf 9002956945263654748180) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 5570207763) (lf 954857689941966892) (lf 5570207763) (lf 5570207763)) (node (lf 64325524299827) (lf 1116987273641361452) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510330785989) (lf 101158828146696) (lf 121510330785989) (lf 121510330785989)) (node (lf 17248985309) (lf 1062957271447273508) (lf 17248985309) (lf 17248985309))) (node (node (lf 51131384569877) (lf 702640714223419408) (lf 51131384569877) (lf 51131384569877)) (node (lf 11585104750433446215706) (lf 8265123229802647207990) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 794719) (lf 134148204068872) (lf 794719) (lf 794719)) (node (lf 3473689) (lf 9002893911361545863218) (lf 3473689) (lf 3473689))) (node (node (lf 352291) (lf 954857684640038936) (lf 352291) (lf 352291)) (node (lf 1035945575395639430) (lf 828743701672427540) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642343) (lf 114358605185036) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424585) (lf 8117504244514963456060) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335429) (lf 3195219) (lf 8707773037675025088580) (lf 1335429)) (node (lf 12282290311) (lf 123151745400856) (lf 12282290311) (lf 12282290311)) (node (lf 13960290500) (lf 120952655151140) (lf 13960290500) (lf 13960290500)) (node (lf 16040943819) (lf 945837291111481364) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140957195) (lf 774698305241579536) (lf 1140957195) (lf 1140957195)) (node (lf 59927477723149) (lf 7822194198753371848744) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843385361) (lf 14966997074) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986798679) (lf 846770192460890148) (lf 7986798679) (lf 7986798679))) (node (node (lf 83417800140907063963435012) (lf 954863187500105782) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11437512781245968597014) (lf 1008900880974069804) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1108007568553951430) (lf 11945787400) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007727) (lf 16375513124) (lf 1007727) (lf 1007727))) (node (node (lf 121508719730837) (lf 837748699420852240) (lf 121508719730837) (lf 121508719730837)) (node (lf 11658617006051033448476) (lf 981902372551442510) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 942181) (lf 936825693676011532) (lf 942181) (lf 942181)) (node (lf 3211559) (lf 7674692312553558081592) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3473755) (lf 111063962566726) (lf 4630585349)) (node (lf 2751766537) (lf 7822176177757792567324) (lf 2751766537) (lf 2751766537)) (node (lf 5436432453) (lf 14966734898) (lf 5436432453) (lf 5436432453)) (node (lf 7584211047) (lf 6936804515414115024916) (lf 7584211047) (lf 7584211047))) (node (node (lf 774704907479523466) (lf 1116999919636250640) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 15973302414) (lf 7822257249148155150376) (lf 15973302414) (lf 15973302414)) (node (lf 102158438020455122562727954) (lf 666609712007053320) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872496543863466164280) (lf 97863514603556) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429642899) (lf 123156241842254) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136309) (lf 954863182198259764) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733373595) (lf 891820483057057800) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056889) (lf 103365502009386) (lf 1056889) (lf 1056889))) (node (node (lf 10551960966120767406094) (lf 7896161305839299887120) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 5704851525) (lf 1117015860944175200) (lf 5704851525) (lf 5704851525)) (node (lf 1990819) (lf 97865930522636) (lf 1990819) (lf 1990819)) (node (lf 3359031) (lf 111063023042616) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3211625) (lf 13556842570) (lf 13355835527)) (node (lf 10994520700901422022666) (lf 819740897712701468) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7315628101) (lf 1004413780731969604) (lf 7315628101) (lf 7315628101)) (node (lf 7718199347) (lf 9002893894868871446548) (lf 7718199347) (lf 7718199347))) (node (node (lf 44531361882121) (lf 774711505823563816) (lf 44531361882121) (lf 44531361882121)) (node (lf 133603213598867) (lf 1008898683024703528) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045651) (lf 828743699054886920) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315739) (lf 936852081955274788) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361547) (lf 900799095143333904) (lf 10537361547) (lf 10537361547)) (node (lf 136351858475176) (lf 1008922871206674484) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890978005) (lf 13959299080) (lf 123709890978005) (lf 123709890978005)) (node (lf 3178761) (lf 8117396152626348228658) (lf 3178761) (lf 3178761))) (node (node (lf 2214797329) (lf 774711497837576216) (lf 2214797329) (lf 2214797329)) (node (lf 56630687883271) (lf 765688908842614796) (lf 56630687883271) (lf 56630687883271)) (node (lf 134156258156740) (lf 7674728317161321299980) (lf 134156258156740) (lf 134156258156740)) (node (lf 3178821) (lf 882808888037507132) (lf 3178821) (lf 3178821)))) (node (node (node (lf 5033271307) (lf 3424633) (lf 129756465823826) (lf 5033271307)) (node (lf 7315234859) (lf 900805694897848348) (lf 7315234859) (lf 7315234859)) (node (lf 7583965263) (lf 936859779543466058) (lf 7583965263) (lf 7583965263)) (node (lf 13724918087124272316468) (lf 134150351650836) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 12013707411) (lf 1008900880973791267) (lf 12013707411) (lf 12013707411)) (node (lf 33538930286629) (lf 7822239236948668891180) (lf 33538930286629) (lf 33538930286629)) (node (lf 117112149942421) (lf 114354578292744) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248788669) (lf 1062958370958917668) (lf 17248788669) (lf 17248788669))) (node (node (lf 85837127663781805736280084) (lf 7379454313390888255504) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138001394393259) (lf 900822187572265018) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843423) (lf 6567707499954620760076) (lf 1843423) (lf 1843423)) (node (lf 3391773) (lf 111062620389426) (lf 3391773) (lf 3391773))) (node (node (lf 1466531) (lf 100059182432280) (lf 1466531) (lf 1466531)) (node (lf 40136939708425) (lf 936830092729516052) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642281) (lf 115458116829196) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260747) (lf 115461338054716) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335431) (lf 3342675) (lf 8707800059272789360708) (lf 1335431)) (node (lf 8486322021408760414342) (lf 116555749425176) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5302214667) (lf 1004413778718703654) (lf 5302214667) (lf 5302214667)) (node (lf 15772246187) (lf 1062930883167944724) (lf 15772246187) (lf 15772246187))) (node (node (lf 3020136461) (lf 819744752043212816) (lf 3020136461) (lf 3020136461)) (node (lf 130303739125901) (lf 774711502401011752) (lf 130303739125901) (lf 130303739125901)) (node (lf 15034097864) (lf 1062964968028889170) (lf 15034097864) (lf 15034097864)) (node (lf 16712130775) (lf 936842186350477348) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670533) (lf 102265520767034) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 8265096202707324796972) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 882806686598234120) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105595) (lf 134148204068900) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615939732) (lf 1008885487811067920) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916332482716) (lf 123152819290190) (lf 103916332482716) (lf 103916332482716)) (node (lf 106994141370981130044981282) (lf 1062926485121433612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 8707709980683172020280) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 8707800060372300988486) (lf 2483200005)) (node (lf 57727112224777) (lf 756690506821730332) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241738821) (lf 882808887433527356) (lf 6241738821) (lf 6241738821)) (node (lf 7584211049) (lf 9002839851673342902292) (lf 7584211049) (lf 7584211049))) (node (node (lf 5301739535) (lf 13087146008) (lf 5301739535) (lf 5301739535)) (node (lf 368657) (lf 900812289685913640) (lf 368657) (lf 368657)) (node (lf 133605361361107) (lf 882782497342062600) (lf 133605361361107) (lf 133605361361107)) (node (lf 141303956283577) (lf 882806686598234148) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 963870385950048390) (lf 116561319690324) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524279136281) (lf 900822184887795764) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956382669815962) (lf 107759119400968) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105593) (lf 8707755008982864412714) (lf 2105593) (lf 2105593))) (node (node (lf 1826977) (lf 963849492611383312) (lf 1826977) (lf 1826977)) (node (lf 117111478853765) (lf 107758515421192) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 7453313345080875483148) (lf 7852597349) (lf 7852597349)) (node (lf 3359035) (lf 936849884542795832) (lf 3359035) (lf 3359035)))) (node (node (node (lf 891803995751956615) (lf 3195245) (lf 1062960569982451786) (lf 891803995751956615)) (node (lf 12550774955) (lf 981870486713958428) (lf 12550774955) (lf 12550774955)) (node (lf 12249052440094292082700) (lf 13154115652) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 16443662515) (lf 111060607123476) (lf 16443662515) (lf 16443662515))) (node (node (lf 114909770817677) (lf 92369916395560) (lf 114909770817677) (lf 114909770817677)) (node (lf 1089973376418857106) (lf 837764092583641132) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327135158293) (lf 9932275720) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846119099) (lf 1062952873400696868) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 1008885487810838544) (lf 14698111123) (lf 14698111123)) (node (lf 16644513960) (lf 1008926169741606964) (lf 16644513960) (lf 16644513960)) (node (lf 121510733455517) (lf 14093533192) (lf 121510733455517) (lf 121510733455517)) (node (lf 3326217) (lf 7453331380370105925682) (lf 3326217) (lf 3326217))) (node (node (lf 6509830161) (lf 954855485616750616) (lf 6509830161) (lf 6509830161)) (node (lf 98531217821732469624815622) (lf 1004417075508805644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 8707745985290935238668) (lf 7047274535) (lf 7047274535)) (node (lf 3293509) (lf 108864268189756) (lf 3293509) (lf 3293509)))) (node (node (node (lf 5033385995) (lf 3187075) (lf 134155183489116) (lf 5033385995)) (node (lf 33538124898317) (lf 8265096193911231774748) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535523123217) (lf 14966931530) (lf 44535523123217) (lf 44535523123217)) (node (lf 13724918087123332661300) (lf 1062930883168501780) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 12013756563) (lf 94565516541987) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864357) (lf 9150404810258172526636) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206549) (lf 129749620129800) (lf 134705007206549) (lf 134705007206549)) (node (lf 15906611389) (lf 990902974870536228) (lf 15906611389) (lf 15906611389))) (node (node (lf 86322065875085) (lf 756683909751963664) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126003273486450858) (lf 1008916274136858696) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 12986944728738600452128) (lf 7453151215494289850380) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359007) (lf 8707800049377184710706) (lf 3359007) (lf 3359007))) (node (node (lf 88255274378863047984037892) (lf 117653515960344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 81370840555540) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807456308923179341512744) (lf 134149814779916) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490125) (lf 129754989428796) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 90119) (lf 3490127) (lf 7674737355146901635140) (lf 90119)) (node (lf 10847144904496058220550) (lf 954863182198259736) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12101424440460528091144) (lf 122608700391460) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7315742763) (lf 801722100888141844) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3408255) (lf 13624254603) (lf 13624254603)) (node (lf 7315234853) (lf 1008892085954936860) (lf 7315234853) (lf 7315234853)) (node (lf 7583965257) (lf 1062972121162809418) (lf 7583965257) (lf 7583965257)) (node (lf 16712114389) (lf 846767993437601828) (lf 16712114389) (lf 16712114389))) (node (node (lf 15944596496403) (lf 1116999921515298860) (lf 15944596496403) (lf 15944596496403)) (node (lf 64324987297813) (lf 7896107278036934131756) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 882798990016725000) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1126034063100707004) (lf 1062963868517138468) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 88521223348365) (lf 7379472327789397770256) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094124085) (lf 8265123239698251857992) (lf 4094124085) (lf 4094124085)) (node (lf 1153045214564942032) (lf 747674506507878412) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178789) (lf 129754318340146) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3408215) (lf 129755526299716) (lf 1335443)) (node (lf 57727112241189) (lf 1117015860944044056) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829174300683) (lf 936842187357421610) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584194605) (lf 7305712375291212873748) (lf 7584194605) (lf 7584194605))) (node (node (lf 86321394720901) (lf 107212048023568) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062952877763674252) (lf 954855485616848936) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123159329702032) (lf 1826920) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577781943) (lf 828760191729549348) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 954873085252239432) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1107986675685277862) (lf 963864885774172204) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 104575551798932480008470554) (lf 101162049536008) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056431) (lf 8707709970787567370278) (lf 2056431) (lf 2056431))) (node (node (lf 270359) (lf 7379535378184181071888) (lf 270359) (lf 270359)) (node (lf 614467) (lf 1008922872280514644) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 7453250294686092181516) (lf 1876131) (lf 1876131)) (node (lf 3457325) (lf 8117450199120411656248) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 134153707094086) (lf 13221666949)) (node (lf 12349415590) (lf 7379472334386467536924) (lf 12349415590) (lf 12349415590)) (node (lf 7315480589) (lf 945859282216828988) (lf 7315480589) (lf 7315480589)) (node (lf 111225898279995991999184976) (lf 8707709960891962720276) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1187983) (lf 878296495806578716) (lf 1187983) (lf 1187983)) (node (lf 925713) (lf 92366493564968) (lf 925713) (lf 925713)) (node (lf 8929206034056162730178) (lf 990868890009567240) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 140754200477880) (lf 990893079265738788) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10330428900450345598996) (lf 123158389456992) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279119897) (lf 1008916274136809524) (lf 66524279119897) (lf 66524279119897)) (node (lf 6241869909) (lf 13288128520) (lf 6241869909) (lf 6241869909)) (node (lf 3219847) (lf 8707800044979138199594) (lf 3219847) (lf 3219847))) (node (node (lf 1826959) (lf 774704900767711256) (lf 1826959) (lf 1826959)) (node (lf 1026930679425286276) (lf 1826824) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693605) (lf 7231970430594467725324) (lf 7315693605) (lf 7315693605)) (node (lf 3375425) (lf 129754720993336) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 129756331606096) (lf 40134926016521)) (node (lf 12550758539) (lf 819740901605031964) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465414) (lf 1062972120760156228) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16309182643) (lf 9002947938064399990804) (lf 16309182643) (lf 16309182643))) (node (node (lf 114359947894926) (lf 900827139401121836) (lf 114359947894926) (lf 114359947894926)) (node (lf 64325255864371) (lf 981879282806980652) (lf 64325255864371) (lf 64325255864371)) (node (lf 12544308438262509879364) (lf 91262015537160) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16846266557) (lf 13153894436) (lf 16846266557) (lf 16846266557))) (node (node (lf 1286173) (lf 702640710196887568) (lf 1286173) (lf 1286173)) (node (lf 67623924949035) (lf 136347495825460) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832803997) (lf 120953259130888) (lf 14832803997) (lf 14832803997)) (node (lf 3375385) (lf 9002857882564526833714) (lf 3375385) (lf 3375385))) (node (node (lf 123156108116112) (lf 819749693805658136) (lf 123156108116112) (lf 123156108116112)) (node (lf 963880284776317062) (lf 1062926485121916940) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577781927) (lf 8117477196528920117260) (lf 16577781927) (lf 16577781927)) (node (lf 3260743) (lf 8707773033276978577468) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3293521) (lf 111063828348996) (lf 1106053)) (node (lf 15503532199) (lf 109958679560216) (lf 15503532199) (lf 15503532199)) (node (lf 114362699792580) (lf 115455096930340) (lf 114362699792580) (lf 114362699792580)) (node (lf 16846266603) (lf 891794094777729044) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624369291) (lf 107212047581200) (lf 13624369291) (lf 13624369291)) (node (lf 33538124849165) (lf 6862963506918730334248) (lf 33538124849165) (lf 33538124849165)) (node (lf 7583965201) (lf 990906273606893648) (lf 7583965201) (lf 7583965201)) (node (lf 2023543) (lf 91266444738596) (lf 2023543) (lf 2023543))) (node (node (lf 46731190542357) (lf 136352529055796) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437233557518980268054) (lf 9150485875051465343020) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 12618104422856248573974) (lf 93465468026888) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1056879) (lf 14764703780) (lf 1056879) (lf 1056879))) (node (node (lf 121506840682637) (lf 8264916043329066860560) (lf 121506840682637) (lf 121506840682637)) (node (lf 4094074925) (lf 1008922871206674510) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564843680) (lf 846753699786424332) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3309861) (lf 7231970454783723536440) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3539287) (lf 1098986069003403332) (lf 872488965)) (node (lf 57728185999399) (lf 6715371533333206204444) (lf 57728185999399) (lf 57728185999399)) (node (lf 119860392116362) (lf 882803389875388466) (lf 119860392116362) (lf 119860392116362)) (node (lf 130307833233580) (lf 801722104512135188) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 6346382602072256233604) (lf 1008895936393117712) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040419495) (lf 819747498674798632) (lf 16040419495) (lf 16040419495)) (node (lf 102158438020456222141603906) (lf 16376389748) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528440295481) (lf 909824986230177828) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5838659603) (lf 109964249923656) (lf 5838659603) (lf 5838659603)) (node (lf 1515577) (lf 1008900882047959084) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 12616957960) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058960071049438) (lf 7674674290458467172394) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 221199) (lf 981863889644404752) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 1008926170815397978) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 8707628891700623392780) (lf 1990891) (lf 1990891)) (node (lf 3162419) (lf 108863999754296) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 8707800062571324244042) (lf 4764803079)) (node (lf 12349415590) (lf 8264916049926136627228) (lf 12349415590) (lf 12349415590)) (node (lf 7315628113) (lf 891820484734795844) (lf 7315628113) (lf 7315628113)) (node (lf 7852679219) (lf 107762072190996) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973581) (lf 963859940924637212) (lf 1140973581) (lf 1140973581)) (node (lf 92487031319405306755432466) (lf 963862686750916648) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8929206034056095482002) (lf 747678904554258440) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056427) (lf 882808885621522468) (lf 2056427) (lf 2056427))) (node (node (lf 6107144219) (lf 774698303697911824) (lf 6107144219) (lf 6107144219)) (node (lf 66524279021593) (lf 7516831796) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555767837) (lf 111057654333448) (lf 53332555767837) (lf 53332555767837)) (node (lf 3318163) (lf 6936804531906789441586) (lf 3318163) (lf 3318163))) (node (node (lf 2214830097) (lf 1008892084880637976) (lf 2214830097) (lf 2214830097)) (node (lf 47834058006599) (lf 666609717040283660) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443613413) (lf 8707709956493916209164) (lf 16443613413) (lf 16443613413)) (node (lf 3506497) (lf 7674728343549600366652) (lf 3506497) (lf 3506497)))) (node (node (node (lf 79791760605869320014209028) (lf 3342709) (lf 1098992666073170000) (lf 79791760605869320014209028)) (node (lf 3020251173) (lf 837755300114546716) (lf 3020251173) (lf 3020251173)) (node (lf 1712209) (lf 14966898758) (lf 1712209) (lf 1712209)) (node (lf 66528305913909) (lf 120956211920916) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5570453523) (lf 954870334929666092) (lf 5570453523) (lf 5570453523)) (node (lf 29140480991253) (lf 6863008545114027376684) (lf 29140480991253) (lf 29140480991253)) (node (lf 134705007206611) (lf 103358119837704) (lf 134705007206611) (lf 134705007206611)) (node (lf 17248985277) (lf 1098986069003108388) (lf 17248985277) (lf 17248985277))) (node (node (lf 51131384569869) (lf 9150287701274697891856) (lf 51131384569869) (lf 51131384569869)) (node (lf 103916399648939) (lf 1008906379606097974) (lf 103916399648939) (lf 103916399648939)) (node (lf 778331) (lf 1099008059235991560) (lf 778331) (lf 778331)) (node (lf 3490073) (lf 108863597101106) (lf 3490073) (lf 3490073))) (node (node (lf 417827) (lf 1008900880973791256) (lf 417827) (lf 417827)) (node (lf 1646665) (lf 882786897200971796) (lf 1646665) (lf 1646665)) (node (lf 66528037642341) (lf 8117504218126684389388) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457353) (lf 936852083566051388) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1597573) (lf 3227987) (lf 114362363281476) (lf 1597573)) (node (lf 15503646887) (lf 7516831768) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 122610311200804) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 9932406804) (lf 16040943787) (lf 16040943787))) (node (node (lf 1946263563) (lf 878296495001272336) (lf 1946263563) (lf 1946263563)) (node (lf 90673421238057828838834188) (lf 7895981175048344272936) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192721) (lf 990907373118521426) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986667575) (lf 882798990016725028) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840614172431630340) (lf 100066497790006) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957927) (lf 94565516820524) (lf 101717107957927) (lf 101717107957927)) (node (lf 999917328870719638) (lf 97863514603528) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 974959) (lf 120953259130916) (lf 974959) (lf 974959))) (node (node (lf 121508719730829) (lf 900799095143563280) (lf 121508719730829) (lf 121508719730829)) (node (lf 12685107373) (lf 1008923970718318670) (lf 12685107373) (lf 12685107373)) (node (lf 876647) (lf 9395535884) (lf 876647) (lf 876647)) (node (lf 3227943) (lf 103366441533496) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 8707773038774536716358) (lf 1409392645)) (node (lf 7046766629) (lf 7895963154052764991516) (lf 7046766629) (lf 7046766629)) (node (lf 6241787979) (lf 882806688410271800) (lf 6241787979) (lf 6241787979)) (node (lf 7584211023) (lf 7674674278363839266836) (lf 7584211023) (lf 7584211023))) (node (node (lf 774704907278172292) (lf 94568939094040) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 15973269646) (lf 8264979106917989695528) (lf 15973269646) (lf 15973269646)) (node (lf 120410953392339) (lf 76968229961736) (lf 120410953392339) (lf 120410953392339)) (node (lf 13872528070710259417144) (lf 1062947375842476068) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12282159239) (lf 123158389325902) (lf 12282159239) (lf 12282159239)) (node (lf 3825655849) (lf 1008906378532012084) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956933029675210) (lf 909834881834975240) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8657969249) (lf 8117414162626811232298) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319067) (lf 954842293356625936) (lf 1319067) (lf 1319067)) (node (lf 5704818693) (lf 76972189384712) (lf 5704818693) (lf 5704818693)) (node (lf 8929278100447367282850) (lf 8117369110137863028748) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424567) (lf 8117477220718175928376) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 129755928952906) (lf 11208417415)) (node (lf 10994736881380184383522) (lf 837755296490618908) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 6241689613) (lf 936856481008582724) (lf 6241689613) (lf 6241689613)) (node (lf 16577896691) (lf 7453376399873705295892) (lf 16577896691) (lf 16577896691))) (node (node (lf 5435957261) (lf 878296496611885096) (lf 5435957261) (lf 5435957261)) (node (lf 837769598262853778) (lf 9150593959243499175976) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 51132995624981) (lf 846758097832804360) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315707) (lf 12616957988) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550643867) (lf 79170071887888) (lf 12550643867) (lf 12550643867)) (node (lf 16644513974) (lf 116555749425204) (lf 16644513974) (lf 16644513974)) (node (lf 15101305051) (lf 114356189265928) (lf 15101305051) (lf 15101305051)) (node (lf 3211529) (lf 828760194950823986) (lf 3211529) (lf 3211529))) (node (node (lf 270361) (lf 92362466721816) (lf 270361) (lf 270361)) (node (lf 98531217821735768226848834) (lf 846753702135431180) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892455) (lf 107761535320076) (lf 1892455) (lf 1892455)) (node (lf 3195205) (lf 8707746011679214305340) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2885804043) (lf 3449251) (lf 134154512400466) (lf 2885804043)) (node (lf 33538124898341) (lf 1008892084881047580) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436465169) (lf 945866978798223434) (lf 5436465169) (lf 5436465169)) (node (lf 13724918087124272185396) (lf 990873288862040084) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 14161191059) (lf 1008900885470511148) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286613) (lf 7896026213243641315372) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704470319253) (lf 294920) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443613405) (lf 1098987168514752548) (lf 16443613405) (lf 16443613405))) (node (node (lf 85837127663781805736280076) (lf 7822176171160722800656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 102816351084699) (lf 954865383100809274) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827035) (lf 6789068428839538032652) (lf 1827035) (lf 1827035)) (node (lf 3440925) (lf 8117477217419641045042) (lf 3440925) (lf 3440925))) (node (node (lf 29140078370853) (lf 109955995041816) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874311) (lf 945837291984273428) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129453998121) (lf 120955675049996) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342667) (lf 9002956967253887303740) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1597575) (lf 3391829) (lf 9002947964452679057476) (lf 1597575)) (node (lf 1384489) (lf 1117009263874179096) (lf 1384489) (lf 1384489)) (node (lf 7181393995) (lf 11140849702) (lf 7181393995) (lf 7181393995)) (node (lf 9224444023324234301610) (lf 1098959680723779604) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 80999653353768227677749252) (lf 878301992559493136) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812884109) (lf 9150359772062875484200) (lf 130304812884109) (lf 130304812884109)) (node (lf 123159329702032) (lf 1099000918718709842) (lf 123159329702032) (lf 123159329702032)) (node (lf 16712130743) (lf 11408850980) (lf 16712130743) (lf 16712130743))) (node (node (lf 85771907383428) (lf 963872585778118714) (lf 85771907383428) (lf 85771907383428)) (node (lf 100617327796375) (lf 954857686519414828) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 909828284765110280) (lf 1794139) (lf 1794139)) (node (lf 2105591) (lf 1099008059235991588) (lf 2105591) (lf 2105591))) (node (node (lf 8117414157133615939724) (lf 79172353818640) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 499769) (lf 1117015860944044110) (lf 499769) (lf 499769)) (node (lf 1892581) (lf 1098955282677268492) (lf 1892581) (lf 1892581)) (node (lf 3162411) (lf 9002857885863061717048) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 9002947965552190685254) (lf 4630683653)) (node (lf 3825541129) (lf 9150341751067296202780) (lf 3825541129) (lf 3825541129)) (node (lf 7315480645) (lf 1004410481660166204) (lf 7315480645) (lf 7315480645)) (node (lf 62129722695761) (lf 7231970434992514236436) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301723147) (lf 756690501989851164) (lf 5301723147) (lf 5301723147)) (node (lf 925741) (lf 8265042157312772997160) (lf 925741) (lf 925741)) (node (lf 133605361377491) (lf 891789696731021320) (lf 133605361377491) (lf 133605361377491)) (node (lf 140754200477940) (lf 891813885987192868) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 13745439023113) (lf 117658683834454) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825639465) (lf 1008908577555300404) (lf 3825639465) (lf 3825639465)) (node (lf 1810525) (lf 1062957271447273480) (lf 1810525) (lf 1810525)) (node (lf 2105569) (lf 7674755355251759988778) (lf 2105569) (lf 2105569))) (node (node (lf 1269911) (lf 981863891120898064) (lf 1269911) (lf 1269911)) (node (lf 125907571875973) (lf 108858027065352) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258181) (lf 7674674273965792755724) (lf 7047258181) (lf 7047258181)) (node (lf 3440955) (lf 9002947957855609290808) (lf 3440955) (lf 3440955)))) (node (node (node (lf 40133852209159) (lf 3244397) (lf 115462680232016) (lf 40133852209159)) (node (lf 11611234443) (lf 1008892084880834588) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688330010636) (lf 14966882372) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 16577880275) (lf 9002920916466635718676) (lf 16577880275) (lf 16577880275))) (node (node (lf 87970662170764) (lf 107213926858796) (lf 87970662170764) (lf 87970662170764)) (node (lf 8929061901273685835922) (lf 900814488306352172) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045637) (lf 990873288056143880) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846332141) (lf 1098981670956531748) (lf 16846332141) (lf 16846332141))) (node (node (lf 12550627467) (lf 79172353589264) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 119854284357684) (lf 1531963) (lf 1531963)) (node (lf 14832853149) (lf 14764703752) (lf 14832853149) (lf 14832853149)) (node (lf 3244301) (lf 7674692309255023198258) (lf 3244301) (lf 3244301))) (node (node (lf 794657) (lf 1008898681950502936) (lf 794657) (lf 794657)) (node (lf 98531217821735768159698950) (lf 945832893937762316) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 108861046964236) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 8707755018878469062716) (lf 3342661) (lf 3342661)))) (node (node (node (lf 5033517067) (lf 3219847) (lf 15838576744) (lf 5033517067)) (node (lf 59927477723179) (lf 954848890426392604) (lf 59927477723179) (lf 59927477723179)) (node (lf 62128917192783) (lf 990902975072010314) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712114419) (lf 1098959680724336660) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161240211) (lf 94568939651116) (lf 14161240211) (lf 14161240211)) (node (lf 64325255864341) (lf 837764096207568940) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 134148203511816) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153058959936815324) (lf 1062960569982205988) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 103914386186389) (lf 9150341744470226436112) (lf 103914386186389) (lf 103914386186389)) (node (lf 1126003273486450842) (lf 109958679609416) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12987084341976450695200) (lf 81373255860236) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3408159) (lf 9002947954557074407474) (lf 3408159) (lf 3408159))) (node (node (lf 88255274414891845003001860) (lf 119852807651352) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120437257) (lf 1062930883168428052) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751456828358694338600) (lf 8707854071681992327180) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359055) (lf 134153036005436) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 155655) (lf 3539279) (lf 108864805060676) (lf 155655)) (node (lf 88859811120682653817520134) (lf 100063074762776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614661) (lf 111057050353700) (lf 114912455614661) (lf 114912455614661)) (node (lf 8255266891) (lf 828743699055018004) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 4094009357) (lf 1116978477548830748) (lf 4094009357) (lf 4094009357)) (node (lf 5436416017) (lf 945870277333106768) (lf 5436416017) (lf 5436416017)) (node (lf 136905641205973) (lf 882796790993436708) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46730922074131) (lf 116553870114851) (lf 46730922074131) (lf 46730922074131)) (node (lf 1499191) (lf 8043681230626878980140) (lf 1499191) (lf 1499191)) (node (lf 1098999269653250196) (lf 891806189405683720) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1153055660864929980) (lf 1098992666072973348) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 103914654638229) (lf 774698305979777040) (lf 103914654638229) (lf 103914654638229)) (node (lf 4094124077) (lf 981894677446475848) (lf 4094124077) (lf 4094124077)) (node (lf 1013431976714698912) (lf 765688905285795852) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3195173) (lf 134152364916786) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3424599) (lf 134153572876356) (lf 1597587)) (node (lf 2751782921) (lf 136347495825432) (lf 2751782921) (lf 2751782921)) (node (lf 99740291233317385788735498) (lf 11409285162) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429734148749317144620) (lf 7453286327881157722132) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 95117487743109) (lf 954852740864573456) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062952877763674252) (lf 1008898681950601256) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1728595) (lf 15838576735) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 846774590507466788) (lf 16577650871) (lf 16577650871))) (node (node (lf 116558702747780) (lf 963880284506996808) (lf 116558702747780) (lf 116558702747780)) (node (lf 1107986675685277846) (lf 9150548925446248644652) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 104576584825608357357961242) (lf 1062950674377408520) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056415) (lf 7748542329347709157414) (lf 2056415) (lf 2056415))) (node (node (lf 270351) (lf 837748703044780048) (lf 270351) (lf 270351)) (node (lf 680003) (lf 1117009263874408532) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 7674611223571009454092) (lf 1925351) (lf 1925351)) (node (lf 3178801) (lf 882806689014251576) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1105927) (lf 3195235) (lf 114362765934666) (lf 1105927)) (node (lf 12349415590) (lf 774704903049543708) (lf 12349415590) (lf 12349415590)) (node (lf 6241787973) (lf 12617244732) (lf 6241787973) (lf 6241787973)) (node (lf 1990771) (lf 9002857866071852417044) (lf 1990771) (lf 1990771))) (node (node (lf 1171595) (lf 900827138327379996) (lf 1171595) (lf 1171595)) (node (lf 1369155862324903952) (lf 8265096200508301541416) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 8043744303020015894674) (lf 76972793364488) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140754200461496) (lf 101162049536036) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10330428900450345598984) (lf 136352529055856) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825541145) (lf 109958679560244) (lf 3825541145) (lf 3825541145)) (node (lf 51133398294557) (lf 108858631045128) (lf 51133398294557) (lf 51133398294557)) (node (lf 3252619) (lf 11409358890) (lf 3252619) (lf 3252619))) (node (node (lf 999887088542466190) (lf 85765396856856) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8412670170696942895236) (lf 120952655151112) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 7453331359479384997900) (lf 7852564549) (lf 7852564549)) (node (lf 3408193) (lf 134152767569976) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40134926082057) (lf 3178869) (lf 134154378182736) (lf 40134926082057)) (node (lf 15772115115) (lf 7379535384781250838556) (lf 15772115115) (lf 15772115115)) (node (lf 100948774286038799349235726) (lf 1004413780866187334) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224480056519836713138) (lf 115458653700116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 94568939372588) (lf 1204243) (lf 1204243)) (node (lf 33538661834789) (lf 1008900880973856812) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544308438262509879316) (lf 93461307228168) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16846135485) (lf 990899676335603748) (lf 16846135485) (lf 16846135485))) (node (node (lf 33537050976269) (lf 7379400270195359711248) (lf 33537050976269) (lf 33537050976269)) (node (lf 11584825526706189451290) (lf 900819988549009462) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1008927827197329564) (lf 1062970465587003400) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3408153) (lf 7674728338052042227762) (lf 3408153) (lf 3408153))) (node (node (lf 303139) (lf 900814488306286616) (lf 303139) (lf 303139)) (node (lf 1035937878814244998) (lf 81370236092436) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15503777959) (lf 909804097522712588) (lf 15503777959) (lf 15503777959)) (node (lf 3293511) (lf 9002920938456868274236) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 8117477227315245695044) (lf 1138821)) (node (lf 100616656707719) (lf 1117002666804314136) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490503876) (lf 778276) (lf 13490503876) (lf 13490503876)) (node (lf 15906726091) (lf 909808493555646484) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 734172510832263184) (lf 13624500363) (lf 13624500363)) (node (lf 59927477723173) (lf 7379472340983537303592) (lf 59927477723173) (lf 59927477723173)) (node (lf 62128917192777) (lf 114356189388880) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147479) (lf 1062940778772611108) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801155093) (lf 900827140072210486) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512781245968695334) (lf 954857684640317484) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 135804116164807) (lf 1062942977795899400) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056863) (lf 852004) (lf 1056863) (lf 1056863))) (node (node (lf 103914386137229) (lf 774698308261478416) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074909) (lf 116555749425230) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 882782497342259212) (lf 843877) (lf 843877)) (node (lf 3326245) (lf 7305757431078695960632) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 7674755370644922777670) (lf 1409359877)) (node (lf 57727112241161) (lf 6862945485923151052828) (lf 57727112241161) (lf 57727112241161)) (node (lf 128656485138570) (lf 1004413779524010034) (lf 128656485138570) (lf 128656485138570)) (node (lf 1957999) (lf 8707664924895688933396) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 89619862257680) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11409866894) (lf 9150404808059149271080) (lf 11409866894) (lf 11409866894)) (node (lf 102157552558725185994768402) (lf 1062970465587028060) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528306077753) (lf 936846584397053988) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838921751) (lf 116559171977294) (lf 5838921751) (lf 5838921751)) (node (lf 3825655861) (lf 9150593961442522431532) (lf 3825655861) (lf 3825655861)) (node (lf 121510733439131) (lf 103361072824328) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658034801) (lf 101166478721066) (lf 8658034801) (lf 8658034801))) (node (node (lf 188431) (lf 1008885487811280912) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 9150593986731289870426) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 6936777489418304241676) (lf 1925283) (lf 1925283)) (node (lf 3195187) (lf 8707755016679445807160) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4765048839) (lf 3342691) (lf 115462277578826) (lf 4765048839)) (node (lf 1507497) (lf 774704905331245084) (lf 1507497) (lf 1507497)) (node (lf 6241787917) (lf 1004411581708681284) (lf 6241787917) (lf 6241787917)) (node (lf 7986896979) (lf 8117450179329202356244) (lf 7986896979) (lf 7986896979))) (node (node (lf 1140973577) (lf 89620667564060) (lf 1140973577) (lf 1140973577)) (node (lf 102816619585683) (lf 8265123222106065813544) (lf 102816619585683) (lf 102816619585683)) (node (lf 1744981) (lf 765693303332175880) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 891816085010481188) (lf 2056411) (lf 2056411))) (node (node (lf 6107389979) (lf 79168327057424) (lf 6107389979) (lf 6107389979)) (node (lf 136901614297257) (lf 136347495546932) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321693) (lf 1062960569982205960) (lf 6510321693) (lf 6510321693)) (node (lf 3326211) (lf 7674674294856513683506) (lf 3326211) (lf 3326211))) (node (node (lf 270365) (lf 85769423388696) (lf 270365) (lf 270365)) (node (lf 56630687948871) (lf 76972189581324) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676933) (lf 9002857861673805905932) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 107764756545596) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1138699) (lf 3252619) (lf 120960372670546) (lf 1138699)) (node (lf 4094009387) (lf 900805692616146972) (lf 4094009387) (lf 4094009387)) (node (lf 5436465225) (lf 1004423676470984774) (lf 5436465225) (lf 5436465225)) (node (lf 64328208916533) (lf 9932963860) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 10134659219) (lf 963877534184423468) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412517) (lf 7379517379178834346028) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330785941) (lf 107756703219720) (lf 121510330785941) (lf 121510330785941)) (node (lf 17248919773) (lf 909835981346619428) (lf 17248919773) (lf 17248919773))) (node (node (lf 85835946946058649289785356) (lf 6346436645261274316816) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399648923) (lf 1116992771199991862) (lf 103916399648923) (lf 103916399648923)) (node (lf 778327) (lf 666609713080860684) (lf 778327) (lf 778327)) (node (lf 3522841) (lf 8117459203021131530290) (lf 3522841) (lf 3522841))) (node (node (lf 1368227) (lf 94565516541976) (lf 1368227) (lf 1368227)) (node (lf 44535120453701) (lf 891794096455729172) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738633) (lf 936825695286984716) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162443) (lf 8707800054874742849596) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1138823) (lf 3277139) (lf 8117504248913009967172) (lf 1138823)) (node (lf 15503515783) (lf 136347495546904) (lf 15503515783) (lf 15503515783)) (node (lf 6107553867) (lf 6980100132) (lf 6107553867) (lf 6107553867)) (node (lf 16846250187) (lf 990873288056274964) (lf 16846250187) (lf 16846250187))) (node (node (lf 1946296333) (lf 89619861766160) (lf 1946296333) (lf 1946296333)) (node (lf 103915460059277) (lf 8043555127638289121320) (lf 103915460059277) (lf 103915460059277)) (node (lf 101553901350691461298454544) (lf 1004423677276291154) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130803) (lf 891806189405683748) (lf 16712130803) (lf 16712130803))) (node (node (lf 83418980840616371454885892) (lf 107214598438966) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802102669491) (lf 1116987273641574444) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553951382) (lf 1098976173398310920) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974943) (lf 1062970465587003428) (lf 974943) (lf 974943))) (node (node (lf 6936696433977169445004) (lf 79170072117264) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107357) (lf 1008926169741606990) (lf 12685107357) (lf 12685107357)) (node (lf 942187) (lf 990868890009763852) (lf 942187) (lf 942187)) (node (lf 3260711) (lf 8117414170323392626744) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 114362497499206) (lf 2483134469)) (node (lf 31338833158153) (lf 8043537106642709839900) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315529803) (lf 1004413779926663224) (lf 7315529803) (lf 7315529803)) (node (lf 1958123) (lf 101165002326036) (lf 1958123) (lf 1958123))) (node (node (lf 774704907479523460) (lf 107213926793240) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 130853293572238) (lf 837761897184313384) (lf 130853293572238) (lf 130853293572238)) (node (lf 133605092925651) (lf 765688905285599240) (lf 133605092925651) (lf 133605092925651)) (node (lf 13872528070710125199416) (lf 1098976173398310948) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14429642887) (lf 10939662414) (lf 14429642887) (lf 14429642887)) (node (lf 3825655833) (lf 100063074762804) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956933029675162) (lf 936856480001851400) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056881) (lf 8707709972986590625834) (lf 1056881) (lf 1056881))) (node (node (lf 1319063) (lf 9150539902853831098384) (lf 1319063) (lf 1319063)) (node (lf 97926681115941660810297348) (lf 81370235961352) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 6936804511016068513804) (lf 1876069) (lf 1876069)) (node (lf 3506487) (lf 8707773031077955321912) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3342697) (lf 134153975529546) (lf 13355901063)) (node (lf 10994736873683535806474) (lf 900805692213329948) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7315431437) (lf 945863680263340100) (lf 7315431437) (lf 7315431437)) (node (lf 16846332147) (lf 108861583835156) (lf 16846332147) (lf 16846332147))) (node (node (lf 5435957257) (lf 900827139132686376) (lf 5435957257) (lf 5435957257)) (node (lf 1089973376620322978) (lf 1116985074618597416) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135158341) (lf 882786895388639240) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250203) (lf 990895278289027108) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698127515) (lf 954842291477086224) (lf 14698127515) (lf 14698127515)) (node (lf 136351858475176) (lf 1117009263874179124) (lf 136351858475176) (lf 136351858475176)) (node (lf 123709890977949) (lf 1062963868517138440) (lf 123709890977949) (lf 123709890977949)) (node (lf 3260681) (lf 9002839868166017318962) (lf 3260681) (lf 3260681))) (node (node (lf 6509830169) (lf 819747494782369816) (lf 6509830169) (lf 6509830169)) (node (lf 98530627489893313900199942) (lf 882782499154460684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7986815079) (lf 8117450174931155845132) (lf 7986815079) (lf 7986815079)) (node (lf 3227973) (lf 9002893916859104002108) (lf 3227973) (lf 3227973)))) (node (node (node (lf 5033287691) (lf 3506553) (lf 14764802140) (lf 5033287691)) (node (lf 24741897609229) (lf 85769423798300) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412361) (lf 1004418179181199434) (lf 53331750412361) (lf 53331750412361)) (node (lf 112434528969722038816768052) (lf 8707854076080038838292) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013723795) (lf 1008900880973979692) (lf 12013723795) (lf 12013723795)) (node (lf 64325524332597) (lf 8264961094718503436332) (lf 64325524332597) (lf 64325524332597)) (node (lf 134705007206597) (lf 120952453365768) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443613373) (lf 945866977925742628) (lf 16443613373) (lf 16443613373))) (node (node (lf 85837127663780156267462668) (lf 8043537100045640073232) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138001260109995) (lf 1008908578629353530) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827031) (lf 6936642381429482881036) (lf 1827031) (lf 1827031)) (node (lf 3473693) (lf 114361155321906) (lf 3473693) (lf 3473693))) (node (node (lf 88253503491431971867082756) (lf 5234917400) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535120453641) (lf 9932890132) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500509225) (lf 9396092940) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391821) (lf 120958896275516) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204363) (lf 3424597) (lf 115461874925636) (lf 1204363)) (node (lf 2751782949) (lf 1008926169741606936) (lf 2751782949) (lf 2751782949)) (node (lf 6107521035) (lf 14966636582) (lf 6107521035) (lf 6107521035)) (node (lf 1941613) (lf 6789203541226405904404) (lf 1941613) (lf 1941613))) (node (node (lf 86321394720907) (lf 837759150552727568) (lf 86321394720907) (lf 86321394720907)) (node (lf 103365704237196) (lf 819747494782468136) (lf 103365704237196) (lf 103365704237196)) (node (lf 14027391120) (lf 14764728412) (lf 14027391120) (lf 14027391120)) (node (lf 16577880279) (lf 990885382684229668) (lf 16577880279) (lf 16577880279))) (node (node (lf 954848892909928580) (lf 102265521045562) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968418983) (lf 9150539918246993887276) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 936849882931986440) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105583) (lf 101166210285606) (lf 2105583) (lf 2105583))) (node (node (lf 8117414155484147122316) (lf 1116971880478572560) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441222253529727008) (lf 136347495825486) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1925349) (lf 91268860657676) (lf 1925349) (lf 1925349)) (node (lf 3195179) (lf 7453367412465659838520) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 120959567364166) (lf 4630814725)) (node (lf 7046897705) (lf 774704901304713244) (lf 7046897705) (lf 7046897705)) (node (lf 5033730061) (lf 909830485197799484) (lf 5033730061) (lf 5033730061)) (node (lf 7584194665) (lf 7674692292762348781588) (lf 7584194665) (lf 7584194665))) (node (node (lf 5301723143) (lf 756694358065217564) (lf 5301723143) (lf 5301723143)) (node (lf 7583670289) (lf 900812291967615016) (lf 7583670289) (lf 7583670289)) (node (lf 120410953375891) (lf 909804095508938760) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153058410315284664) (lf 909828284765110308) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 18143619751945) (lf 117660831318102) (lf 18143619751945) (lf 18143619751945)) (node (lf 3825639449) (lf 102262098051124) (lf 3825639449) (lf 3825639449)) (node (lf 53332555817045) (lf 1098986069003108360) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249018081) (lf 7748542331546732412970) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269903) (lf 1008885488885170192) (lf 1269903) (lf 1269903)) (node (lf 125908377182341) (lf 115455096930312) (lf 125908377182341) (lf 125908377182341)) (node (lf 7047258149) (lf 101164465455116) (lf 7047258149) (lf 7047258149)) (node (lf 3506491) (lf 115461069619256) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40133852209157) (lf 3285391) (lf 945870277937086544) (lf 40133852209157)) (node (lf 15772000427) (lf 85769423585308) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285802479628) (lf 990899676537126980) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16577880243) (lf 114359142055956) (lf 16577880243) (lf 16577880243))) (node (node (lf 936836693155233932) (lf 878301994438541356) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 33538930286643) (lf 94563234906156) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995510293) (lf 81370839941128) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846332125) (lf 909834881834975268) (lf 16846332125) (lf 16846332125))) (node (node (lf 14698111115) (lf 1116971880478343184) (lf 14698111115) (lf 14698111115)) (node (lf 33539064487979) (lf 1117012562409111604) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305045) (lf 851976) (lf 15101305045) (lf 15101305045)) (node (lf 3277077) (lf 103366038880306) (lf 3277077) (lf 3277077))) (node (node (lf 10805813393) (lf 92366493253656) (lf 10805813393) (lf 10805813393)) (node (lf 127008023060679) (lf 9396019212) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 7674755338759085572108) (lf 16040911047) (lf 16040911047)) (node (lf 3162439) (lf 7674755365147364638780) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597722763) (lf 3416479) (lf 16375513192) (lf 9597722763)) (node (lf 59926403964941) (lf 9150539909450900865052) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750412305) (lf 1004423676739420234) (lf 53331750412305) (lf 53331750412305)) (node (lf 136905641320661) (lf 9003074038853966594068) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161436819) (lf 94565516730412) (lf 14161436819) (lf 14161436819)) (node (lf 33538661720085) (lf 9150422824656682041388) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269653364932) (lf 828753594659684360) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1153058959936815292) (lf 13959299108) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 121506572230805) (lf 774698304234946576) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126003273486385306) (lf 954873079682203720) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 106390194929471084095471648) (lf 666609717644263436) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3440927) (lf 115460666966066) (lf 3440927) (lf 3440927))) (node (node (lf 88255274414894044026257412) (lf 123151745187864) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259970569) (lf 93464864047140) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205353373736) (lf 9003001976861882023948) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408207) (lf 8707854098070271393852) (lf 3408207) (lf 3408207)))))))
set_option maxRecDepth 524288 in
private def p29309 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd3433b47638f861d8a858c5e7216144c60888172842f1c9410b82b68e0f02a4051870700a200a23c8c5c100621e42897c79d0f0944b688c873b0e5944ae0f180b6a2530adc044842e8f5b21ec3d6512781fe1332892c7550fa9448e1d5805307d5448618a90b0a23f405422b8deaa23b0214216511b90721dce43f8772a2331b3436585b4816f031407240b38166003c05b5117810a10ba858c1ef2161444688b901b2222402a88bd117087e10f46f85117a09a115c6ef51158d9e15743815113829a14a2888c445087a374a885c085086112ee36984bb0a6d44262ae83990e09330669b8d5708ae3302880c60f0c59038606280e0a1fb1f3441fc841107d43d602090a3005143ce364814f06d143be2b985610b1143ae2ba86db0e59439e02283c4a1cb1a1438050e18cca03fc16c41a18caa16d434c868a833f067c0da81a09e5f16fc0fe485d8bba013c1ed48539f3a1f7e03487870eab21f43aa41fb83f63f0a3c8c1e70e8f0c0414781fe8e8b010408e41fb8b6e43cc7e38d2121de43ac7d983a51d8608ec3a28f1f0bb607ec7d183ff21ce1d0e3a187910d8d07ee2e78fc50e8e173c7e28d210e8a3c7c02585db1d8608ec0f390ef21ca07ec3c287430f2208123a3cd210e8a3c7c02585db1d8608ec0f390f321de43ac7d98fc70b6e16942d08f9d0f0a1d0c3c88845040e442c183864d221243f23a2cd211d8608ec87790eb1f6616dc3a285cf1f8a180c1428f9d0f121d1c42e863f0c4d1d3624c858c8e8b3484761823b03ce43bc8798fc70b6e16942d08fa30e8a07f4182830105de38dc7ca8f5101e60b6c1b68f2f21c236fc020818f02391d166908fa307fe43cc87790eb1f660e947e385b70f1a1d343ed83b7087e10ec26784e30e8a36fc7e08e3700b201040c89101023d1d166908fa307fe3b0c11d81e721de43ac7d983a521e63f1c2db8fad0bb2013487387430fbe032c03487550eb21d143a687870faa215442950e783ce1e143e9885110a707f41db866d0bf91f7e6908fad009a103c7d183ff21d63ecc1d287df10a6118c87346c783d2176c117804b04091b0e363871d0d8543be0188ec2a1db208c4418764a1d743ac2d1859f085d43ae69090f31f8e16dc00f80851b7e00b48758fa307420ffc87783b721ea43b47e050ef9a4202146df802d011e3cbc87785b70fb61d343c68ec3221f08ec7ce50eb9a4202146df802d011e3cbc87781eb003e005c8798fc70b6e168c2ce85cf1d863f1411d86051f3a1e143a1884508a23ee422c8fc121d63efc1d3864b0b3617647d6840707cd43ae2d185a109d643aa87ac455087643d2876c5a30b42133c26b90eca21b08d41368f9ca2170e94301859aa213192c3268fbf01fe3d42883c07d04ad44160f38037052207fa880c0e70f1a1d343ed87850e8620441d090f31f8e16dc07980f51ea23efc32684d709620edc2849100a207079c180827503fd44062d1859d07da0fc41f48fac8faf1f5c87dc86f10b907ee0f490f31f8e16dc2d2859f0b9e3b0c7e2822503f607f41358279051e0bbc87d8f2ea1ff0c0433c50fd85b23d4287bc63f0bf543ce2e68fc521ee43ca87dc2691f2a0db47a850f78ba23e8c2e690f71f8943e611a8f9ca1ef10f422b90f59f6602146df50f38ba23e8c2d1859f087a10bc7d947498e9221a433c50f18d4e04e419350ef84ee3b0a876cfbf21d714ac26550e981a23482873c49f1f71439613c82911e5e020c6df50e3888a36fa870c03903d609dc2e581faa1bf16c42d083c8a1bb136c0758116a1b7172418281fea1b31a9c09c8516a1af045c3afc78b10be1d7a86ac1b3106221fc3be50d380860f12868c12b0d1e433e0a386b5219b1db44208876a19706e40db82b50e520ca2864c1290d220c4c35a87b3110621c2093c6cf0a6d04860938011024132d665a82850506332265accb5051633ea2c6c5730b1943161d690c4a18f428c08e50c58c36023c21750c18db20dea851c0f101de071a846d0c10f211c1e0bd81850146071c077908c8e0b1c1438d8706a11b07bc057802902f60614846479b83e6428a3a8c7510f351f9e41a87e68fdf21ec3f750c38e861f7a860c87b10a11fe643287f8a17b0ea485e4e998c0a180c74c479d90f61e7285fc749102d214e2ec83d88fc31d1442947b18e921ec23d7c7450fc11e4e3c9887d0f5d42f62e884fd079142ee3c9887d0f3d42e643d87908f4321bc3d050b7826604dc01450b5826a04c401450b38d9e055c29b50b180b2086a857c0f305b142b638f90ab84ba0aca854c341065e0cfc50450a7850a0a0c1368daca14b3c441458d94a14703cc32d82d8a14306dc0de819ca13f427c7d2843f1f69427e22184551f3d42760dc81bf0339426e84d8dcd08aa3ffa84dc45708a6372a84cc3f107fe351284ac31506a93e760f381fa9eaf3d5c84a8f9c9b5f36bc6c682ef1b9d425684a8edd05c23d9284bc71b04c20dfa7abcf5705ee0b7c1798eb6a12b0b9417d8ea69f3b3e747abcf5705d60c047524f579d960b9c7ab4f9d9d723d341778f9ca00319043219000a127423c8488b89091626a2848c483090e11bc4d7508f890a12242398b7aa11b01540e3508b80860f22844c0410249421e8439089005a00c46b75089a10e332c01b8cb2a10f00bc01a803b196942168428df908aa41e2842c45708a637d2841c1dd073d) (ReplayFast.packedGroup 6 0xa28dac3cd0d2a04bc28651b38b420b6236ac041015d0b4e36a815905a60e028d8c0c5235f096c159499f858a267a8d6c7750ed205128d5c82f0ee146a62398b4ea34f0a446d351a58b9e0f028d1c12b028d46860f085630b15467e0ab8538a33b18d4234519b8bce0fa28ccc1bf01bd465e0e8857ea32b2d941618aaaa3271f3441f8580a323031415947cb8ac644a23d2c7a50f95463e34486fca237446c0ba5175a1fa15fa889c739222545ae0ba911b0afd458e3678538a2b718d41e6846aa2a3078c2c4513f8932078c2c6513d8eda1f32894c1e10b11444e1a39082a21b12a4293510785862d923ecd0bf0fb1440e413850aa1ff14f42c450e58f461e0a86dc74b0f01213e0d9884ea19303fc33282daa05302440704f2f83e6456a383c0410e0d28261d6913e8bc307bc2f0488b87f2454240bc2fb102d22261d691288afb1cc42be48878b9243fa442c33b2191220e2b9917490ff15b48b5487d888a40a243dc033227921d68b18a0890df182488348698ada444a432c03b21b521062e49102906b079c79748218e7643923e8c5bf221907de0f381f684ab07ac12a425783d6095a213c3a5084d15fe2b5857e87ab0e8c1ea43db87460f6a103c1e9040d080e0f48202840b07a410241fd83ce07f20fcc1e703f1094e0f5825283ff079c0ff42cd83da0b32258c3a709610f5e1d183d687b30e8c1ec43dd87460f72256c3a7095912be1d384ae8a4b15b429245298ada14a2234c57108d11dfe3e8877e8f9f1f443e747b98fa21ee23b7c7d10edd06ce42081b2900b2104410477990821de23fdc8410ff51f0e42088048edb21043b6400b8f86002a3d5c7c30f551e3e3e1878e8eb71f0c3ad474b906a1d2a406c8351019206641a881890c72194431480390ca200a3f6c8650fd91e9643287a4903f21d440f482790ea209a3f5c8750fd520c643f8830903b21fc40e47f790fe1fda425c88310951d3e441874e905f220c41748239106208a3fec8830ff91eee44187ba8f67220c3d9485f90be21a23e0c85f0f81202e437880a8fe321bc3f847a990de1ea23aec86f0eb9202643e8808908b21ec422474190f61d02408c87b10211c6644487189103221438c484f91161c62426c8870e31212e44087188b37212c2cd48499092166a423c8470b352116422859a8f07213c2cd4781909a166a0d9c78103651dfe3c181b28ef71dfc0d9474f8ef606ca005c74f00151d2e3a5800a8e831d04005474783ce17043a3518d808a13e41e445278ada149a285c56f0a1514362b7850c88cf15c423344658ae21192235c57108d512ce1d384b2a31715ac2be457b8ad615ea8bfc3a922fd45f62ba917ca2ef07748bb41278aea049a845c3a92115457e1d7915ea243179c89051338c1244ca10bc0c9042d44761d6911ca24f1994893510b875a442a882c5c5220943be0f090eea22f0eb488b485d8746217286fc04321bd439e1d490e6a1a70ea486944bb8aea12ea859c55d216546261d6908a878f0ea41e343c587520f1229ac5750a690f0e1d483c287930ea41e443c187520f02216c3ad085910ae1d6842aa15f07cc85744c5875e131210dc1ef043509a60f8826885ab07cc16a42d983e60b62266c3af0999131e1d784c687d30eac1f4451b8aee146a28cc5770a31145e2bb8516a15b031c85642dd83e60b7216bc1f305ad0b6e0f982da87d70eac1f543e787560f9a1f1c3ab07c50f961d583e4885f0eb42174431875a10c2265c3af0995144e2bb85128a2b15dc28a45898ae6162229dc5750a7514de2ba85368a7315d429c45878ae6161a2c2c5730b09162e2b9858aa2f70eac8bd5159875e456286cc57721b143860f990e0a17b011485e5187828a461641d876990ea1da22f0c21b0bc20aca8c1d0b1081d460607a81248efb1df40d9482b908220aa3dac8750f6945fe2e783c8a2fb057c093517b80b2179c1f551798192031c01443b787420eda8bbc56b0e7215f28bac55f0b11425e0ae9096a2e71ce42a6810d22ca446c8b65171a2e2136c26b8e4ca2e3399c271901ea2df1b3c2ae870089930ebc264516d839e0e240a58172a2d7053c36484a90a4d3b8e368837a9c27384c7718e0b09aa3b9a2c0c56b0b0145a68118e6f09be41da8b3c83b10e721d443951658ad607442a6857ca2c70d241a5833913ad2abe38e87230df9132633284c894132abc50451618aee1a8c1ef85189feb391c7fa84d91fad132607f84c88f471f0c3d14aaf868e0cdc5574a0994120cd44f0515f81ea132a8aecf0909a23b928adc2dd005209940ae837ea2b315d42bb84c4a2af17942f0872ca2ab096c1bd4f0b89b234e270bc6d106f9384e7858e1309a2385a785c4df09b23c2a8a9c3af099145462ec804d0bfa01ac8a7c8550eb320d43ac514d8b36081c3a8884ea2971b441bf514982aa06728a3c5bd0bf945160f5807104a5450e15891418c7218dc2da425983d601c412c513f87d6103a89dd13b20460fe4803513b87fe0fcc8205139a27244ec6eb843d1bf944ee89c913b0876376a89ec3ff0b7a0eda89dc441227337a46f284531ba144de227844b0872403a854c0d501ae32e259cd0a9226e0cdc1a58b38a26f42a4501833913e544d6391871b0d8940a6221843f205144ce0f5807d04b11f6e41a87da8ec320d43b048178b92079c40b881110be21ec3c5886703fa)) (q (ReplayFast.packedGroup 6 0x10bc6a852e59e260a44222802b047616dc7ce878d0eb21e142ce92e507f2415c96c9044a5cb03ac11d81e7005600341d392e5009a0f9c82252e5a5ca1d02973c31505b14b960498068a5171e343b081151686017494552e39cde41fc2db864b20fa3c3c6fb81e705220c1443292e18e921e2a96fc30525bb20444338678a5b70234047837ea44f1a9c91352d98b3e16741f38017085d4b5e01f81fe997700dc0188cba8f2b081416387a90f294b56020812525a7007c05a52d1843e3e72967c52b22bd4b3600f80b0a59703b432984b2a593147c25952c7a1720812962c01701614b0e008801f015d4b0626d92bf8c9619e233bc6af0ced4af61488f9ca573176495c52bb80d2453c2fd52b987ea4ade32185faa56b21442fd52b38bb217ea958c65922a54abe32c85b4a24b00cc1db912500d14ab63f38780a19b43340a252ab8c1e445a931d263153d01ae026806aa5531abc48552a78cb203d427a9152a54b003400c8122a5472bac0fe52a1809a0504035529f8732049294ec5d907f21e1c3f090f6a5374a24258529980620bbc41a52978c0a211294ac01107914a4e2d3842ea52342fc3f2528f8b920bbc0fe528d8196127a945c7850f1a1d043b08095022d4a2640c878ca50f1d2c3c652858c1e442a941c017015d4a0657581fe87ab17641ea527f8a56442a93ec5d124f919ce3c5885f0ce549f627b908aa4f703fc33282dca1f743ec3135279866e2bea93bc65b05ad49d600f81228ebb1d743c4527383224222938c5d10d7949be1fc85d9009a0f6a936c03b022a1d7c0fe514787e217648a3526b89ea49a607a8122a4cf07fc33b926590be1e2a931c335066e27523eec7dd1f3947560f881ef0561146e260851a8cc7198c8ea52619c6a3ef41828ec0a15700a48bc90aaa4bf1744869525d8d021a248a0525b85660ad412f820d0b69496638e8518a4af1c7c2c65255a2ce1ada929c4a108254946347812b0a19493e0b086db0a6d493639f86c08183030406180288ac31584925c73f225149261ca914aa48f1a540978312a48b04ac347850aa487485c05a52418f1e1e0a91fc47d13d148f66b482331e3148ee91d824104663b1a91dcd25046a33aa91cc83b107a21cc43186b50e2a191291bc58124661ee442150f5810607c487a5235810602d288dc1d1029a150c88d918aa0b30cec82c5233867604a434883129b330a2c1428d98a4630a2c1428d8aa45f370c1418ec8a45b3c641418e00a4571ed418650a5a14a48a614282831bf1489e09c851aa44b1a3c3585223825204ac57a50598252487207ed13910fa403c22b905881f303f407c81c6a44341546fc843f2049487e25a8512a10b4214810521d8e6246160eb9184a437003400b80b4a43307842b08586a42f05540e3521582aa0dfa8f0c06323c147ce09791f2a427061c8515211a3f63d5a8eec39723b9483e2448471173d48360aa8e16a3cb196c3454775829a151c89841b382aa47920a1c12f0d2a06cc3db8310819f12d428b40cd82960734067816f019a03443bd87690285033e3ba87710ed21d3c0678142a407480c0ad82d4840f012c103520b855e070c1955203a1c2480c16b52098c3209a2903c10b039605ca902c1470eda1eda8d6d1ad02f1480e3318536a4030abc13290b4a3ff0b3c8bc51fd85960da28fdc0f305a947e609c8518a3ef45e415a51f58e4614da8f9c695062147c600c811c8eff1dfc40351ef822205e23dfc7790f7d47ae10482b1055e1ca48f551ed84120ad48f5c1c3065146a625a90d896cb0804126490b96ca46a448551e9808645fa8f3cffd1c82138c7e751e3837e03923a6c1e30e7a1d328d7c77302e946860798122a20f167c5b1c5ad0d152d7e413883a969f20c441c4b418ef21f32575c7dd076d2aae39e91a094c306e42c64a038e4a46ba4cfc823106e1602486c213059e00a2485cb4116ca267c15e8aeb121a29840e7890a921b03140f18b629217267c5b280c5057a2bac5a0910715562d3c0f18a03121a242c8e191e3012229840f183890e7a2d7a8e7c73d0f952d065b2899f057a2bac0628b4114c246fe0ef8b63815203725a0cb65057a2bac1618aab16c6077439a899f1406153c2bf883910861dcc3e791cf237e470c84181b507122d048f2c25b2295473e0628a03121a242c04891cf23c72d048d8825b0e4a0abc1bf820b02b246da0a9c15102a600a28f0c129028d477e41887fea3bb05548a551db82a204640cd51d98e3a1c8c38151d78d3e1cb28eac65f0e59474e3f08786a3a31b3c2aa8702a1d71a9c87551cf82960e240ba51cd853602ca8e5c72506fd47261418da6a38f077439c8580a387031406e4a0396ca280c1cc91c2a30b16048c28146a38b010c1e14b5f8b12052c29e855502ea2d7c3b8882f21fd280e5b28a0323870af457551c1855e0ad431b82688fbb1e3c3ee51958aaa162287fc6c9082e14a25abc25f0c39280e4cf919516c61cf40f190ff232a2d8c4cf8b4f14c21cf40f183951682280c5ab8588a37f0cb459c91bd841209128ddc39f227a051a8d5d0b506512d5e0a5855f0aaa2d5c5af810d082e1b248b691ab0a5146565b28489133e2d941ca8b4114c2153c39b814b039e46541c1857f106e210c3dd87cf210603141968b3904120abc15a82510e520d9c1648324933f267c5b251b9853a03828dbc0a70142) (ReplayFast.packedGroup 6 0x8143edd0b90ea5106601f92a284072fe40e0857504062f4494290bd0dea3024602843b1829080e10186f51941080e20c8ca50b7e2fe40e08575256e2f8494287db18423064629803f09a20edc3e990b9187a1bdc61b8c41044a0b9c617879b060e080a61ec2f30dee31023edc575250a14f470787db18b1308695b843b18b9148e3ad87e888332fe4652841918421aac2df90bd0a4608d42fe88570f1e07e414086f71879308620c86ab038232942ba8be1250a08d401f85bf03fa1e1c3f085fd18321bd421d8c208fb7325c21d8c7688334a5c65285bf17f2383c2e681c10aea4adc5f0928518ba0e8401f81fd0f0a1e343ed83b7099e1bd43458647083210ec2688c76883316fc0f38c2118fe10644224e0f89ea383a95bd0bd17f14a5e11a8ca4a5230c5416b441d8b9e434a20cc575083a10645a4517f8b7e08d495b513d87e2317282bc1c117c132160f585b9252d31960a2913d073d313e2ed85d9183d1c9e00f81248e43007c08e41c18382415c39581c5056507069488bf925c2313c9718c8522fe1c9c39086ff038231928bfc5730aea45fa971c44518f5313e27c8c4ea5c3437462752df8f1e43e296bc0f3023943e601b85bf050643e2965c20d056945fe0c9856698cb10fc632510f8b7e443a633c61104d1313e62e843f18f5306e27b86f9038130662bb85db0bb2306c8bd8c668eff1dfc23445238aee176c2ec8c1922f6313a290c5230a42213a24ec49d1915307e2bb8c1f22f631b2637c04522fd30862bb85db0bb230848bd8c6ea5373a0464952998b7e00dc0ff52919942110c63d528b8cb603cc16d4c3798820b9c60d8c37185e0c543cd51b38b964b5a8cdc57522393956439884c838349f42b981bb038215d485e8e54a333013c2ee83d89967192c6595133a2ce1ad2893c7270e4215cc2ba8567032a1bfa882c4c722b243de2d09294a1cb13c474050dd8b9e463282bc575077f023c1df4eef8cb60b6a756c575085a10ac007859f079102fe2448a14817b02f405f87409b0b15dc2ba8d8493730db41cd49ab8ae615dc75689b908e226aa756c48b0ae615dc23a8b949d230fb42bb8ca5178a0ffc1fc8c5d18da0f941f1800d0b3a0f12707c5770aea383a740c65922b139560cb85669c1f03d42634d85875e449a6c1c5751af7183c21546db8db605841bf4d79853a02ca6bbc059233535c612090f69aa306d48cc4ce9809e081266ac29110c933463ce8256999b333417782f119953336668830519d1221e14688868b37166c6664ccfa52212b2666c04519b532fe181816721b932f6367853499674374435c76110d619e2483c6110c59221e17f816721ae07fa3d1c60f085d166e6b18cf50b920c1426d864b25c2079c1418864877f186c2184095808601142e885cf077a0efc005800f012a136c2cd8dfa8e8f0e64154459b801e02542cd84db2101166e007809509b6167c217844520ad02566be80950b3e10bc72d4095888a39c2005c5a10b3e16dc2ce802b0022003c00683a7094e4b8c00580950b3636046b78d8303ce192c3a387850f161e7442f88871aee0a142178d7b0c0621142ec8d7907d214244838d730f4635c489990d906ba0b723d1c5a100220db486c82dc8e8f08ec2d085b70e8e4a647ce8d771ae609e43d18d708b37166c73849078476192c076929b25311e8e1b682da8b3716842cf85b70b3a166c70a87a3088a10bc72e47a384760a447ce87870fc21e140f383a70c9610bc22287a3094e39541f490d905b1166e2cf85b70b361e14483823b2579241e222842f1c1d166e2cf859a8f4717641fc88450c4217ea2cdce2b10224b2c222851d0862396a04ac5a10b3e0e9c6708ccb19c632cc3258095220a1e143c5879d1022217c4438cd50b363344965851d0862111466c459b85b60d741b68ef9199d02560f385a10b6e0bbc18082fb19a2335466982d905b60c541ae836d199a333c2ed860521ca3be2005c59f0b6e16740158011001e00346a8800b19ea192c07583a703ce0c1404a8cc925be12c425985090a3a0fa42188cbd197e176430187490b3502566b083050c964b84882400b8c9616842db8d850016025418292e8812b192c07585b70b3a0e9c7888e8103da0bc43d1876110324374483804d012a1d2a740c59f088a10bc75649238bb20fe402683d88f4721ac95f47838f661f141cf400b8b6e1674945800b043a090c11787831d92453474747838b3e46cc1178243088a10bc75f83151d11002e2ce85b72516192c07585a10b3e0e9c005830305fa0b6416d87a30fd2206c42b84b10966142428e83e908623a042ec83f9009a0f642fd8923082e1e0c3108efc9d033bcc2228eee8f470d7418387a30ea2081c74083151d923ae477c836d1d213a061ae8e8f1df23a141b68e809df3181413f8258920f12c428483e91de1002e2db928b01d6167c1d38ef910361d8c86e811516860174483809500153be632580eb096614742188f11088a3be2945c0eb074e079c182823b25154bae1fc90429b0b192c1d392eb1b0a3654974c23b25d1453618a821a840f176c1034d85860a0c0c17e82d905b6366c6c68d8b060e0c541b68d851b0e07a42ed822f009618148a652eba5d60bc41828d88a5d709043258d9525d34b840fe4d519aa237ea972c5d907f217f26a8cd5121014a2e94581fc9aa3167c00792e5088a))) (q (q (ReplayFast.packedGroup 6 0x91c16e52fba5f60d0419f8a26a5f7242c97cc34b14014bde56b92e98696277a741c63f25ee3ae474192e9048d3a0e97b8eb9153608a474192e9855a3a249748ae8a5ef2ba419f89eea5eb0af456b52c992160cfc4f8426f84de3c44964828904e63a4c979c2ad04914bc605880b525df0314976c1df01c94b2631f92c925c20922974c725242a0e3c52752c98b3e3a3c2e88e891d9a115c21e8d8d222e3b42960c08301614ad60c892d49d132ba41c28afc9d0f06d40df80dc9d0b03dc16c426f84de18fc16e82291d0e0a241398e85055a3a4a743ced51d1e17442cf8ae9070a2bf49708e87087a4bbc7444e8f8e4a1c7c37f42dd8b3e1c9438f8a9b0dfe4b0414482730ba23b34749843d0f024bbc768426fa5d23b6c2db87250e3e0b741378ea3055a3a3c2ed86ff0ba23bac67d83ff0d8e1f6c85c82bf25691f6e01983ff076b012c1afc6c70fb601a216ecedb0b3e1c9438f92ed0dfe1c0c34186890ba22a745498a891dd617c41da82dd1d1e0e14546835f25de3bf421f8d9b259233ea977c72525b610ba964c04b0d8e2a4486287991dfa1d6420b8069152e032c2ae80b286bf0dfc0df82ae85bb3b6c2d08725055a3a8c96482dd151a0d7c75a47ad8f5a0b32976ca9b25d3090467d52e38d061bfa970c5a10e4a0ab4964d2a306fe0c5407d82d8a5834b0414482871b354b066c6828b1db54af615e8a3aa56f077c06e52a38e4a0ab41bd42dd8b42167418a914d00320b72383c1ef0e0d32ce26d8cb2a1574754855525ba282496a0a1c56f028524360f9890ca3f31a7c8fc46778b7619da338c5c10ce14a7618192c0910f00dc4434d718b7235c2916c5c3253936666cc922ca3c3074c8f046518a861942604c5bf18114a8601b92bc99ab079c66a4cbf806a32fa87fc14f21fd456e23c915a8afb15ac2be52978e622212887c27f252d351e09a8d46997700c48874207845e081a43dc03f1975146e34f851a83670e540d9486f8e7a220a1d0c3a110f507ae0f5886e90cb079c43250838e72420a859c5752165147e26d851ea53748ec118823f19f14a5e038860504ad4a562958430a3f316cc2d890b700520f8428c5159a146049289ec53f22ed449e35391f8a1af156c86b51058d220c42872c08300fe0aca86bc4b5201140e600f801101b60634057500982ae14da802c1bd036e06627c4c61308613dc62ef83e69d5b1ca42bb81370a323a0602981c69a8f083c194423d847a48ea233c0bb08fe119a6a1cd4301ae03546614d439aa603446f54d379a6e38ac1738e149a6f0bfc1748eb09a67077c06181c687df34cc1f78d4707f2350a1f7cd3307de34dc1fa8d3a9a6734cc6a38e811a8534ce1f78d329d03351c20090049a87350c80c4d4787fa351a73ec5db0409396672c82ed060a3df272cce6505de38a272ace5505de0bb472c4e559c4a0c147b84e0f9c1e3e241828e2c9c1f0bbc1768e7c9a8f0ffc1f990389a8710041fb900887df0fbc6aa83f11a850fbe1fd83ef1a8d32c633182da993b07540a24c7f839e07640ea894898ef31dc229843d1fc531de7e884411f9529fe4e8810f14fd2f062a68e6c933f12a42a38e68909b0e141c48a5c8c37186c047855d0861206605d84810c6a11aa3c0c08304d11d6e38f87250df91d2e39d86bc8ca305340e881748c9f0af4162898c8c771cc491245998aee15d465084eb2209147e01d830519650f6e39881d7133e4912084c10907b62f8460d8ca1088631ec6c1845919510f6e08480430ba20f241ed85bf18210f6e0848c1f233631ec8728c930b320e8c62783db0ca2181c3c081e718210f6e08484fd17f2307c93e8ca1233631ec8728c930a3e2f14017804d24be0fb42cc88550f1a03ac2678669189e15a432784b31036204c120875b0f5e17f42fd92a107b61a3c39786b10c763952327d0e519261944327859309fa2fe43348c4f0ad2497c1f68bc5005e09042fe85fb0e5e18ec42688730d622f0460845998212439464984fd17f203ac267927d1942466c63d8c1f103231dc2cc8c7f1952497c1f68759233631ec02183a3178a013401782410e9601a4037807d019630a464bc29b016131fe8cd844118f531de07592c898b3447463d41098212307c89e8203038231745f08ca9233610f463d4c538cb21332084cc5d0212307c89e85bd007a0edc3ea87e118a6313c2fd82351821314e62e8c53194218fc654843b1b0631ea629c63f0dea32a2620c611056530f62b984a0985f196c9734bcb8076435c0fe4bc185f207f2445c5a100220f1a402d1e9224d13960f38865225e21ba255c25b249110962398ac2821304242128c5d09c632b2212c425099e4a6a212c10909b23172084cc1f084a133c2d091590ba230f42e79127021110962678c1f0aee15d4617908b02124a54263410982122f0426d8c1b179504260819087099e3ab41d88c11009a0fe429e83a3189e079c2df823b188201ac44587530eb61d5486188570f0e248c1ed85fb18121a3c397830505f20424358874110ee201427284ab108a109463d4c41847616fc0f3810f020e07f43c2874118f601cc5f04c3d987a32c426d8c96987b138426a8c9c986f248c3f3878c985f133c6178e81194213846564c2f994213546494c21806216fc6b8828510ae1e3c8874c198ba2422a60acad308ee2b12604c23b03f9301601d811497a3) (ReplayFast.packedGroup 6 0x4d7e548873701222a640ee847d26be28a49d293971072210c3b987cf27520e0c0bb908305f24c9a9d4c7250e3e1bfc9938689071e2a4c0888176a6bf03142d1859d0e56077c04f80a504264d7c0c08397038e4e9e79091c0a6bf4cdc392871f0dfe4c9c341832f261e4e0c99d41a38e4a1c7c29e855126bd05de0bb81a302f14e96392871f0a7a15349af53a380763e729cdc32d15360244741871f0e6e2a449cd93a307064e8451481cf073e1f3441f8779272e2a640f191ef0df216228f7c75b271a47ba9cbc47d0afe4e5c2a6868915254e8606285a327414e8e9cd8a9b0e6e0cb40488e830b461c9438f93a31452073c1c7839f0f9a1de437f87030d1247be29e91ef15254e8e06293a183be027c052821306a14e6e9938a9aa72f11f42bf853d0eb5084e39590b5242e071c8e08151042600a29cac2ed1a294e160d58172a68f03fc2804e83a70a3a0c54d82c1131d4c668bd9123055d03261f380c9055d432e5a6899d08fe2d8274bcb3903f530563998ef484df305498c826f1d2e432a9a0c34b15ad432e9a093852386078c9ca846d23fe0ab48659346a72b03849c29341848a0ab48ff52fda5fa242c59b833b14014bf697e83450666281a97ecb6f0662289a74bcc1526323a5c9a082449e2f01647b84e979d2e4c6460a826f1e2e4e14236874d26aa4bf411e936793be0cfc5545347857a4bf411e8ec69e2f4c6474b9385018a3c5a9a2cac508e22b4a8ddc2b925d13c8602a821a8453089c692822919fd089e12082271e413b1e4ef833715593a5e1379319182a3b1c9c2929b1d42168c2cf9345008621d49ca80db1d2e46ea763cea1270a16749a38ceb1d8e4e6c20083f91d823af406d87e6a68b3a849c285a10e524d1443a8e9706520c949b3883ca72b4e14062935101ca4e6c8654eeb9e3233ec1ff8eeaa68b3aec67583ff1d8d342e89d8d0aa5eb0ae497a51ffa72a4e5a8ddd345107a47fc3c04ef583aa46ea755c04f1cf9383677a8e0d05e23aaa9cfd12909414e2615e9388a73b0aec4e0428b8516363a9cccaa313b2042c5185385857a4e129b5ccf51dfe0ff47724ea1857a4e6260ad319182a4d041244c15a6aa3a84196931904de031460a874d1e2e11b497ec3830572463e392871f15a6420c39c81dd0f9a20fc2bf853d0a96463c5644f1781c2104c07283bd03be02d40418e9c982b4c6415c826f1d42031498c9355273620f49a2832d0706168c395871f0e524dac2e886bd182a470c0e38083008642d41ac4c158392078c60a4efda5fa3bf4775843b1e2d305660a9386a7373a5c9ccc2b9157d305660a8abea6c701549b1536b8ba61a0c1ad4ea1a6324dac7505341855a3a72750d35527093a7678882731d393a5e2ce82ad26b6339e673934104e63a841fc8e96a72f3a8c1388d9aa663031c998508d8bb61b1c84685fa99cf33ec1398ce6a72b0a2c1398d86a727333467e47838e6607543c15391857626c64d88471137d4e3e15d846f13614e36392871f262542666af90991a714d160df9345055d48061b782daa3ff47fc0e19200a3ff1cac39481c723fe0caa9c5c2bb13394e2615d89a8a707075c34881290e624e0a9c3d19315a54e1615d82b912f54e0e2c0883b27031da43da887327010ed601783b4a70344140a282f10d6139ee3a980689cc339ec7304bd197a201a29bfd13b1abd4df6831863f20c939ee32186411cf53986731863f1cc14dee062937983be126c07253778256043c236932ea6eb078c24d5319a6aa4c6494d8b3126463b0a94dc71f0e521b1211ec23d25353a2e78782291d154dce0ea847723254dc6398936f83ae160298cd31926d709249b5936d84120d529b5c71f0e521a0c35e531986b64d54137838315360b044c7832d0e3e27bc0ea936b260e1744209913f08da4c629b5cb0b00ce33d29b4c47126794d9e1b6813105b54d96544833f267542ee06b8473130d21764378120815b010405647e79ee20f8c00b80c91d5a47041b882ae840b42ec10247998f321f9c42e53638632086a9a8d3630c824d429b1cf190c863c129b0c5d30d060d529afd18f15254d7638f87290d7a0d529adc05907cd4d66040818101694d5e1618a8ea6ab3c4431f8f0ea6833c649a08cfaa6a70b144c253518c7e3c0a9a7ccf51dca0fcc778534d809a44929a5c34b16191e0e3c19232a6930ce44f253479d9218fc763534395224d0c547534586e2022c8e05343879a2a529a0c3f91de54cfe3989304a67b07548c9533b8586274a99cc7cf073d4cde1618a8aa66b01bc217533383260482998c083055d4cbe8c38580a65b0f34286532b858a2532994c581021e461a993c2c315114c960ee9192a6472ba41a289eea643242c1a589e2a63f0b144bf531d858a262298dc1c301b943f68bb90fd21054c6659691938e72464c8415317a29e01a298ac0d501ae3322989c55f0df94c4688b904ca61f0b0c54e530d8d5e4202985c2c5132102b60c7811d003e02b28d6c1cb23594c260ca80b2a60f1c7c39486bc84df09bc7875305a2661602981c13904120ca2980c10f14914bfe34886b4a5fb4bf477384411dbd4bf621e84531df5490e00680572485459e23f8b149d070b14161896e90c7459c2c048618d7a2cc2322c6450d6a21cc430483d818a0aba16ec83d10c61912137c26f1e2218fc741828904e63ae4749823f055a)) (q (ReplayFast.packedGroup 6 0x40d212ac0311f3a1e143c6879d0eb201a40268f3b03d640d2129c0cb049208742cf85b704160ab47b88ce920d6355c81d8079806232ec1fc804d0fbd00161378253245209bc0718253000a263c58a807908ea0c3a03cc5b704de038c10e8253000a11ec1f6898f04920804127832d162a0ab41048af904aa01e495080d10f0a1e1c3ce87e1221e34349598d07080e115c682407984de038c12980050b6e11ec12782490402082410e83ed131e0cb458a82ad15f2095403c8cb71b5632ec61087890b2a43ea187c5b704de038c129800508f6093c1248201041208741f6898f065a2c541568af904aa21ec03c8da684ab02ec31787ff1f3a1e143c3879d0fc24c5412a80d11ad2084c2fd80710b2a095a12ac5711b5a38040f585fb0bfe11a42ca85d70e66200440182550f6a1c641b2830e998304e4194487ba54203443c28d090f3a443a2fcc5d90bf1201e9198af08fa3123c4c6445d8e5e2212036d2c70f090016852821d0b3e16dc4c387d107da093c1248209055a11cc002863f0c424d8422e87850f1a1e743ac806d1e8636ac6868407006e0344034804d1e7111767ce92a10062331a036d10f03d6095c99a8de6800b261c10e87d104920ab423982091a060804127832d07da15c42db862f00da11743ff8f9d0f0a1e343ce87591ac201a4002804d100e101c79d47ff806200dc664445d87724c742e883b1130e11cc2db862f01764c1c985872f0d221ffc3c2879d08ba3d223ffc1f91f3a19b401b8e0288bb15c40f5846910021ffc40187b50fee1c64187845d06ca4512036c987043a1f4412482ad08e608246818201049e0cb41f685710b3e16dc317887b1f3a1e143c6879d0eb20b147a481eb000a33246608d3d1a9e128422a842b0aaa359a002c00500d91f463e89353043a16dc12482ad1a1e18fc24f8def1e864a84897910e9a1f09241058f71093e355c83583f92075261e1628986900f09241568f450c863d2a3e8cd17160212044c242538fa2094c137826d050a0a04071871f04920ab479b80b32612062c9cf8f450b164e423e8c2bd04a7038c23d821d04de093c12482011c72263c156820904a601e47978b150b3e16dc88b84751e86342479e8cbb0c06076687d878880f3181458a80bb0492082457c81d90b6e18bc23a89ef025201e43ce88590c4d01e62b881eb04ae01e43bf4253931e2c542cf871f04a6343c06b8f450166128488b8f41082e44a42ab8b2a84a7263c58a80bb15f2076419683ed0b3e16dc31787d108da445c4038f9d0062094a403c5710f0a1e1c3ce87e103d6416c23485fb0bfe200440388030b2a175c39987b50f9e1c6412a830f06c20e7a3e8cb1508ea1f42797c0b31cbb473c2504e39843a09241568e390e3e02cc3e584a084a716dc6a781eb0f3a1e147ce803f06aa34f42e89306800b07ac094898700d20754002804904a61dfc23483632456200271cce391cba1f447a24e5d8c8642ec6b44e398b3e16dc3208ce98c7e35547a180311f3a1e143ce81eb222e412a3e8c59f1aae41ac01887d10f0a1e740f5931088f709bc071847b1c7209b4142849f27124e3c6744e39857a11ea674d2f31e891f9e2ee8ce888f71f9c4c78b0b093e2c544f7847b00c6354a3f3c49f0fce038a698c38306f91f9e9a987e7261617c48318d17892611e44c34d03858a26023f3d3530e3e1ca4124820b1ee249c41f745258f660c4a0bbc0fb2401038e0bb90a502ee3a0c13787e7153608c411a80c5162a333407189ef09322cb42368525149e338e0ef91c28a4b1ce40ee854f0a49038e07181c903be078c4f78a4f165a153c39c84710a4b15fc42187cf22260e0c29247e785861f9a666c0dd26ea03823f3ce8302ee1f9c54c8bd183c6470a3f3d33b2386077454884730e6e077c514854f0afe210c3e78a2903ba1cd43f381a3073d1f9e19f93268afb11f454c41a3871e4c9a0bbc1a305723a0c0bb81e3034609bc1368285050216747fd8bd10eee15f424c87e7157d2f4615e81a28fcf2f4441e87e7010602d40218d61204a0fcc8214bd18b3a0804156935b0426168e79d83f91e9505de0d182b902ed084e68782ad1a0505de13781a304260af41408091158a2b4c51d81dd0e72153c238857f231e20e43b9817705f22aa2109ce8303460314137826d050a0a042d181df013e02941098777014a077c06280cb0b4616842cf87250e563cdc15687811e4a485c0aa821f06fa03dc797804700ae3f749bd8d310bba0fb40188bd08ff3333467182ed1a2d116e9ca8cde834709bc0d1823108b648ea3bbc0c50b46167439581df013e02940c08397038e084c9d3445b84de068c1198e830b3e116c3bb8b152742293c88b8ae90ff215542af8b2b163a4ad420b811119b11fe674181e30e3e16223bbc2c3034515f60f1925688b709bc0d1823504623a0c1618b2d03ba1ce458a852507064e841cf8a4f0f9a20fc22d87250e3e14f42a686fd0d122c72292c7250e3e1bfc38186690d0614f459892550af9116e238857e83470244741826f0b3e2a6c9cd8a9126be445c23991cf1452073c0d1939707064c9c71c86f90aaa157c8f78a9715264b543b88777029a105c088882f0ff2116c72e84d70a4938e69938a2903461c9438f86fd0d124d9454992d5022238e29cbca290e4a1c7c37f93270d121a0c1c78a9325aa4c3c08883411c65) (ReplayFast.packedGroup 6 0x4ac286921d028a0f440178068a25f36ac4f189eb0222271246ac23511a9443e28591f3094e0b2433348d5843e3ca235bc6590d151ace35b870b0d65225644a88910b69234e46988d5228143ee25b8512a19b18dc85dc0050c59429e2da9099896e4362835c3b3079a401a0d2c7310d221ac443b8871107e1f0c3d98581034e069423587e70625416e19f890aa06b11646ea44618a321184289500f95222a744308a949fbb042c528938314813d060878a329d3b3d0474e4f4b882e3f7a7a4c34b26793d0e3da831099cf339c7a0c26d050a3d2279ec6af20c53cee1a5834113c53ce638f87290d7a2a7277ac2331e1d3ba61c193389d8f429c8ff4e898ed20e0c3e4839e9cb315748cf4e57a19a1ac272ac7310b0138e68c3857a9c1f04e41954e0d84663862701c12f0a1538067018e0114bd380e085810d16a938060878a7c9b5736ac9808a3e9b57042c0868ae09b4f2be46b39059166135b6094876910e6051c12092fe876b0ed49974d6989421fe26b3d167131d308612082331841355e7078c219842355c78d47f99cb23c1c70882f11d5d148e026926f0a4601a2322c7f92725084e10986450d1e2c8a6abc2f1060a3aca3ccc7990fcd345667c82ef1a2935560858a7e9a9b06d429b4d498a8a105c8074d418576257269dc34b066e2dba143c281050e3652674c12b10c243b40a348e38aca1c023fdc71f227d1fde2af85068427075c10947778766105c80644618266132a22fce4d1cae0fc473741a38be2418a002c0050b9e173430f871f0e52238c74181a308be078c3a6912b238611b404887f705723a843bb8a3b1a9a0ae438f89df1aaa11823bbc5a50e4a1c7c2b1877688c307543998391073e1f343fd846111062b22430c12b19d11fde38f872915362c2c43085f7110634ec58e445f9a820ae447181a3000a3a0c6a48ac51aae11b42e6861f05722b4c39c81dd0e4a1c7c6aa93870b020e0c1c8828710721c0451d87f70a7a45bc22f841715a1355e2e784129aab1c7c394832d25d21afc97a4d4995a62b1406285cf26f628ec1c8849b157e1ca407283ef13be06dc78b9373065a0ca47634d41800a173438f87290d7a068c4718a8d95362cc41a48a8c9a770ecc54bcee9046634ea546c35b247509be6a48241046a33ca0d1c8e31d06031400285cf0b9a167c2ce872b0e3e1ca4546883d0346078c3a691c326621e046a086bd04dd068e00285cd0e3e1ca435e82bd11c64c3c74180050b9a0b0c5488a9908fa077430f87250e3e4cec1a58cb9232620e41c187f70e0214f40d18a2903be45bc8e18a970122105c22f41a3857a068a6a7c1292209353635e92f49a83490c1f34a8d800a173438f87290d7a238c7418d410e9a0ab400285cd0c3e0af4161930f15222a6499d847d03ba1c9438f834b267a0e0c65c8701107214f43fb8d4d2386024422f8417152e1b6c8b78a8c9a9b0e0c0da81df06fe2a36514838915191dde3bb87009a933c0c1198d549a8300142e6871f0e523c5c35e88e3000a173c137c2bd26ae09bc9874d1d8be207741094461876615442304d178576268a687cb3716da34361c693249a130e4452f4d078e7245d48414d058e62331a674c3cd0d1e1432664ca0716da29941c8933c998f075c91b4cb98e6a160265bc129028930867078e1895db395470646458e5e1912292c5250ec9238e00282490412173438f87290d7a21ee1aa824e90af2b641c28aec90932b641c78a40900f0e3c992480195ee2bc423e93248fff44ec84c445d8be2117238cccf31dc20ffc781426f8be24dfa071c2bd141900162d2826f000a09b414280e30e3209223d0d0a302751c661568f48861b0dd40e342dd8d220cec35a42138e6a0b742c040058ffe27bc10985a5000a038c3a687ff165a09bc127832d049208040eb87a1069e2ba438c8af90e720e7c09487c90ed21ed418647ff8b4a00140718213049e0cb43a688070f4227b43ff8800900f1694137800501c6084c127832d049208043a687a1069e1ffc0ea8737073e1f243da876910022b9c57b8129061b0c341768c9c9003122499247ff8e4a1c7c1c192e28f5709249b6824e8cd7160441d88370f6a1ff42358807162d17e66af863f1ac1168e3488129219d0c3e19f833715b1095623e90588427169400280cb01c60874137859f0b6e167438f82130cd60cb418787a10d560d3c12489ef0e322be409487ff165a078c89591c3222e4d6c15682c704aa1e9c3d5879d10ae17e42d147ff8e723bd23d0c66b0b4a038c3cfd36d04911c661c192e11d110c3e10985a5000a032c071821d04de16dc0188f9d0f121ea41634213842611b42d28005018a0c3c666466b8b4a093c07145d7887a32e488b8d1c8b47341c0f58d408427169400280e304de0384895821308f3168c23c848f1625168e584847d16010f762ee83dc88f705840ac84ca861f09bc07182130009094e6b092eb20f9084e12480cb043a094c06d859f222e16749ad82010b6e1c7c15682130c7e09540188f9d0f0a1e747a381eb20a509566868d4d03d61e743c28f9d005600fc01d8d3b19be0f0c24d84f90b11084e2cf911703ce16dc18788e304aa084c6a48d691a9e18242ec81eb0f3e1e743d087e10f0a21247ce803f1a7a17442fe81f90cd635b2187c59f222e16dc6b080311f3a1e143ce830f03d6168a187d05b07f2)))) (q (q (q (ReplayFast.packedGroup 6 0x5140a38313062210141cf810f020e012c1b08e7d0f260b32076c20911e9012607680490c6e18e400288e31169095633e86bc81db0124198923f000a18e431b88b511de077465c883b106e1cd42b58149043a18dc002862f04aa2c9c34a884b01da0cbc48540ed8d2a209c097850d0a161ed43238725264a149c92391f30706196c3f380ed06c21e5c57f87b106fa0b340aa838f14a1095643987250e3e1a4419c93250d620e0c12a48ef83ba32e441d88730e6a052431b800512062bec57a868f0c5a23bc1a0932091df1c9438f93250d6223b61c186078cd21bfa198c049247e01240a480050e521cd44f881dd197220ec4398331065a0ce498189e4866318dc4f887250e3e4c941c1890313ca1a4435882558cd24872024c04904aa181c0a48005066223b42368479049245ec20848ed83ae32e446ec83b0f6a1da474588dd11d34504471c67d260d237691188ef11be0cdc9928c9d23e60ba446e433184aa488c68188e306624c7a471c1d7130e11f465c883b0f6a1cd499782c5264a262c8f982e9263d225625b81378a2e144c09b83e68c0f01240028895130e11f430348959d1618dc31c87ac912719f447147ad8e3e1ca435e86490cfa16d2324c3af0756144a303c25503ae1cd431b8639000a1c7c3948d03253604a419686bd265e4c7c087931d0cfe1196162889484ab05240d7c209069e091a024c1d70e6a241442b846524460124236864308fa261c58b8af1018a4bfc072887710f2077c41f876d0f9e291c8bb814502d6420a024c465120a488c42b81d70e6a15ac0a4821d0c6e18e4002862f19724cbc41d88370f6a06bc9858b2715f623a416293250d2a47cc32380490c92212c07483610f5a1d4a0d7c46503ae32e441d8873120a488c39a8857230a052410e86370c720014317825501963a2c0248753264a42e40d78cc70d8e4bfa0d7c1d711be2bc457a81af0b6909560eb8cb9107621cc413873510ae340c12a8cc70d224e0c97f83db244a47fc28685ed1d56192c3a4879688cb0524482846510ae181c321847d162e2d944764857869649e2303c1d70c5e052410e89050a12095439a860715f64c94094932f1033242c324c10307060e147ee810f15fe077c0aa819b0aca2c7a303c62f02920874482850904aa119439a8f49116e0e0c74580c50e4a1cac46f884910ae077c90b921504ca037405290b684ab4c2c681833b04a911964828354876b0ed497f425583ae1cd42b5930b130e340c348825508fa04a465c8cc7265e20ec41b81e90f32012c01788730ffa212c40c846500d24bfc35886490c0e224c3a985ed0bd62112482c1491207082412448f99496201c57141af8c8e47fc0d748f582720cac86c866b83e60ebc33285b48093075c9119185265e00bc0348049009a012c33548ed8e5e11f44f4888515e122de5b28cc6916b22d445b85b491d3240c48285b491cf239c47485b491d723d447c85b491a723ac47685b48fdb060c05a476b984219122d1c65b0d7d101619c92fe829300140a48e831d161c7c39488d3120227bc58a8a9b2282019c0ea83470b463ce4592812b028e1dac3f68405228a2c72202c3cd08de0ecc20245a393de2a6c1a381d500ce2c5459891750e6633a45928d6d0b462be26b6c3ed1d1624046b6914091a70b0c002863902920fb44698f171e720f8c9a18637000a410431f862d20853ce638f87290d7a1b1432c90d906a13c5e39b800511a64cec0a4930f22ea0d2c78b900f096e3f0c86c83589e2f4cec987834b029245d4002863907da2a4c79c83591e2e0f8c8cf4f3987da0f041d98fa69e2f052400288d31d060fb46b6c7290272146431b86390e523c5c1f3883d0656005c1688268951b4d5c58545278d2a04bc3928729104e1ed488741499d061c7c0a48527227e2c2a293ce8302921c7c89f93568293052429389ef165a2a3457c87291d060014745890122822a6c6b68b310e3e45126b6c739068e075c392871f1ada1f2441d911322ee0e0c29e86810e012a364f78a9b000a3a0c745890122822c5484c8b2502562a3433f8ae908e21ce41a381d7230a464c997823315fb0c0c78945278292001429382c30e3e1ca454c8a9111a611f457e867f06a21b0257ed1ef1539149e16185268eaf0bc47584527a67605242678e830196001454c8a9111a61cdc23e864721322a542938a9d0cfe3ce2293c1d506963d240d7ce55107621cc095868f2276489499786b50eae16ec181874882933a0c7458005035e149c48089ef162a2c745969141068e052457c847115f934c60eb810d230e459257ec1290e72075c9008ae882932cb439c8b1d03ae03143928d3102922ba4592937701c9149e16181ae82931cac3948139038e052486c84a70cca12f41958b2b227a14fc41b90fd105e0e0c29392a30d922bf2698c1b503be293c8b9854d15fa43f41688d30a43b18b437f41af8c5e2a6c4e98a9915222a4c39b81d508fa32e441b87fd24564cdc91483cb08d606bc90e522b95362a4423e81d50e6e04a490e522983aa449c54a812b243b2a24900c33f265147fe09583db244a136c99751ef93a60d2c54593831511467e1f68a9d268645d4820518f8a2623ba807ca95201e1a3c41188710d6945d62f885f7153545be1f5840ea28b19fc35e4e8b83e207bc41e48d591aa3a2a89dc1d71caa20ec41387690d1e) (ReplayFast.packedGroup 6 0x2cc40a38b250256075c39880c508ca3cec574846d079e4bb4527414783ae2cc439880c511fa24048a08b1521322be4094833b0d22051c5858477230a1db46634147867604a425b81d70e620874317872921f6145c0db80e508da101c99781a5020619a4282405f82920874024813701960b1c3d3800511fa24048a08b150c5e1ca412a8777164a168c4f78b1d0e9a2c2c1e681e3018a23fc47d812b03aa1e4c57c83370d2a0f44414882d10061dbc0a38c9d00be041c07280bd08da11aa3c9c209069e0c9432d924c8b4727bc5968739163a1ddc59281dd018a23f448091410e3e1ca409585a315f20cdc6988a4f03be039423688dd0b011dde31b863911fa1eb212ac04913de0124598814912062be43bb81d504a91dde3998b3084ab1a4409480490696095458e476d8d8e4c1212ac2c915d104de0248005026e27bc12a8b2d11fa24043a7c6370d6b18b4293425591fa24048a0871f0e52451412a46b38cfe4c1a12acd67131e074c5988255164a11960958e55107621cc3b48ae91e763d240a283030c75095658a8d67131e02ec31781d31662395441b87fd08d60f2c47e890122821ca487d41378092263c58e8255009204dc0028464826f01244f780491662074c1a58137164a04ac34786b2826f01241a581d3162a02ec00288fd120245040a4821d0c7218bc394850904262be409b84750d6904de1098af90252074c58a80bb0ae20fb48f081370eca12f48e7874f1656053452746b582521a448e78a4f021a05143b287b30ffa11ac3cc83128d672ba439982c884ab0124002814904aa119647e890111d109565968b1d11fa24048a089ef162a359c4c780bb0c5e2cc40ed87310b0220dc3fe846b107621cc3948255164a4c8c8ff425596621cc46b3898f043a14241098af91b4e331c03187988093012412a84650e3e0d860f1888284ab0d8402486370c72001438f846503c61d3412a858907821ad41f186b30aaa10ac3b689e920d627aa395c015004602d2359c04908ca09543a689e684ab0124232874d03c63a2c06283610c6e18e4002871f0e5216241e091cf0aaa10ac35a83e30e561db412a86b28edb2c64588877716411cae31b842b16022c0c5228b07021a105c0908e5a8d6b1c7c3a68e8b0c721ca43249141026e196435e46b38c6e18e447388d30b6a0f3400a88c50c9e04341d98e488c9f1cac8ac4623867e0f3a23cce710c7e39ba232c361000a18e431b88e308c90d86024836103c611e438f888288f301241b0874d08f22c3458f80050c6e18b41e083b30c46188631f902488f3001402483610e9a11e41e089e70be2188c4f544798092473c002814900920d843a683c108f217c431086238766408a310c72f14920d2c4818af302520f3c5704479800a052402483610e9a0f049a5890308f22c0a303ce890dfd149e92e938c88f31cbc0908dab0a4e11e456e45278be20ecc728447995de2914094869103960b221e8c12f26590d861b0932a86cf3f147d184571b7d0d86024871f058a1cdc985834b06c2262c0958367263a43bc4b1931f079f07541e743678d1e04ac1a581d50e6e0b2498f4361800a18e431b84650092052439482132616340c34881290696075439b8729263e0b2498e84b70a2e06dc43742c9821e19b472b4213841204e486c8665065501260a480050092084c32789ed06ce1cdc31c863711d60fb41b08b230256075458981af15ee0cdc34a932d105a1ee43e7876f23e60e7c1648c9c86c31cdc31c872906c2225457b8129066e2c6c0ea80c526f2293408681450ed21f241cf838f15cd0d9e4f68b2f12060d2c0ea873715ee04a41b3887710e221e43b687b30f9e3274882839f05930ba45734213842601241f684790292001416483d10a4e03141f69379138a278c19788068a4f18dc31c871f0e5222d42d189e487a30b241098e8b018a01241f68479029218dc31c80050e52075c65c883b0ed2209c1e881290c0e0cdc64e93790c4236ac47c867f0a4d188606293790c721ca444a8daa8c0f239c2da91b5075e0eac8c743d19d1603141f683d12282181c9bc830f10924c92303c71f0e52168e104834f0b460c921e8c1af11bd0b2639a804907da11e40a481dd197220ec43982c907a20d9c4f843d192062792164c04907da11e40ee8cb9107621cc1098735120a215c164932502524cbc40c83678be21012164c1dd197220ec43987250e3e18bc42b8afb100217c468e83830d66187c3034213a6560b1402483ed08f2077465c87290c72052425180050c6e119441b87bb0ffa084c1648d03130e1cd419b812926e64cbc98f8383058a1c9438f810f071e4c7444989628593261c1f68209069e0d8419291eb07c6262c164865b05a209441e6915b207a260c98f8fab035a0bdc1b3436184120d3c660421380920fb4251847903464c2a024c00500920d8410943cf82160e3c63243618c7218dc47188ea842701244f68049162611cc002814900921cdc1b08b2f16460d2c0ea86390c6e23ac32382c5162623cc47b821d0c5e18b4109863f12060d547e242138d1e04ac10990d10d6a1884311887710561db42868145079e0f4401788470eaa01a21bec209065620f4168878086c3012439480050c7218dc0a480ed165e0d2c316835506633f1431f8fc2859b1a44094834b03aa20ec41b88430ed21ed4439884b0f9e)) (q (ReplayFast.packedGroup 6 0xd5246ec733073d234e7be82e71e0d23467698f5d05de3fc2462c68b0df922ee7f7863f1fd922de18a8248916b386c1788eb49167196c16c47978f2e29fa458c2ef1c5d22962398a74913b17646b84895805a00bc6be486188f20bb44304893809a22360188852910300c43ef81f687eb2204446840107ea3512446cd5f07ee4102440cd53206e0fe48314641a6fa190c320907c90f7153c2a08a8290f34d3c576864507e6409c1778f6890e33fe47e783ff1a5921867c1863f1f0920fe6a9901507fe418a3fdc1411cbd1fb68a8849a8f4f177c1f140c3836e4c6a02dc0c3026a016a00dc01b002e003410790b500b51e5e6aa811114391e0e7788cf507f23c3a3a8c1b70f4d1d3e0ea81cf03ba27321e7c12b079d1d261a5834113e91ad60f882a28c9f411c80a843b20c105e61c78801168205e20b7c1cf071e20045a0816e8c8f191c52f8389167d191e1c7838514d9181e309842e80ff020403f81c68bdf014c1f3452781021fb225dd339105911de0bd80b487a3273408889fe86fb06d48f142c98c26445a15fc3ff1985084e0df838082eb0d2c2a790fc8293153471c41378a9e45aa076c049000a0afc076888d117622e45138a230572277c02f85271436240c5038691067204dc8e789ce826f1ccc1c881cf073e1f2443986b10cda2802076c0050e4a1c7c394888d04263a2c09b805f02ea03b4293855f128e1d2438181d50e660d2c774882c81db05d40028213026e017c745888d0c6e01241e080ed11022e9c5c59141076605242b1875b0cb242cc5cf8bb1085635220a4cb8b174e0314543864f0d6903b64468175000a084c09b805f1d1618dc31c80490e521ccc1a582c906fa03b448191cf069605245328e010c0d05261a58733029103b65bf80ed071a2d52076cb8f0c8e0d2c39981d5073e1f24413887310c22e840768b690d2204a43c1888325fe1ac460a85ef0cf21b1c3a8886c86fb450449d814911a2158c345875a85930ae45648149239e28ea0a4c391021a15440a4417584261fec09bc213111a0afc024800505722b4c5d9834b0e660754745894522820b2492e813707060e7c3e6877900be0f443ad8a850a7a156404d8175029a2eb2164c73303aa18dc31c8729174a0b245b680ed175611dc5b042c986961ccc0ea869102520b245b04213911a01249ce82bf0f2e01244498879000a1d3c0248e83000a224c43c91410576075439989b500be084c25d89ba84271ca48e7821312d6345c086855101360df23cbc2bb137d1d26496893910c2192449f44bba71611de095868f068a0b221bec1cb0e4a1c7c19d81290f6223b48d642cd821a2a9215fc049059a0afc15e8a26857f0b3415f8049111a283450a847710f50b3602482cd241e223497a84bb1a760df225dd1bd065a0df6686890a859b0afc024800506fa223444a821d0e920b3424183b588e22df2166c34b1d16031431784bb059a191c8a042cd81960ed42bc82cc876b2d9c19d83b48e93240c44a42cd859a4de466442cd83ae395441d88730e6215ac348938320b2331c97f86b100ba39f42f78797059a1d221dac3b516cd12ee2bc8f4907224de4468437d857e15e4024909309464e240d1938b068a343215fc63700921ca415f8871018a223441f8a270e620ae44ef889d06fa03940708a07036a077c0488339139e0e4488d90fd144214f42a684bb14352276236887b94020d04686483f911a21c406282bf0c6e0124394887b25ea22745b78d3b0252242c39c838d21061f3441f88a501ca077c1e78a86914b075c2368580913b075c1be890b08da0cfc1c69192876b075c72a883b10e61cc40949237076a416244cd231245d21ee4468871057e18dc0248729112a2264236837d10f522662bc890325fa0d543c98d0e912b223402491bb06b608f45628aa9071a4da21bec0c501ca03840db837c90e30124446939d111a01246a0804927160d14438488d857a0122441c1290d224e02438c049271615e49c88d0c834b15340d242bf90e20afc446888312060014745914100920af448b88bb127211c43c9488d800a0afc745914111020122441c79f10e1220615e89468eef39543479132857f01240028881112645044418777111a0afc48b833b1175223644e833b11191dde3bb80489107251c15f88b28eef220c48b88b1117624e43bb890891070afc44e88a5111a220c44c4893857a0aec457488388fa4e0a440c72910ee450443cc2bd057622c243bc1f103de07cc9054871800a3a0c745914110970eac1d4840e90930d3c360482980360f9a40cc0f324e520060e7838f073d1f9e36d85668f73042c48547b382160e3c0a441478ae243fc36481468293072c0a4839e8cd32b7c20b8ae48c0f075439987250e3e04a43d88c9d0cd2181a0a4c7c90f9a1da43bc81488f6304a43488e568f5b1eb451f838915b51eb61c7838514851e9e0e180e48f330e3c4bf47938e6222da25bc4b70a2d1dde23f93828edf048471b476d837a049a35ac10d07663932327c1e30c9e010466645a382960e2c8984465824239021e8c7250e3e159434086fc84ab07bc0f98324826f1c9438f8136834b072c8c5883b10721da43b98149a70a05120a3c831110104de37f805f8c1618b2024c0050292087402488fd1202450409b80cb058e1e9c85c805f0d6623f44808637028e1ad4596414793de) (ReplayFast.packedGroup 6 0xa142ad8809101a216c42a917f0b2a189a2adc5710ad6125c22684370196327c63c8085221649fc057855b1922155c0c88ba509b62fda5eec5cf194d2f562288bde906b303c5ef85710ad6190c87c80d51e09202e2b8856b0c8608d41408497101607e2407c26b016513be62d84ef088e327a2ffc305181113be6078ca319563d142d0859f0b6e00fc2e987d9089610cc27785ff06020c147a687d5853a30fc93f8c448bff13bc13584330b6e00fc3ec85a10b3e2ecc2718bdf1efa3e42277c433007e16dc2b8856b0df613bc0658643046a125c4078809101a1e3c3ea8855106a0edc33685fe89df16dc01f87d90b4213bc5ec8c750166388c2ae8565099513be2db803f0fb216842cf8fa117ba2f54295830109de0efc5e68bd304ea138c5d94fa1a4fe442c85980b29e9b2f747a68bcc9f232fc493f8bf49e9b3d345ec4f8d89ba327a277c4ef22bd3df626784dd193e32449678c789e9b13bc96747d989ae0edc3ec8f498ada15bc32584ac9e8b316c1fd8ca29e7b112465343d58ae215bc1ea4f398fb23cde2b6856f01d612ba78bc04d07ad3c1624b880b90161e22774c5cb25a1214e01880b5015e09ac065885296bf1e144288cbb0c4a4aca286ccb916be1432768c7350afd3ad624a84811695341e0ee8d069d571a7439643138d1a1ca4189820105693a5602c8e949c4700449664e0b9c160c141778e229d533aa44bf809b12c93aa604b8099147d36d66cb82ef1b693a562f383e686e70dcc9044e0b9c160bc47544e8d8cc60b5a744c5c924cd39f614b80b28cbb198432e872c9cd30a749844e598b9e0f1272bc7a3218a395606382b29ca313ac8d2477585961dd2727c6570caa1cb2724c6d1070138e608c811b22f138be086814521da142a6f4c6990d2e16d2480c6291201377e2af85849b7b1a6c35e44618d9e1b2c391874b0d0a1a0c23083df223136ae342874a9b131cec37e4d6f9ade0bc46c44da78cfa1d2a6d1c69b0a313686261853a8f4f183c21843e387c61e9c6c6c5e30e5923162cf85ad1189361e6bb87a7056935b639f8588918b1b344624c5392fa0b1456b475f8a0e314c280405380a60f920fec03b03fa1d7c0894d67a63e2ba26aac659098935266a482c505762c726a7d389130a0b145854d49936a0af44c448298b5620a2470c8e111ca00a22f7c5a90bdd350602283c29a77185c2154d2f8d0a34a62b287049a3f1c6c39186bc9a3b1c8c36f874a821304246524d178e7e1632687c5cb09b203ac936422396aa0b144cc41f783ce088c025928703ed340e026863f0b7209042ec83f92575340683f83f920892ac655883891461147e2e4851e967f170494e4b1183222cfa34fc73d162112de34f84b699ff0cec6a74ceb8d3e43ea604c031181133a62e292a0900b49f44024ce58e7e44fa664c6cf1cb133063538cc08a3704cc28d4cc7872e4832290c56d0a411dfe2b8877e97574444663844908a210dc6e84a91875a2a443034aefa04237d421f90508b17078c2c5427f84f22bba13ec27f175637c413b8f0484f309f413c4cc7998e10e42259012998f376c2198de8952300848a0427d852609f41478d8684f32a446c682791b412a461488a90993b2afc2448abc98cb4054610c4551bd5120e242848308de2e6a60ac1bd0a6d2f0621d8dde974715242a78ba28afb15f454d4b6d96da09d41468da296cb2d946c64bb3807e4a02212d345091210925d8c34914492eae7a2827f84fe09e48d3427f9b2609fc74d4ba18b7e0fe402687de973f274c1a58a9c83a304a40a4c1d1021a0522548c27f05263a4a2bec57d15212e2e22884371bc52dbe7dc8d2108023f0a5b6ce9504f6363a5b2cecd087e3b42575d17d0f45090e2e7805e845b013c86d422ba366172c01f8aea844f171c78d4221844e088467c8ce5045a33aa110c22b04720884680422b96ca3492113c227048608ac11b8e8c96cb089467f47db845e1f6a57dc22315f519e63268678967f01042779180964f00449694b21956e0e2451d4abb957e11cc55d4b1994720e2455a4b179f42347c1ff8fba9623157c2c54aff95fe34bc69483fb1a552bfe57f840107fe3f3257fcfd307fa3fb257dc04b0fbd2bd62dc85c320452bc62e285b91e1d1f7e01887df03f923ee33288fa90af215c9a489f08f630cec3d84aef9b9a3cdc13b8eda898f03e42634a83a11e2e2253fce6909ae393a536c10d178129967fe86af1ff1037e0db81c301bd297e52f8447086a3f2a52fcfe308663f42521c25d01420a8a513c25b072a0a82510c0c5237d285607a86668f7f1bd42c44775871643cc3df877490c70e6488a463b8e62218c31d49e98c2610aa43ec5590df904de0ed813681fb44e407e887d08b211548094137812e04da4e6cdbd01a2347a4dfc1f1053d26ee0db85889317157c38049879f1a3e6c21e8f9082f3042c0bc4983849e0c64124495f88ea2e6a4a3c3cb244d251617f8e64927f157c381493b9f7224e679e9066922f076c72a49098a96139a482ce331e9a0bb475c49018c5616d23bbc7310eed23fe961874491f703fc26548f98aaa1bf247bc8f7067e0d044af48f792160d2c4a743dd809e0f7247ad01520ca10f482348f381ea13fa477c013004202ba3fdcd530ff63ee2476c643252d23ae006928291d34b0c16d48e79f5a3f0c1f88fa291c71bd48a848dfa1b2))) (q (q (ReplayFast.packedGroup 6 0x13403c878501261d02641cf7317ae3e02604c5ad0b420f240078bfd888a2f962178f7297af14ac2654bd585de0c041828e20979b2f3417682ff1ec92f3672382e71c6120ce10482b480f308ec03c4803a0ee18fc83c45a389fa04822bbc57723ad14a62a885a2834f1734316414f882e1b240a790ff0a5220cc0d3880308d12d3e09c86a721e20cac509c20906b5207627b87118ba20f222bfc1df033502fe05f8a2308e6284a05fc471017d13a68c584e9103a20e2294c57f169e14a21b4c71106d104de2458136971716f45b1c3ff224929d634e86c4935b16fc0fc47a18f42071a49acd9b04ea36b2149c2931b151d767058f6b05da394a113cee50b7a089a04ec03703fe1d7404e48558b7a171c83f4831a23e11442248dd4904b20945c59047088a37aa412d0651bf210e482a480b8d3a0c9a116ce71204a136483941e983d208b2404c0d11a051a1e2448b128cff1224768458f81d6136c32584b2840b010c057406d80da16442c7820504ad01b67ce806d0f0a165466846578b7e08ec65d91d325c901b60368f9c8c7b277c51d810b155115a666381552292066c02091a089df1a6c28944bf9062209224bc10f03ae0512214c6870cfe16d21fbc6390e5906760ef80a90339037e23680df07c2125c1fb865708510fde1fb8429092e1bd4641911d101110a62b8856d08da037c2c381e313590fde23680df07c31cf42aa8584823f155409340df9bbe15c42b6856b172e24d4499856f172a0fdc06f83df0fb213bc53a8497023e1a6c1f084b50cfe033c5a581bd1426042c29d85371e0a13ec40543e18ade15ac2b88b95023e1a6c6d385710ad62e3406f856f172a047c34d83f707be13bc53a8ddf126a24cc2b485b5142604340908bfb225a182c5cd863d17f9047e2b7856b0ae22e546ef849710aa047c0de868b0cb2195428b411f9bbe15c42b6856b172e24d4499856f172a0fdc06f83df0fb20f8429d811f001e215424b8b63085d0f8624b88551bbe1ada08fc5710ad621545c68ddf0ada2e5c49a89330ade2e541fb80df07be1f641f084ef14ea125c5e68659097e16d401484290a72284c08f86f5195d2f3624b85710ada15ac5cb856f172a24cc49a8ddf07ee037c1ef87d910aa0f2429b86f5179920264048be518c52f362b8856b179a2e6a42acddf0ae215b42b58b97126a24cc2b78b9507ee037c1ef87d907c2125c25a885509ee0eec29b8b9982be302242ac0df08da104a06fc56b0ae22dec7a280df1e7a125a06fc56b0ae22dec6ef856f172a15b45cb849708da12d427b909121a6037c6a891f5019d0fde2b8856b10aa0fdc5bd485588da1042277c5710ad615b45cb855d09dd20262288bd68caf49f437a8bd5194d13be32b8ddf0ae215ac49a89330ade2e542b68b9709de434c02183c921ae2e641ef87d889df125c32b90bd0ae215ac2b68b9702ae377c49a89330ade2e540cc900503be424c42a91610fb2435c2774657892e15c42b6856b172e195c0ab8ddf126a24cc2b78b9510123e847d586f7033a42840ef91612125215637b819e9013125c2b8856d0ad62e5c32b81571bbe15c42b58935126615b45cb84971f4220247d585a7222e21527d5c7d91e0a14e25ebc44917ad33ae0858b528e2f17dc38b4caf821a202a5e6cceb194d195e32b86592011202e24b8bfd08a211245e6927d17d913be277880b195d05e619f817897cb112c5f24fa19f423eaa7ddc979091a2b4a7d5cc5f089232ba7d0c447089a318a79ec5d107813c161d685cd1e09377e24b85d118b6125c2e68f3c99d7112431e8c60990733ac641843318c533ae21b844918a130260ad802897c73d3464f4721801e1c825ccc4b519d6487c28a87230d4606f485b85b5085214ea1fbcc6b07ee2f0a5a0cb41073d2cfe39e8dde935b26b41628b98892f125c6514867896a156465e485598a2111c63e4809886610d462f47d98da61b5c2da471780ce1c5a3eac045078d1c5e1a687168e4f171c3ec47178e2e06a40d8870f219d156e007872689df113422883c900862f8a24bc7d50892316c2ad8c0910aa1f5431e84ef195615c42b58437192231e48c68bf709b63d2440988111012219c24b8b3f08a2032c6238bdf032a3df60218085015d30263ea844909de316c2268451193e2f7c275908a97670f545de47d58faa329c5d98c0923d22f7a604ccab09de3df48c684eb099e2fdc6488f49103630245e14f918e7e16127becc9f17be10d49558c7897671f542778bb3231a113c64f4bb38faa32ac2278f7d099e2f0c64f8c0f17ee13ac2ff8bb319213df63ea8ca709de0f2421c800f0f4631e27a6c4e117ed3c1630785b498973d2440d8c09981e1e3c2ff4bb3a5123d22405c44f17c91f5642a8c5b194e32ac2dd8f05086631e4225844717be02146048bb309c616ec2198c79010a30243078c9f24fe1f547c88c0d0082064418080af0196202a5d9c29d04d63d346098bb318953d36307826b24fe1f546068bb386022eca604c5bb0ae215ac26b87d91e9200ac01f803d1026304c5f388090322190c60480ae9e0b13bc2198c458c5a183c63c4c3f8ae215b403e8609084d3026065849697bb169c31644ef89de2154651485b8e7a161242ac4011785156e2268c9e89df13bc655855b194520d639f8dbc8ab716dc2cf88350ab62f72406c3d518d5156e31e8043181e) (ReplayFast.packedGroup 6 0x233449e89310d92105c88947cb8e3e1f2a463c4891a0d0da6367870086230da4188482383c621ba15bc637056d1c5634e8350879b0f343fe882308d61c5499648a18d0a347a2fec191010a1b52112c5db0b7e08942fe45dda17a03f20f4c5dd03d1212e1778e8890671b3c29d47dd9c4a0b1416189748d633dbc7b94373852e0dca2d8c6950b611a46392870086731a4419c86b08f7b427c6e0477f8e461c02395cdc50876371a324cc771fca3f5421d8ffe8b6312a4701414f8a8211c40a7434d83ae4cba1a1c343069a242a231c0c510650ebe7a187bc875b053420b877e875710fc7f343a9839e05340b942bb83ce1714301924103fd051e18082ff1ce50076910801d201a11146ea402795de192480684431ba9008e7a882ef1f8d007621e9158802b0eac1d487ff002a0ea41d59007075a4034425892108c6405400e89292236126a00ec84b075200541d6900d082e248200ad1491096009c00e8023002a051c47082bd1259051e8a4884b075e231c0a383890b6224620a3c14711ae08748a48023075200541d583ad057516c61d7814711ae008c00a85b1015e44422d8c6d10b62009c062825b22aa2f5415743afa292212c1d68cc9239e24a4495873903ba15048c58837105e457c87f892085773b547ed8d2d1fc2172c0268853214d051e8a4884b028e24641d782bb072a1caa1d7c84b2292051c48c83a9075a192457783af072a23921d7c6fb2149051e8a4884b028e231c1d483ad057619241d78aee8c9310ec22a8de2875f45244258147118e0ebc2b28924875f064c37c913885770ea41d7818f032a1404492904f21f1051e0118015075a059415d915b028e02ba15dc16511ae08748a4884b004e008c00a83af028e228405782bb01a223946ca8df30b961f7426784d9253e35f20a3c16506ba0e6c42591491242031446b83a9075a459c8c8883d125a3334394862f0e3e082439b8473053a192448788f5124e126c34a91510a7a051c88d8928a2cf031442582971999235e8a4884b11ae0b0c4965165846634b28afc1b31231456e6a5843f1985456622b8de2a2930eac1d487fea28b141437c8500a27b34e46a5843d1ac1413e1d683af08761344827513b8e461c6c360513987520ebc899d171204e39cc26c9074a2631afc892c7230dfd446e2aa911a97ab082416c4bcd97aa2f3288fc1b9223d37fe21e90489b6b36d46ff511f84d20aca88dc3ad075e32f2889d19d23be21a2888c25b053d443e2a0814ea20b06f40db819aa1f741bc81084d720f543e61d483af20de408426c8e6c9d630c0475850f39dde432407d8126a1db0ba451f50db9f7a3c1c1798ff0a1af1b3c6d584caa007391476d8305200543467508a8ea19f3adc1808bcc9d6f3adc70e82eb1c093ade17483031d6d429e7e7843f1b9142667b882b4a11f173418e506b8cba132a705d01520ce138c72f4a798a82153c2a58a788073382c6c880391dbd382e01b803f1ba11d76705875c9a2f078c68b43df87560f7c95789e698cb182c306872c98433084632844f1ba940f62e587dc98a73a0c0768c8292e325c46294f6f85863dba629cc53133938ae7398e1505de38aa4b8c2c3058a25c2620c2fb05e63ff218ed141188216d2186c31d0619273e70089cf022228027b9cf7313bd40de34e8f64973f08fc5cf50138c1618448c8500f8e960d6a800c2b9057a2b4a7eeced5050637227d5cff9046a3b527d0c48d08e626ba7c0c98f22ce2cb27bac607218a0ac2713c23f25ed281e50383371c4d3dce160895c9edf252c16289de9ed712e47b4c13313cd3d9639d86c49e8b19642654f2ba18a0aca782c67d0d0616d23eec03f0fba0eda776cf0f0d5e3c4a759d30d20f938c638e85169c4f0cbc5004c5385822aa24e0cc5305860b044e04e25936a0b045644b37a18a2eaa45dd00111750d5e34d86a706ad281e59b833f140d388673884e32101386670a8f0d01ea4572707c5e30d360faa6efc69d065536b629585049b3738641748eb297cb16b45f24d8b87560f7c85344c187560f7c0998517098216d26a8d0e5016930862238c2099a30aa404182a0810f319c04382b48833172c20c4ccf9dfe190c787423f847e08c47874caf8e7e1a6c3624c858e76347c37f4c83818a0ad204ac3c3012a0f024f3c69b0a2d25be308829b0f01018603089e712de019c4a649e780ca018c4e94061951e261403089e698131a9c707475d8eba3bb25f2c25f22852d7e667926e901300b44044531811210b201ac5311a75002e22b8f6908b2002c01a8e2b1a8213e47c04035888a3dcc0058e2b08b23e0485e918d09f216dc2cf85a1259e3e0c1f68035074611142ec8f7f1f0e3ac46898be50c9608ec0478b5f190a3caa01ac00b088a116401a8c09012638945fe8f6e98133dd47138bfd89f23502049d2d9078a0034007929307cd00d6049803480173ac45fe800b19a213ac267830519aa1e2c42f8f7f0b824afa5fec00b19a213dc7c34093880e3db2005c00b00220f242cf801f17f900d62288f76801711447bb80931812002c68984071f0600d47588f7f195e3db2005c1030c3e02441e08f3d0786002c7bf4c099812111422c8c8299a311647c040939812111422c8c831a2600d42288eb11eee3dfc0f38291074e03ac26d8f871e7a3e0c2038cbb01263db2657c1e7052232ec1d380eb0127)) (q (ReplayFast.packedGroup 6 0x3e22ccc10922ad15d608487068ae70424425449d8212428a1d3c1090e59071e08481c6838b04343d841c1839e0e245a0916c8377226c360412f821205ec8634109838a06ec3ef80e5093a1f7c2b98c5d19162f14608803103ce07040848ca11356306c2cc8cad192617241d3864b0aea2f84021919b100a31ec27c843717f232a40758e690cee3124614860900fa210413a8785025e21143a083d3183d15d62ba8451087232a46bd8c7a8ae7322c7488bc5182207041d885cb08160f2c60f8afb01a615cc5f047df8fbe30f245ac7870fc24aca3efc49d178a30440e080cb0fbe244c1098ca48fbf032c7488bc5182207042e58afb183e01343ef449d9d222f14608849d19491f7e11987de8ae715d42198c58893b07042b98915047616fc3ef80cb093920662d4868a8eab13e499941c18eaa30cc40c8bf901e607040848ca103261d1482b4819903232b41828c10903322d40e0c911021232840e084fb1892246c60841c18eaa04246508c11123a07045fc8c3310322f8248ec2ff1891246e17f8bf8922332b4624830118211d563aa82e7182122d608486f919411d563aa8c48908f00348f847558212328437c8c1105de32b23a9c33d067e276233cc0371d1118ee2e482ef0cf11276849849c884317c42fa8a3c86bf04ac1a6420383ae0d1431d41ed8b5a16843164109916a31ec21d8c5d116a31ec21a8109191615cc24d840718d904265e283cb123622d463d8443086a32941fc81ed0212080c1af8bdb082210721afc02f045e0fe402685730942032c1af41ed8796246c2e78ca503da2fe487384110ae612840658c1100f209ac483891083db32941fc804d123622d463d8443086a14f40178103074a313c2b98c8b17c232b425091e90b76032c2818d85048230cc03481ed0c9a03a43a98755108e10843a0491b916a31ec2208ca8916b360c45a49198b9e18b248ac04b009a307a489cc6d080e3172488cc2904da3042487c00d258922d62ba911d195211645f0458b8aaa162a458c8b5060a22c2486c3051c3d240617d890a80af015c74048fd8e6a465a478c153033115fe0aa83970afd23be76e82f11d4d2396450882091c3122440348d78156028c3e1476d896a033c2ac876c8cef020c64b4239846a16fc018804d01ae4c5c95c41158b920bec11c867724ca07e2003c5cf2201000600080070229233e95683d8896703ac25948cd9ac240941fe906488ef1b3c37f4081810211da35fc7290e3e1afa465c5530b1206dc06748c98732067a45cc04501ea13cc09145b18bbe3632027c04f0b610c7619e8806802b005418e48af802a423a456c0151e0922ae00a8900915300548fb48a7802a2f92214c01508511f6600a87d8914700545cc489f802a38e20a9c01502a5118600a8460913700546f44897802a46aa00dc0150035224600a90aa81830054060488f802a496a441c01521e921fe00a914090fb00544864877802a46da427c01522851c1e00a87069097005489641a1802a06823e5c01522311f1600a90b48f87005485b4029802a00a22dac0150b690c463e487c50f6a1eec188427184e209b48e442719d3609c46c947b3a18a10b44f48e548d9335bc6ce46b585060a146ed462f8c9a212a2d7c1f303de377a2d5c383219d1696367887c807f00fc77443638e660d8a2a1c15b1b41148e34b8da686e7020c1b94093880e024a290c0df17e512fe06f8c548953037c647448181be323223fc0df184911ae06f8c0a882b037c639440581be321a1e7c0df19110eb600a803922f10cce199888286cb120c541436386960f3a0bcc1d502f10c2e19f87b286130fe4291421f8aa22e8a109c23b174107de399840483b70d149c141438e7a4742097c03103ed01b606f8c42807307bc0f8883d00da00e4250406d861601b4745821e80db0c2c03681f303de07c474591d5055e1ca43178725115e02e40df81c310ee0e0439a812f057a2242097c1dd113e226c2b5812f03b607741cc8897111e0cbc165814b1a0e050c2a685431152229c06788aa83b707cc0f781f11eba3cc41848f22825f227c45181f107060eb44df82a12556332488788aa80db0c2c10982c506ba1ce40f88937025e0e0c1c4806d119e26fc15091d5255618bc664910f128104be05d81db03de07c48ea82af0e5218bc39281bf038621dc48a812f066e22e2097c7392106341c3e6853d0f8611ac23483cb082a146429c893d12821a54097852084270b140f981ef03e2475415787250426247a185c03912863a2c16288ac86130d8c1b283090616213a23ece490735087e10f88af08fe24da10fc03908fa087c456447d807212542408932875b227c1c4888e843f11f44514071899a140a036c8fd070e247a027c4bf10fd00e60f881ef055e47540dc871f0b12157c0f781f123aa1c7c15781b90b12155400985a507923a2c0f781f123aa1c7c15781b90b662a443e5858911de0094265804f1d8e1ad45d5803911e1013e2d285af03e218b437d829e807315b400985a507923a2c0f781f123aa1c7c39282af037e06e42d98a9103e60e043e585890a7a23bc3948877038602e431785ab08da145c89186c9075a12a401c84171222228c48d88c9025e07340a590d510fd00e60f781f10072378479f8ef71e4e40c41388071043e013c03643ad9196229c489892f039a04bc1d646c9923a) (q (ReplayFast.packedGroup 6 0x9b69a7826d1a1523b61f683a70d3635dc3ff4087810e0ac215ec2bd171109c684984a304e122be7728e1509be3c32141c26b050622bc43e8d4e915f0a0c2e7824904160834058826b10fa1eac37886fb0dee21ac98380390ae60acc70781b90b121284208486b80721844419c2ad17c91d3e244899a850709ac1418d4f0492082c104824f06aa02c42078e0f0dee1d2a288c3710735022e1b8808b18cd0a0e288824f0492082410680390162404c37d874f06aa22b498382828ef30af46868b8885071e9405880c5256e09ac1cd919106da1de41418dfb05de36ca3d2c2bd168d1de67868d9508aa3b923a7c0b104d6404c124820b0412093c31680050dca1bc41d38779081d144613585110b9e21f45ea451184d6433413587a51a9e0314124820b041a00e405890e5232222bc1b9896f06e21d3c37d80db0bc61bc40aa81ed164e071c1d38507182244cc28891528e9f09ac3d28d4f04920314048875122564bbc3a782bd01c91f364768d048f4b02c43d287cd04d62f6a3d2c2490416082412780b104d600143d287cd9cd2104c378939f1af11e96207919106e61bc41d387799c1e0d52143c2871a591c6643581168ca31b2c2da42bf9bee0afc6ea45b794ca3e5220cc08d0f450c36862801c852b45ec20742899066159a143c1411c810a0652f84191f9909ce39d86fe816302c460541c98e7205e2072c2011d422e245cc8a0d14e60824127873916ce0cb41cf81290f921f3469887b50ef22dfc92383130ca22e0c0678b86816302c413581c904e6127c0724251837e06e40cd41c9850e0394058841d050209ac866849f019603148099191010207243168e0919da3b3476c85b70b9a090476e84e316c6013474a8ece83930a1c13590cd21ca0394058841d050200e48c880db12de05540e48e95269d07260588be081cb02c4143841d0c3e0244140826b219a0a246768ed31db22bfc06b82410c8626a455f80c5232244ac072824f04a22e240e4832d052a1ce43d2839e851302c4143841d050209ac14480b31556353c8488718851309ac14390cd21ca4bc405280b1083a0a049b58ccf1731063687292f0830706340c181c681630a0476a8a13016209ac13982491d0509ce0629013122502c6143828104d602c406580c5061a010c43e8a1319da3b6c1398e93010602d40ef80e50102101c1448ed91d9e29fe0178d0294270a0457d487da0262462186c30d1425020606d8080861b0a0457d82811daa0a1c05880c504d64334159896f202618b42e690e503da0a0401c841301b6055405a8b27057a010443e830d05b121f675b8d0882ab03140528155198e19dc43e891d0f8629fa605c28115f63b52144c2811c360a2470440b184d60a1c7978287007209ac20980430162439400280ed0d6721fc35983c897e727647084be1857a2e625d1c69d0e952e661c88a72915f1f7c4574a1385023b52040c0410bc6020448e437594260d52140c28505020dd47fd441994be2fca1bacb990c2209ac5f080c512261064143841d173225bc5f080c50c220a041358ba301b618b48b2859d0b9a302c105824f0bc63f3c14083750e0334b41ff8ff886eb1b4413581ed05020dd439e87010abe479c608c2bd16fd2e8e20c8287173225bc5f080c5050209ac5d1837d01ca093c70b81df03da2c9c9734ba3883a2bfc750441997c203145cc861104d61064489d0bb056910665cc83ed17c20314308828104d60a1c4b78ba30e9a082c1278c1101b618b42f181ed0b9a173c7e78375843a10641ba81c701ee4b9a20cce17198e2f340b08419099e11ec2b389131fe9304610680c5007207b4493841297472e64143896f17c20314308828104d62e8c06d862d22ca16742e68c0b981606f4790830d1c2d302e041826b0cee071c05a837500822f345fcc2bd15512e8e04180c50c2203940ef9165174618b405a85cf00823f4c7e68e3d0c8618f24d5c9ab1fe12fce7f5843b1fbd2f9644d85728d831cec36047df8dd21f7a5f0c26b050e2e644b78e8303da02cc7118cc7049e4b9c124491389c6244a5edd0130c592f565ea805f21c92f5602180b0978b010c9604bab8fbe16d25ccc28117312e8e1d8841297430bf476e4b9984da3cca5a0c07f01612bee1448f10850f0a1c7ee4aef81e600a2548ca9115de253c088894895df043408789649523255c4cc810b12d12a0e3e586fc8a6b1f6429a4a7f81ee04ea4ecc2f905fa3c1a024c049056926fe07b81c693570c1471f4943860a3ff24a0c66305b124f630b8430926f38ac498c305125f0bb47c3492d9cbe3bfc1768f76925713c479e472d8e5a486a494c34f23d523be5e688ef1c110696087833f0e720e3c0d2415d84ca05748e582b2924f173c00a4925846608d46b549218e7a465248fc50f0a5a14bc1d380571ee1247602a8051038d199607f866525cd246e1ff823b08311a1e2398686922b13ec93949139226245473584dd1c95245626884d31ca5244e53f8e788c1310bc21686170a6d178e06d86088213178c1f340578212015a2d8c1090b6124460848e8c91070424632484b821241aa186c10906191e8608487a087ef04241fb44c78212131a402c109196101fe084807e8cbb042432e47df8212393a1f1c10907c51ec60848eaa8e5b042469946638212198a383c109242519de08492168c13042444140f98212) (ReplayFast.packedGroup 6 0x43248a24c8d86820cfc50e4a0f867e283a3ebc7d70c4d322e21e8fb4991305e45534abd954628c44038abc967b346c22b8d2694d711147da484d94d621341c78b3c94d721345354c8782b221da63dcd371c823b541768f5e984330846fa90610896408223bc70508ee159a63bc7c30a2d31ce83b8f0d207e01e46ae4c1f84663c52178cc1f226e0bc2636cf3b2591310e1a5905a984b310c61245778aee0e9a632ccc91651317644d8daa98b319640804c5591361d2a629c89b06121b741d3408d811a10b2627c09f014a00a2624c241046a33d24f2c347066a2792621ca45071e2b7261ec7250e05149e0218526986700341f54c2993a60cdc5454c25a64a2c2215dc3a50575307e80b91371bad09ee6cb827b1d3d306e14682751b5130462a0854f146d302e264913294ab3e3c68c8eb904263e621c3c3870722295238ac37f02b225041bd444f9e6a372c13b8ed6886710cc6f344478e2a1af221ac44f086a111c6e84c098a9e152c5194acf959e152451c4349867a0d2448548ed826623b2261c4c3024d2fe601c88ad0dfd2c5e58b8bf908020ff47d34bf99a360fec6924935893a03e4282427f84fe24d413d828d1d4507a61d181e897e718641d34be5851a370a147c28f052236da5f0cc091d2a449a5eac9d5068227825e2cd6120fa3c44109904297331a6c09d4b8994ae153c5a24b8393060d525b1c6a706a927665f989d905f6399257dc6a1064d2aae1b682d70b5a1e02532c6a1065523b625c85148a371f141a844c1a3f2130428d487995da1d7432288792699203e1b690e10c1218721b8c8830c5905060a08d0e86b310ec82a4321855a0912184c89b0d790bc62198de4857b1bec8a8426d8cba454a0b1ce01139e286a03fc0e300fe058a10dc6e70d9e34ec07e41559c1e1d2a076c60901f90396373880e81c7036c06c81c680571a841d340058056038c01c826b1d06464400280e501d902c615882b300a224da045cecb1d4a0bc4703402b81c609ac74180c500564adc041826b01c63a0c01580a50072077c06280b10302071c3e2808b02aa022c13580e31d0600ac05280830072077c06280b10302071c3e28373123a1cec49b415584d6038c74180c5056a0d4494d408b84d6038c741802b0106029401c81df018a02c40c081c70f8a314c79085a7072e09a2015c02b01164292015c26b007202c40418373164e02d490d802b0086010410d826d02aa1032136c26b164e486c04180b50056010c020821b01620dcc0718e83018a03b4629826d01b629941cd836d06e2071c19083a70dda1d5a15ccd61204a0ffc83e426d84d6038c04180b500860ae462984131d29086e0588373010609ac0718e83018a23b406d821b0e7624dc15a83510579086e13580e31d060314065808b0162314c1ac88752162086c49b823d04da169c376826906da0dc40e38a65027619146ab8509061123b613580e31d06031415c90b108264262206c73b0f610af631c88ec85730fbc2068ea0811702c413580e31d060314045839b12de4ada045c26b01c63a0c0628907000a0ad405886e50de20e9c06585cf0b3a29940f686f70df6022c1b6839705721aac34e8351216224dc11e80472436211c6ab875d210e191443c8aed00d2453c8a342b9857209ac0718e83018a0ad41d380cb14ca0af419081c703c6400455580db257a026c2a78db495574004532826b1d0602c41c18aab01c22c9c3a24aab8eba1fe4223848913be4d0487e42bda16224dc354921b108e14246ab9087057a1912532c2b917f124de2cc821a8aef15dc35185b48eaf38ac49b87571e25297e6ab875d07f61fe2489c4e31bf523b601c80ed0c6e22b435f42d385a60e0436c85b4919b370c6dd84411b8121ae07c9152901f1bcc1d346a589c6138481046a18d4a1a842da4271891209c23bcc0390c7218dc21493068d671cec01c86b907ee22b2142c617074d09c624589b081c709c4852824901c609c413587ab101e1acc6a78779178a09ac6a780b1032a492c25282848d6702c407187ab101e065492584a101c61eac4358043007209ac97890e5000a1aca435c0b1101e06549259252850b4dac14288cc8517497c361426d9f5e0a1475e40e3849209c4071877907da082c12780b104d609b43d590a5055a031401c804301060dcc014818d0516077c0c78195078603e4281477987da3a54673428b808648d2136c0e307da0924105824f04e202c413689130ffe35dc14583730f56063435ac69b0e950a2e6cc8cb507fe1ad41458eea8bc7388481242bd86122bb2071c0e304d60a0e076803902ab0014072c52310fd038e13890a501c602c48c88373049e0924105820906aa063401c90e5008600a48c880c501ca036c2f180f902a9039613580e4831b1ae435d83a682ab02c41358043016a065401c85030792167c0aa878081cb010c0c640e3816246441248209049e09c413580e306aa0dcc01c873f074e454435c81950ba60e6c133889a81c709241058209049e09c4058919106e60244196835505061e94071846d0ef1038e07182bd03ae03143a892ef0c820392141c40f1c1e1cec1d342718492082c106828307da02c413587ab11da173c20e886b10fa09c402f873f056606e437d858891db02c448988ec84db0fb474a826c942733d478783ff1dc923b637286f111d9244e1f682ad1ee2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd2c4fb4aa1830a2d023ecc90b15ce2b643c989e28ca72a841c48a2a8a771f6429d41e98ca607a26d3c7cb0dfd287650e834113f109b6008826c9a7743a46df4bf3849a0182024c00500912e7e0028c6c907f1a6441f4a0f938a0cdc5204285850a442a3a4c749141e242a489c9131af91b560c886d4944b2fcc3c049d7973e0cfc512450b93ae142c22a84571f91142e6e184531b8104b6096850a99171b441cd4c41a13637147ea84591fa12e7e485834b13fd28961a08a2493cb2e7c4f2845319152f9608c817b00ae00a25cfcfa91f9210ec7db4a9582861d7a53ac6810d1216d244bc0ab0146225a4f2cfa508823e7a4ebcfa91f4a11646dc47d78cba13122e1c5c30fae0eda19ac33513ad07660ec8f9c8407173c8734061973e080c39f86c314ea2f9454a800513ca01846f79150973f08f40028be5173e379a54acc410406001454a873f14ea44d436289e50d360f8c4738a8c952b00145cf8a949883080c62084129a7312d42878dc697cb080c5f28c4189323a0a5f2c20322563a0a586c5cf1bd1275e4eb926292e725cc1628abe867b0cf47a74a9d9882378254acd211f863e8c1ff8b0c939b42a44e646a18d420ca241fc69b07d10ff641f83fd1abe0fec69c43fd88020ff48114a8f887a41424f8ccf507f23bc2484c043078d19ee00883c48ceb1a841924293923a313a147c28f1b4e2f94764428f9b4e0a3c14945f3893a42222bec67b0b2619d2112c3011f25080e1128005173e080c4e989f113de17cc7e14203844a00145cf820324762a6a101c225000a2e7c54783ed1a423b0c7e1923b19762a745448a990f0a430c1018a9524de3eb42be8fb903b64dc42038a8b10763e8c86c881f207a129c336810f1211080e397812b09120d341828202844b2a3c1f686ab253644d40028d3b1f8634847618cbb0cae1e1c7d687e1044a3c7c20690b093e70bcc72049d7867e275a170c2e105f63e1a19ecfbd05de3b0219ac33d068e0cd44f94a8f800a37947018a991a762a2429e8ec3151e3f1c18090fc951f07ec6908a8f1f860ffc6f48fa29c07001469d923a9bdf17446f4c4f7078137966f28005173e48ec6f345e5a1b242c428985150bca3c826f2cde51bd2001491d8a8e9bd33794355800503f63f046908ec31f862dbc1ff86571f463eb404990d31f66110c6df4de7953a2a3c8ba8fc29bcb001469d4c4198823b5417b8f129bc33b0c7ca83011f8d36b64df82da9a7736b419e8d3a9b4f36dc75c82911f3501860308d209a6f03a40758f7e97833c4473882ed1f0926ae7ae82ed1c7d2516180894492bf26ac7694435891a257a178c2f1086a2f046d3446188c20e9a10fc21f14f52e362398b8c9a673c2470a84db1e2509fe2448473169509e613c827e91df40741778f668bbf34dc2ef8a868b5718a4699444b8b5623ba219c44b0865377e6868ed899db1ba436e802a978311545e041bd837a33b2169c283190505660ac82d28317062c0c081c6962b11c458a4ddb85de3d5253ac73f14e9375e1ad83510e7e375634e86bc9ba70b0c4f74dbb861a0a8a6b7c3510d85275e19789d68853185421447bda13e1ef46b7843b1b7537465ea81fa961b2a3c58685f31615372e00282352079371e142842a9b6b12740914bd7a52a16b45eb4dad93c60d1c5444da9916626fe07d89be9417282c5a1810b14e1184e6d685068c0f43143039190850b184c142493d927a3e243d84da79ba6110c8054b4d969a12342398996969b267423a8b4c89173eec245848912f51d3e8658eb50e9d34ee19f89d299430bac1808eae9887406469d904a95472d842388b4c8ea72a8c3a98ca097ab0d246218bd49b4310341a84d9d8dc2347a6ccc7b1126d365e34286c29b27148c43f8a869b231a0c2b946158c3218540c64d8f8aca13fa6c6c69d1105361639d83710d79360e6f59047088641826bccf8109123e8228fc51f1cbd35be84f8db8890b18ac0dd446f890a11bc5624d3b887e37ba69bc523115534ce3158a868daf181c217842d0dae0632614c2832321085612f821493cb27946144d31a04639bc271907e98a7134483a4a878e76314a210c421150e17dc51d4d2590fe0ad21b8c5cd0dd20dc25eec59d17b9085610a85b49a331ca41954d0f8bce4c62605c4cf1815343668682ff05ce38b2686cf6105da390a682cd051a1a3b9c2218d8e9a1b10ec21f8d969a0b364476f84551df533b60db8196924f00e449341c583960712555c6cb1a09005601c80148f5b072c67642f188da0bc21c3c7ad071a0e1a454c29715550ce639983388473100411c48a7a3aa22a2447c59f114d213e01c888e8da700e442742c7800a0b1a0aec0c702b9162e39e858a807f001401f45438da6150a685c52b09d6167c218801f0b42132a1efc3df1b45342639792389a0b1c8c86b4569872e15a2676c12b1c5d1e56002879486870d0c9a049cf899e273a673c22f2119333e17f83011c7520c641890251bf2112c8324cb5a042409c2708e4c93b327649304c598cb63162658c14b240d32b6656833f067a2772656c9ff068e2a9a650c34713e9095619382550f892ec65d88ca099533bd46af4afb95f607bc191443585e241246f6843f202d0bc621a82f0994b0a8c1b682a897630d1c5d84ca195aa0d2c4ee4c9786922a8e3a98aa299270c041738f86912f095444b4c8f872a) (ReplayFast.packedGroup 6 0x203e29e80fc8c6707cc577436f86de203a03fc0db00fd13062d084c087470e8c467421b8dca086a097c1b5025d18c639d8bf8889f18c43198844876b0c9496b8f5684f70ed413d844e95b72b6c0b6816b1ae92b8615a8087037e385a266c19b02a2055c2664adb9c663e5c0b48db6942b0e3c1c68a4c9313293c1628962919315245264275851a2db413a843b1b491e4e4c482c516390bae4c682c5165908ae1158e8305d608ac2b142eb849e092484a82ea81f70b6416b80fb22950da639e855506d1199e0028ae08c77001402745759b862cd45a94563800a359a1dacc1b089d013e56d8ae315c22b940278ad880930824024437ba0323c0c6ec903c864b39541bd832517423822192c2f705ea3872181cccf1d960c0c703422b9c560c948e783b5064a06cc31580390ac625c48de91fb04560a6c0c88041142a15d410680f50ccd08ae19281b3076a00e4315856312e246f48fd8e4304d60fb414f822b231a31bc279909d1cca199a115cec31b7e3f1c7d1822b09ba10fc7e0861b1f65158e1da8325036648448de823d0916128411243b5864a0ed42b1869111920a6c0558e2e876b390c54e874f09423ee2112c22521b60bdc17d8ed2844b436c1128ec0864b0c947158a9d12e10c9671591bd1bc238ac19283b509cb128413889d8876b23fc8889210864b37843a7890b167238ac19284e50536096c71b8f951b7e0ed442681670f26294a272c26b053e4aac2508fb11c6a3b0479684e51f790c9659c8325099e087471588ff053e096c8fd8fc71b7e3d4476180370c764a3a1bdc2f905e60bec7234325967238ac090894306f50c8e19283231c971c744dd4de19c9637847294e658b52213a72acfc71f2a0c0c71b4de19c563782729c9711c9638ac315803906f621bc6dc81b90c724b2a1bdc12104463f1c71b8e4f09b6096c1bd8fbe876b0ed45004e4f82423e5471b8647058a2a42725ce2b1c872ce48de8bd49c7f08441944e3d8696271a57ec9bf05a9250e4a1814715fa38526fdcd7d1bf6136c6f948879cbe41740758eff1bd6221c8314e3b8b9e439c7014a5b8c1a430438a831711051f9e90a87e68a3f3bfc833851f20b9250e72089431da915062a0854f14b538e631485cf00723152717d0e5056609440574e2d841a0922715cdaf0b5700e498385aa9c5325942a7899a9c23425c0144db98e7a1f2c4c54d939cda41ec26d906e9a0334046b148918416384242ac20b1121046608c85748ccf1dfc333422790aa089a6c3ce3d060a3f5a477c8ef1dc10eb612e83ac8ce71934177867303f1221e2df888697cb1ba46dc40b18162361a3dfc73d22a10c261f680c881632f94184829d01620fb4714430997ca364c06d80391b5e18ac3148e2b0e761efc1844e2b81620fb424d4d93853e00e46d7862b0c22364a714c0c519990d4e12483529c4313fc47984cc97cb2f946c3c3fd0161014e0298d8697cb02c41f6849e819310d474a859d019106160c28be491e723cc2834cfd853620f2205c40b09824c62463ca81118d26ae4d582ff05ce38a23b5c8d5062a1daa492c9251e36090467e4e1b82d205b472143ad875a0aba708c2ad112133de120823519ed33be7e8843f1fc53276862829e92e7090411a8cee8bbf25cc16082c3135102c62ef8b8901621cf46eb86f50fda16125c4c6290c5600e47088248968f126c0704b4583e2083441940b19b5e02c430881f10c56364a4a7c2c516c10ed6162894e86cb0d9424483b494f30b145b340b1816229e40548b451c36092446a8972968b02a492948c7968e2d145c488c696771d1455ec8ff01de03c40714a79865a177c70d8a7895032cec1c48a568bbf18a43158039081e386c12485df06b529e612488d5193a2af210fca791502087a70dc6290c5600e4708cd9306e928be1c28a2e9c1f0c6c1aa45efa64a2d4a21ace950da617bc157427184e210d2333c8ab0f96199a701c5651191065e0df81b9032d37168b7849a9b5f0dd46c7c24906b5285615886d3055e1ca439283ad01e628523bcc779075a0aca044c0890f45362e864928b1b1e4b5a058c29f0de21b9437b86290c56362c058824903de0c241aa40b186a64c1c0584d8b853e240c37b86e50de20d6c98387b096cb26541628b4693630ba470849af8f3643842804473a162362c8bd43ab96ca36bc6e2843f07560bbc7ad4435886a26bc23989b094cf0e145334dcf8912191a168c2d11dc51a4638f86908c77499431d4acf98222b3a3bfc71d0efd1fb63f6849e95d72bac6bd48d38b3222aa1d5c3ab1b9d234646988d09bd306240bf81c692eb25d41628ac89bcf0bfc1808e529bcb003c93a4dd9a032417c26b906c8873404421c8dd89b8b3b347ac82ef1fad314e53e82c512d12d463e2832a90ab21542e485bf2059013e2a2804e8aef15dc87d4b358a822d42330c44308aa3f2a2bbc57709ba2cd22bbcc53204d087e53c821e88f71c742bb437b8db623ec1bd83790cc211ea540c5450aa22a026e1c54b0a8a2d6a6e0c8fb0db643226dcc6810dba16c44554ca18a0a438422548d39942234a175cdb91b820bac7584dc19f0e0b9c7894db99ffa3d7c1778ed48aef1c8c394857696b326fc16c4b3589a6407a4afc5b10b6925164a2895e8f5b2cd45ac89ff14ba1a543d64b41889643848994945928a3c1c1818e108c2f185c88b49f79216)) (q (ReplayFast.packedGroup 6 0x4d6405a80831c91148e12481ef10661e7c68f873b0a46234c1394833852e0af2359c0431aa1199e0028a4f14a229044e287cd14990f9e06583e706ca3092318c5cf0161150627583c882030404113c34f0f3d040612486310a82089c08083550936361434d82948c63040443e8541820202c471c879e809f1d5c0274511819631ca1f5c299057b240c9ae9190844f040411382bd17ba07b40f180c51206249c5ac8355089620d4437886b2266199a15ec49903c602c420e91c2844f040437882bc82ab3c647798cfb009a2e2a080c10101b6036412481ef043a032c0aa84991d2a14443cf834f07d602942b083c3044e082c62780f9137e44cc43c87ff16850fae90d8c85260e0fac8c845118492055408080d90f3e1cfc68f93070d7a166434b884f2322167c14b863082ab055443d43eb9a3e1d2c6c4869b032a1444593813b01c50dce39283732321055624d824907d601640aa879e87d70fac080840f00864d64071898306aa347c9838d51032a36221f5c10101b6036412481ef014e02842a080590bce0fac62487c301f2279c46f454182020e0c2a082970a05150608080a7015209ac1f6824903de11b410e832d06aa42544c1820f01c6228c06587570a8220cc3594101820221ee642879e90672f142fc93550c7e220423ec04d208104061248101212a11f406292b707360db4281d307232111f61248265a12a0a8c65292910e764bcc33141019d0e0924281879f069e03148e1820b256e078c1cd847d04ce09945a285d302020ee424d45038a061e7c3d6c2a30492031412f8b450ba60ee466646b39a0e2d822f7cae510f61aca281ca2105460924281879f069e290c5e8820b04be2d14080c38303de040420383bd8d6a014a080c0c31d0e0cb424d846d077a347c6d180291b12040429e84a70eae17bc68387ac8a07174c151824903de1e7c106825f10651336266850290eb153c43a4d0d9bea41e483b8d5d101240fa680c40f17ba0faa67bcb8f08e22e92679c6d119db1cf437f47a58f4a2b725d5c87f03191aee2e886bb0c2a2eaa540c5b107d1299e540838f14cd333e01c85d31b4d332e3998ad70e6a2b524f8c5c513e1121637a848499531b441394c9da34a02c2458c8b11f163c741768e7e989307bc02c802898873b8c1c34c259da63fb469582131fb1307e2e887d49033167440c48a5914a2a12310c62120452e561c6838f14892d6e0028a8c962b356467982ef1a210d66229835895b740ac2008d3c951334346cd8dde8a672a241618ae8811b14cc0464ab581620a8a551c8a104e52a866d5871d0e46476427d86fe952f1ffc612453599ee14d251bcc49195127c64e68f190b823c6a4e6c5bf0b7616e478e485390a63c3a4becd01139a25f478749cd93e20bbc68983f91ed909fe13f8aa29193070455a487591922ca22a0c54110e926c668a8d6a935741fc4bec2ef1f0525ce22c844320a9257e43b80c28d0f1a1c58a8b2c8c63347c318493793563abc4d88ed290eb29742a48b5a8d6715245d645a99be2398c0b38fee8aef25cc54b44b9a4d215da223c01f097231da219c6f508650ade0ba84470b9a0adc2d486dd0dd205d435c87de856f111c2e681750d0a494c43783550c5a241c0dc86b3056d1f7e14183a68d670c6c1b84447888e1acc207874b0d3645ec12446b38f3e111a33ac0b300822a82223c35b088e148c36e86b90d76173401c840f0bc3220c4af444786b61cec22345a983da1a2a219c6fb04550fde9928ae682eb08a41fb8174881710cc6214175849e05d2068c0d118e506ee2b5856f0ae22e520bac2290732102c114823d053a0e0c01c85a90dee18a437d862b0de206ec5ea89cd12c2252c4be81750b0a25e22d4c40b04520a7414c80390dee18a437d83950c561bc40dd8bd51f8236fc25084430b123ecc0db81b915d610bc15790c9002e16a22d5c40718e516a657d85e08a6b307c6b2440b84520fde37b8e2a845300e42d585cd0c521b7437486b307ee08a429a868b0fbe102c1908c1a881700e435985ab0b9a18a436e86e907ee08a472185350d1616a43ef865b22aa068412282ad053e393c8e780a3015612842054545a39e048229ac629193a29d2114c0390b56173431486dd0dd208a41fbc8ad11360fda114c6b30b5618a42e68039199608a4676868b0cb619d487882ad22f6306c20742298b56332c35986f50b9a00e443a868b0b52196432d8aeb0a6a08a485e91e9047a067c3ee89711a4a2b6c51b42298b561bd401c85cd0dba1ba466586b310ea1a2c2d4865915d614d432d8ccf126e08a43ee89711a4a15144bbc977058a2b42692cf971d8a0b9c7a94ccf8d16196c32c8875001a006409187dd12e21ac4709890505ce043c70f4ccb8b56173401c890f0d022f9420888cf094206e443746b38b561b7431486b30f3e1b7431486b306b528de2a28a36993b08341234c1ba3d20a7a5fcc5e7081d2e8688b8c9c81a335740688df496db24ec112890a96a738f448545ab8b5608aa59ac2350482332a577cf791fd60b9c78048879ffa3fcc26d8e408873221c7f44433886610e2362c89b0d892b9643d8a8495c70b3c70847a78ab6460409387a6921f1a0436e86e911a5121631486ef09091cb6396890e89074844192436589060d924c5c73d1315233e01c8d2482b300940ac44c382b6130a447c039111d) (ReplayFast.packedGroup 6 0x13a45ea8197022604b486c83b30e920a5412641dd951e41e2096c23b073214fc274839924d207740968c7b219203fc6e084c904c23304624912683bb065c8b481dd1a6104b64858197047649a408984e9239e275c1a483990d5e07f40968ffd1c823fec22b910709be10f46e48ff724fe3f820fec8af1e2607762ae88fb21e23552096c6ad0d5e16f48e781dd094e09ac0b281f90f164be43e083930a9619fc1ae834b10764324413881f21e2139c4fd812d03f9044e11d819707323f3c2f5811324d2393417a890b0c424be22f5c399047614fe05582a8822742cc0cb823b204a2bd41cc8fcf204613a48e789d702ca044c8ae853f05e618845ae44e9943a32341a5890a8227407c7e789d7069209ac77282f303f20774485878d0e621abc3b084e9007603ac1a58112847708ec0cb80b10c56473c2f584a50c9a0a6c127843507de177a326c1970162093c8e7823b0bd6065c32684a51841193611d91cf0bd612948498197016200e42428fb907fa325a2f5c23b239e147e0548b46847728840ba4197873208ec33381750152065c86e8e870339065e11d866702ea02a41cc8197237d08ee1cc8747047617442f5851f24fa094432e84f1220a476428b82bd22f60ad22f5c23b0e8e174486984110f6e1d1a28fd0bd04770e6411d82a8898b0d6c6e8423b87321ed43a587b7221234a432e859f22161c1486f8191015200e413591cf02ca250c26288d70a2e23ec1388d531eee418c8338eff20ca411c018890b0c9a08ec30181d90bd60aea262c943098a1d3c28f47b781523972333c66723491ed638e91248e4705d415445c79f8e3e8c7df85c71c6d199e20e8e3a8cbb02ac1e445c59d7e10f476445a19bce1e920ecc5c503b112ce01c80110032388c478401b86aa006c1ad4229893208a2227d13b0df9108e394869106e20af205ec0eb005e17648618811089e211449184b3084602f423443bd8b9e199c2f982b70b9a168432e8e831a9e158c4818355215e0ef44be465d8b9a173c33385f3056e158c3ab8283094a1cf43fb865d1a911c7e28c85150e3a1c8c29c884a8b6f0e1c2db47198aa2153c58d46678cce173405a835b06a21a746c246678b9a1b0c333469f8d2a37546d74695816a0d42333c00518da07ea32ed1331816438486490eb11f517ce12780608b8f00f42e38cb28b0f38dc7398e6f0a5b1b0c9544497a1c2493c901446188220f021a6c14d22190ce60f78d9086671ec45cc4313832217ca0fbc69b1a3a0e9a099c49f0b0d03064e280c114520b0c52740c186261184528871f0266293439c80c1099e075c8e3883b0f6a21cc24b8a41025207dc82c8333067233fc1a6802f0b7619340748718892f0a0c231898888c31c7c060873b0d0a36f4525831308c2290434e884888c304cc5268739238e4c941af883b0f6a43b48f940c181822622189c1330d3d03060998a4d14920c4c0608133149a293c39a936f10761da41618a29026629341418c83041229045078129092e28fa189c133149e0a0c34f82c314520c4c64182010412199a189c71f026629340eb8a4f0e6a16041618a290e7620ec3da82831186031464181af0402290409492470626118452541339312293c09982c3145104ce0998a4b02560a0c3a68c83041229141008a41141e1a5492387b710564cb4523413390f621e4528885d12c61cfc8a883ed0d360a0c1d382d31d2a368c28981330cba14b426584ed1a3d21e643c887b948a293c162874d12c521e652785f1149e1cbc14182c50586258c5148c83040208244428a4090bb0b14527471f867e28fa34fca4d0912293a0d3c60f034d034600280d08b87064459d4503a39e2172149c2932109125680d900b0882405a1f5c4531bfd0dee224843d205d0af638f8c3c85270a4c81a9024852711542298df8839b154c25a88cb0b121c8c6a64159874e0c5c4884155806e3e72097cb0b130a125458440f5839a025c0b840b5825e0384041879f01ea04bc97780410e4202d414d8502825f020c01c815519c61e7c041872101ea04bc01c8155069e05640f690af02b23a1c70b8c670579056671c80b082ab036406d8b3b02f612741498248825f020c0978ce3010603d43cf812f07d62f741cd834f03da42bc0aa86f11b7a211c236832d2386078c68083e9000a2a5a0aac919008a173c3088159023904be0c78b3a81eb03d409792ee81eb04bc3cf80830d3e03840908aa10e42010405a826b0e8a03d496b81210826345c267821d065a032c14b80c907de0e5439d85a5118e10b41b288ef06f62c546e5815500664d4474c85c28d3f1e7c041812109f21eb2097c69f025e338a419c1930f5b347c6c4406980d2453c972412f8d3e077c041804101b204bc04f849d007200a448e82488d3f020c3cf869f1542048234fc0830f3e1eb434f8121108e0e6c39d86d11b7a1bf427c874b0d3237123d6c08316761e7c04187ad02411a7e59d8bd083bb07740ea89fe8a47078c34f43e7800a1a1a080c441201903060608a448107040404180e08183123c527408381060404977408382021e7c1a780830a46486c59380c1082644ac39d837d0492083466781ed05b2112c70b838707cd030659382490072010c0608043041a354474781ed124d1e966c38ecc81071e7c1a780831152140a041c52307360404041804308260ff43ab87a48107))) (q (q (ReplayFast.packedGroup 6 0x1b6614182b28d8b1c1464586fc8117022c362892f1ce51b16177890c827b04f46c98e7309a6399a067c0cf096a305235bc1750839142626f85088987007c883868b098610c2356c2fb1ce51a965818b05133e2c1a350cd0715311a4e43f91908ce7072c65b4651801e007c32843ad801e0eb2333c34b11b9198e341867d0bd5198637086830cfa2eaa13ac0c5007209d2190d1eb04120c8464143ad803e0eb2328c855114d188e33e8683042a0d420e2c66d03891796085838f0c464c940d5846d205205ba2dace0d19bd07be2e681ef0cb616d436e86e90b31175606891cc87d70fac826843b20d1148e57789370a463bf41738f6708a63dea29fcd771ed63122284c4dd1ce513861f98892896311b4321853e88df0344614441f850646446a742f3825e1f444c742df972a2b741c88a56855f011496b427b85e60b7c17a8e0484eb096c15982af04161c948888c8706fd041e682827b04ea041c3954379872a33ca136c25b06f206fc136441b9dda3b0a1ecc25b05410f4e2378aba8577289415691c0827f04fc06041c18dbe1bac2cc416d9b9e21320b5c4f10d6d04fe09f8e451b0205b473b41678bca343a09fc13f02d6059c6fe413f9b9a05a47ff413d9b26138426a9074824b32d435284df20f5041e3308cee80d30fe4026806881d335fc73a80051c36030203ec685154501ee0a581c108b205ba03bc5b50f96220c381406b9a1613ac1e4800f00222f5a004d053088a00246fb404783222af448a4009a0a610f48119053086e0024831403b957a4222004c663008600240928e6e80133c3c331800524fa41fc0f39053074a00ec43287850f1a430c3b08759008e41c427591c521be0fb42038d5f20820134004806b0e8201f420d8f4723320f5c794850922a640e415580f880d7357c820803b020e28dc03540099e1e4104026907121860c1401d8ca303ce414c1d280090e82039c07491531f06449c16c4009809a002403b841b00f630141eb83d9027e04f434991030ef5011e78790530ca2136c20f864b01d60c1401d81e7074a219415d87850baa20443a084b1008e14241e99041080e0fa2331d053088241da32ec35d2191049627c8191157a0492328c3050b82192c26d92dd0b1d13062d684c084431bd4110454783e221fa1a6c54706990fae22483ea888f0044223460b83de243a2c3c73d0b0d0a56394829486df1b641b745b38c16296a0c2c041030913062d984c081030364040464d8b9219ca10ac1f104291926246847516f918463428d888b570aa4068829e8b0f1b3c47c4539865e268207ac0bb029a105c07a87710ffa20bc234871310d1148e38290bd0c9111c667b848917190916452848908e229da10fd1e90a461a1a068c21f01a2078c14d91c2843f0344114912a81a3091429c89070b9e0ff41d980d106fa03843a883670be625bc39686d106b6087c39d93071b3114e614d80e0848b08a414c80d1047614e4348849b04420ab4983824502420d6c46a8325154a2754515810d0b0d14e60688367045218ac30881f1150e14e41ad823c8a730d6c114829901a2096c5ea8a9d04520a647ca82290476194a114c3bd120d087e46a90d081a31734483829b01c203445e8849a833b031446740d181a208f412786f705363a1c30880e10dea067411486dd174214e4567826b019616ac01340d185363a1c07086f70b9a07c405886f5032e1b7432683c1079208a4203800f0f4614e410f80d08c9b1b74410890f1b1d17ae062884e8213145c08485148b871c8431945b7883a02c22a0d27f0a5616b429884cb207203e229fc0e11351139e307852b252a27a400f86ef109501562228e5a80a323ac0288055030513262db890a87ef21d4060405790ae0fda014c02900ae1f0c756871e822718dc089448389fa307a239d1cf18c90ece2e783bd08250e4e378869e86530ca4378869f06520a742f94367816a093a1a4c0b506b50ca619480b504421dfc80743298be6088414d869123210b463628b388443088401c8329069218a431582d10822093c23942d18df600e437186ef044216641a488ab0c5618a41948d97040215942af80cb0726093c239823d06ce0a6c2e1832512162a9c52a8aa913aa194c3e682d1153d0d9e14f825b053e08f415686631eae0d9a1c9cb3904122f521a4c3290be50886122822106520182110c6ef048a0ca431586fb007218a436283490aca032c1108cfd17aa030c14f86a104b6120c1b3c65314a9091605a824486930ca412283291b2e2f540658349080e34847e18f1f0fb63e8a1a4c6fb0652157c6cb8221084a2db2194c6ef0d3d0b361668f4114550b3608582cc852b1c7418b894084db280c8aa42618a8213ac13642378c1a1942108c005046622320a0c23705f205020fec0cb04d621dc023888c807f00fc3a18784834316fc45a93a2825b00143218b0a8157358c81383ff20fd028e055823b032e0d9c11d80ab032e3e8c7e280a308a610f47e08fb30aba10b2055c23b073202ac59c873b226202ac59c823b066a19f4341884f018e0e6401c887f1a5e1cec431842d022606847b241138d9a2d5a055c23b032e0e6401c81130aca34a434491d90d0a2f546a3812d04221f2c38181fd0156028c08c8255268e00a20fec399047615948ec81970072380c850811b064e2b8c6c5412d912e42841944113a06e) (ReplayFast.packedGroup 6 0x6c404a840707da0cee12c880d18e109662b8856f1e2d06c61e7803300da15bc5df8c9b193249bc634840701262ff463a8441192902b63c2806d19562f0c6538ca3181e1e4465d8c4704d602b2019cc5b036200cc64f41b180da114c65340338066316a0d4c56d0ad615745944033835232ac5e18033036209643938c910a56447212cc3ff194500f6019803d176d06c60368ca7087a31e20d4c03717bd055661b85fe806f0f3c2028457080a00dc21f8c9f08b2101204ac4f31a8100de62d841507ae10140aa8cab006e31d47a4881b0f1e116463e8bfd17e23354603403798b610541eb840502aa32ac04981b1006e025422c8559193d02562b780951932109c5df40378ae215b42b78b93012615c42b681a9142232443258f4910361e3c28a8513036e1c74351858917fa09645f38bef006e205c67483dd17d608749b18be884b33d2440d878f19aa303a0d8c7e90fca1e3c85f8f4908b2096464a8cd517fa2fd20d4d2270ada15ac5c28b6b09de2ebc50f871718d606a43f487e50f1e42fc6748f49181906a619d81a903621c3c2b783dd110a48cc9379204882b111420243d782aa32ac267841507ae3e345f18d4118bd0f5e202815507ae115c21fcc5b00d6111463c43d787ae133c04a8c9087bb15c42b783dc884f49bc63444159956055426e84cf1e9a350462d415580da0554653440580da329a0aac3d7080e31ac0aa8ca287af115c62d4291880e318212ccc07182601ac606415590122f0a06fc291197501b60368bdf01be0f3c0aa860f04b105560aa846b18b505561e785cf02aa037c622840707da31ac2b8856f080a0f541eb804d179110162e787e30fe230fc4838c2682ab055462d806d080a10fc5ef4405880a31e20aaccab01be05542028415182e109c0028864884f1e143f785cf120e320461f8c2a882b173c8738bfa82ab080c5fb8cab00da10142e780df02aa105463c8443193d10565ec8bcf176a17fc3c287ef187e241c5e9415580da39647288bdf19560554648856d0b1e206c3b1878f197e17fc37d8c00880b0f3c30780df04b30ef431641558b362efa06fc06d01be0f3c0aa860f0126096472c800f0f450a66068919084b3173c2b8856b02ea12640618933037611ec28c415580da2f7c06f806d079e096463c80df1956469472c844302aa166c5df84eb178d09662e785710ada15ac0ba849901863a1c4998b970376458429d84bd115505562218203234a133c0aa8c9109d6327a0aac07304d615c42b68f49103620543b1878f0fe230fc213859104b22f9c119815484b309ac65f886518020a645ff411581c205d206fc0b11872328c08a8415087e115405880df04d632ac2b8856b0d5e09646038c130c1e10ac3618b910aa62e7212cc6af05f610143c5885f0af9045620a80b101be09ac6558c61186a1abc23f82991806308c01b8405022a18bc3c285970c9630b43ce82590cba315a23fccab016230d461d82f70a5a3182239c039113511ae21f8c78882b01b45ef40df80da32ac06f8c5a880b1724118815481bf3e345ef84d7099e10fc63c84e7192101b6202829d04d6175406f806d0d6e02c4239847f08d612fc11291b30f0a1fbc61f92ab082911ce0ba849e80db15c42b5836700da2e6c1618ac280db10140368367053a15c42b68499083a02c411e8369158101b6254840508d632ac14e806d0602175423f80a904d615ac11a89ad0f0a1fbc61f8415250a1b6c2c5884c880b4aac3968481080a0014239852125aa44bc5f64521904615b42b7856b1646219c59444058a421cb420280db19561d0c437849a8e87036406d85710e860014587474381ba138c5fb45218e5a10142b8856b0932001458944058e5a120420a8405097d12068f4832908391016655874309ba135c2718481080a2c4429047438baa11fc61f87f3217e1fd43c78cab1e92101421d84810df62c440368521007a2104235472da556001405984738ada15ac23943f187e20f522eac005053603442b582eb239e1752395d0bf1e6d0d6600282331f3904061ac8101204907760ee90208e4b0dc43604533800a14ca2f6c2d521ee0b5a238cbf922dd0d1e0ba8c9c863b03143ee42cda116103a062c5ed059a0d1c3a684710bda0b341a3874d018a46fc392872b14fa0c745aa472b85860b32392c2c317490d1e0628ccd05860d1a38fc53d0f7d0d1e8e280c5237e048450d8b7f14fa2d54700834700ce0e3c6698cd71c8202c414b8ce1056610f41648cd888bb28646758a7a859b17b422e8725158e44ac06291bf17a200ec048871f14662b2439b89db059a2a94720833f02de0e540a58ab28e4b03148df871f1466276c0ea8ac90e6e12242a78ed110861f3c1cf833f15491c7e519838f154917b622e8005163a0b0c549445d807217b41b3800505a60a0c58e89eb04020834104820b23221c7c57980d10e4a1174581874d16361f3458f83390d3645ba22ec201000a27ac141845d163e0ce435c83308e4b3cf41419191000a27ac58e874d16361f3458f86bb049d1c4e3898a05065e27e238fcaf3066e27aa389c33f066e2cca2f6c7ab0cc60d9a286c3a70d9e371a06ecdb5008203721edc38b196102f60eb812b0d1e1cbc65c850d230a20ec41b804d10e61ff4095868f03ae14341ed872f244a1ddc1af91850c9617b401780bd1cf517a68ec85e900ed)) (q (ReplayFast.packedGroup 6 0xcc067c01b0be502560ef91db01520dc404a86a70ebd02561aa85f280af338c054846f012a4bbc671809f014a03640418705031602a40ef80dd00721f142b48afd08da473c3ab80050e0a0e0c02b83731b11025601c808303be15a49778ce301b2027c05280a9012a1f140e3818b02a2054c21191d91dde2d4412a8c4904320ce400d409599c60294054808303be15a497780d9013e025439d86830cfa033c0c0815323b201dc38182bb042d033e33e868325de338c06c81df010602a406e819b0dc22eac2f94095814a1c4488383551672445c4f24083a5de338c06c809f014a02a40ef91cf02ca06540c8855d0aca060c01c87c30f8a131c0418095019e36a46638c7b0c75033e34a87b50d822ce472a85c6812b034437186f50fce07b407d844b0c75020e93e86950be5011e65a81250a1239b2014c32d000a011c0e5810d005226340a4854d0af606ac41c87730f3205ca014c0290506118c014803d008e0694036c00501062a6201ec28308c614ca014c32d000a00a401e806d000a374a036c005065a00a401e806d01070b0c596406d800a052409482c315f100a61968005008e00a40a48129034a2b62014c005131a2bdc0028b2d021a133c0b2828302422b9c0148b2f142a39041cd80830da20632023c00513da1534196800513de1cd447e88430f9e20044f1403d93a62a640e88a8a80531cbc0e2402182020772001c3cf00da2f0c0108029000600f46518c39181e32440a08bf7008e32441ff84d11b9500f60148003012a327c276803c812b000c010843b08a631e49558ca680db000c1e78bc3004200a46518c0f012a32440368bf7019e134402340cf87fe372a04ac021005202540aa8bf6812b00a404a84cf09be00f464f40958742246c3e982ed217230c48708665060e081c60e40038052316c2e8800280db136479c83a08007000c0108c6b079e316c019c40721a5000e0018c91079e00a404a815702d600cc29e803d8dea037c21e8ca68067025401e806d07961ffc01990c30fa6328c2de83b7019e2fda0b5c095007a01b41e587ff0066430c3e984cf076e16f46514157805200840aac04124d5037e0108c9f0a8231e204acc5b00db00a42e880030042422c2788c908007008401484a7000649f42e88c9f217a434c5fb83ed09aa01b45e1400398b60084014800309b213441e78bf7008f011c64f400380061f4c8618094800715b42b780df095e12b40018593076e0fcc5e140df90261ebc04ac3f1194500860148095193e008422a8bde819f137c64f4037839a1c7401b40ad8a26392c28a409580422f7c22b86f5194d008662d802117be0f3c01485d107da0f0427b8bc3193e328c22183f918f2024c63540378e36033a010cc5b079e00842b8856b006e025429e80df16f614f48028029080e02b206fc037200a15c42b6856f03c206640ab80df080e44a492c8b9281bf00a42e8856d0ade2e041e0892b1c6243ba056c5d1037614546d1816a812b00841e780370052327c6f78407012a02b401486f50df2186c8e7819704f206a2056c0290ada15bc2b586f91992473c0de851517510256014881d002213dc2ae8f4480db09643f2872b192100de5ef803717ee101c5ef8095015a303c6358bdf04b21fa43c78ca300da311a056cc0f080e02b43f4833a815b328c3c780df194e1bdc0144095880e2f245dc8bbd07aa4b7c3f4406d851a0bfc94c4037805237bc01b8bf702d2327a01bc57114dd0086014806d004200dc2b8856d0ad62de42aa8b7a806f2f7c0148037015a008404a815517bd025604a8029006e02b462f85710ad6110c62887a308322dec414800f17ca473c3d340958ae20014580402197be00dc04a8029015a317c5ef845918c600842218c50812b2f7c01480ad012a31440d8844518c506c637a8028812b2f7c04a8029015a2eec14890c51846300c13b8cba812b00a40568c03005202b43c2809518a206c43ce90c518460c4c1738ef90dea318a173c02906ba4a2c61682e70df230ea189c029015a02546288c5f004211646314021805217343d18d7b004245f436e86e9254e196428785e0836315c42b6856b16962d2424c89970132025c56f8a5902ea155c0aacc6308b2317a056c407090500de0148037217a3132036d0bd097d00de01b8c610bb20f54861885100da318c6b88bba80db00dc63083d50fd21e3c01485cd00da31443078bbb0c5a09ac65d8c0280db00a4221806c812b00a4222844318c601b637a8c5e806f42f4014403387aa09645e44029806e2f7c01983cf1956010c014806d099e0252036c029079e00cc0218cab00da02561e184070ae22fdc6518bc3181e0554635406d806601b404a84eb1946329c64f844118f22f0c1e78033012631ac2ec806d194e15c449183f9218621446b840959786328c0148cab17ee312c64840298052133c0568bc280530f3c04a80db01b212740198043078600e41e4803b062612642cf809f02f606ec2178028815b328c019806d195615c42b6856f194e18fc0d88c910c9602b45af8c6a836313cc5c74095994602545e18cab0c9601b42b8856d0ade16ec0568ca7181e31ac0f3804d0bb20fe45af83a309a6180c64f85fd18f102b601983cf00da101c0498bfd18f2327c2208ca6812b0f3c01980ad218606c404a83ed080e0f5c5d98bc887af00cc1e780ad2186) (ReplayFast.packedGroup 6 0x62c359867706321a520c5ce8300c20a0c368818d1852099c23780390ba6315201ece8300c20b4c14190e518520aac3ff90b12242062c3ab803c832700141fe8413151906462478cb883072cd42da417f82fe060c4e5418b808212746244189a0ba419c26d8e5e830f1cec34288a106521bf207dd1af01f506161dc8a828307043408889f48303336c7858d5a82ff04340878a5682fb346c6938b3d0bad05ee20785d1059905de70a84e31e2505ce2e28eba827f0014154819f027d05ae78884591b29055e17c86ac82ab0fac24a41538d0619f443f840c82a30e0c0a8813b0586191a0a8c3d91d05050612d85628277194c1c78a2e825f04bc341813a825f196c0a086d1025d050632d81f3175604ee84a8d8e825f4a440ce41018e7a24fa015c0cd0d12196c37c86f703e600ac93b89af06da054a015c01b019a1a1437c86ed0dee04040978061072a0544879802b22a22f5411e8acf1f8104be06681258d0a0d6a080c0cd0d12196c37b810102a217ac0154101803626e4097831723d5033606682830202033406f85f3062e0d52080c6f90dda1bdc370865b03e61a0c08087b101be49dc16c849711360db400f842d0c39040614180cd8cb60e5416d80110e220e5437c90f30dee03343d980fc819b196c16d80f7019a05dc09280e30825033637086f70dda1be409d86110d0605543d8815702823a7400d812122a20334060912f0e3239b2066c0cd0dc21bdc09d86ed0d0605543d881570545033637086f70dda1be409d86110d0605543d8814122a22424141839502021fb4066414182761bb437081550f62050437b802b024a04ec37081550df2184408080fc82af196c2a3415582761a0c00d86f90dc21bdc308865b0dda1e6c742927705b2438424b89e7072a0db4008801915020f1c74e80c1225e117c352413b8cb604ec0aa868b06aa3a5a0aac65b027649dc1b686f90dee07cc34489af02a71a4c015413b82a604ec06f831f062e07ec1258bd482a704ec06f831f062e196c0a98bf3072a19ec16d41538276196c34580df063e0c5c5f98151872a4a2c647413b8276196c2628082827722dc12741018df21bb432d82db21e60402015c65b02760b5c0a880df063e174437686e103e600ac00d888f073505462e8865b03e621fa0a4c9d10682271a09dc13b00221c440a080df0cb605dc37c813b01fe049c167801f072a0db42e881250dda1b8400d81f30d0a052459f815106de11ea0a8c6a90b4e10c4138827d07ee41a482484451bd9052600883c5080e23b4354859906a62fca0a0c395050504ee32d82d906da174409d865b0da504ee1ca831f025f0a0c06f4125803604941ca80b2824b196c00d88e88203007c218893d0b3e130a066c3650c9d021e38880112561020e01c887e8037006c04180871d05013e043808300c2021c02785cd0dd2020c1a8835b1b1a18b2001c003019903ee001877c81bf1bb437083a6819f00141754087849e013c04382490f5600e434186b9041a15ca052c24f0492063470740878506020e0518083032e02c400d91cf04e212841cc82a10c3623d2041c08706ea065c0588087009e0e6415086830c2a020a043c19701620e6415e8197009e006c01c91cf03660ac415a8251113e431494584a104e233241f585230aea405a041cb450c45015e18789e2809f015c02780a30505015e02780a301060294027805723da0824557877f072e021a041c0a5009e033c04180dd8e76113a041c0cf01060e5c02780a300ae006c8e78b3901ba063c8fd88991af21f64250833c81bb2ce40418397009e028c052801b01ba0b5416b801f096616b488f40dd809e028c00d808b0ac5033e0418397009e028c3788911019e2ce400d91cf0942013c00d91cf1cae09c46648fb1067a001433440cf809e1b0a041c04f014a006c382877f01061b041154083809e028c00d91cf094600142b180830449029605280dd019e013c00d91cf04e208942b140dd809e028a067c01b239e064c1cc804f09ca158a052c01b1cb9020e179812f0922124c596404f9b5e473c00d804f00ae08ec04a8283069e1cec0418563014a241c2e782b7094a25143fc83971221029600d91cf23ba24446b44095800a35e2027c057069e1cec04193070e961ed4557869b07320e5c0ca855d0aca2444852804e8107020c04a8c85010620cc04a409f89422cda04ac79f00ad020e02b8083012a027c0c3817d0e0e071c5c181c701620d3c124891d02761a6c6c2409f80ae092402b936d00ae020c1a7874b0efe1a6c2b2818902fe4a943d040958106173c0cb89070db1020e01c8083113e31ba041c089239e006c15b9093094a070c058867505e2064c37186ef0ac61f7c46880f30529015e02b801b1d05015e1cc80a3047632141ad401ba5de338c06c809f0152077c02b80cf0d0a020c0bd849d0072313c0c2891d00362fca041c057019e1a04342809501064bbc67180d9013e02940ef857f1b5a037c1aa835b01ba071c0c5815100724764627820f16a1037602b80cf0d0a037c1aa8ce3013e029406e40df99c602a42f940cf812a020c9778ce301b2027c05287050316033c34a80dd80721f12067cce301520d9c030409580ae4bbc67191cf012a0ca424d4095a5de338c06c81df0152015c041809f0dee069c34286890072476c6648c4f01ba02540c280ce81bb)))) (q (q (q (ReplayFast.packedGroup 6 0x1bd43618b9e807f034460d403382fe282a016d12f0edd003617b82f51ce500066908fc3007e0cc4025800d005a00fc7e28241049e25ec69d8033049e003401f8fc500023c7c7d1840f087a114c7d98fc1010a4314216852b02cd012e01f8fc51f7200342088413005a17cc13580011e3e07ec761803108a232ec6df878d00861d8421b8fb3010a3df48c48c4902ca0464267844d01ce38dc7e0811724fa065454e400d807e3f140fd800d1f7211446df844921a63e8a006c5f304d600fc7e280011e3e3b0c11e8cbb001a3e8c916804a801b00fc7e281fb21a636fc222800d1f65012e74a8fac807f012c01f8b6f1f720014096802d00be35e2025c03f1f7207ec02e804b1b7e0a6c7618239086a3eb2025c03f1f72034c048805d16de12c201fc5f31d86000478f826b00ba3a547d6928d00f1000602580731f8a08041268001007d012e04985db009608bc06b86430f29024e7d98fb9012600fc7e283310b72339a01fcec304022fcc02585bf042200fc0658d3b0d6e3e8a049c3f907fe3eb40498fa280e7080421b843d1f723e8c12580339f860004030826b1a423b0c65d87870fc200cc203889d1f5900ce0fd90d3006501760168174806736fc01984451f6500ce6908fc31b7e003604988091f590006019800d036636fc1f6806104d634847e18b6f07f23eb40498fb3074a01cc0dd8fc70b7606f47e28203234a28dc69d8ec31c6e133c4a5805d0002041404e41bd9f862dbc0198d2107f23eb40498fb30366438a0ddc033036636fc5b78d211f860fe47d680931f660fb46f784431f8100ce0198d20836734840d9803380663e8a0d9c3ed03f6434a006c3ed03f600348698dbe801b02440708d211f860fe47d680931f6611147e283ed03f60f140068d211f860fe47d68f71053100ce1ff8fc2805b093c01680331f721d3411e8424806701840548fc31a4207ec065817b093203647e2863f048228ec569854f1f8206cc019918d1f5a29fc71b41b39f4610f47d982c91e5500b66df802d08263e8c0bd84571f8900b66df8fc301c2348401680cb02f6101c7e28d031f5906160628222815b1afc159403795220b140b140218366157c056850110de06dc8b0818500be1a1439e80370376449c69c802083772ce41aa850b223a2792056c86f036e45840d98185167e157c20384f1015906ce59f855f239e00dc02f8b3b0e4210b42ee886f036e458401c855f0e7a017c54183b90ba5061601c855f0e7a017c0c287f6806f154c01b41b19c0211920d4c1d70e62160441d882724a21da434791a307f24cfa0cec73b0b49017618281571f8d00060f3802f03fe1e143c687410ec20174000417b80760ef45ed410780360482052c10718da1ef202dc05f0942016c01d89190c1a090c03680b5014a0dc2036cda106b5016e2f9803b8c5618a401d80b100b60f24009817b150e01b4983417b807605d41a4805b00db1bdc0bd405b807602c4203862902ea18ac036812f0c161a1401c835514ca016c098c13112bd01b601d817506520e4c2d5403b8c5205d411d862b019609ac0cd803b053a1b9437886f7018606740d4850709fe23cc0d88721023a01b43d1801305a21ef20d4c407049e365c5ea8ec31f863eb403c8d20833b00ec37b862b02ea06a411d80cb04d6066c02f8121033a101c1e4824f001e1e8c8b181b2833b011c062403b807606ec0bdc03902f605d406880c31836103c0ce88ab0cb2195428b931882f705d406880a1014e47a40bd819d115619542609318837705d40cd81c4807700ec01c862902ea066c02f81bb080e06f40e2c691053106f611d80cb04d6182c278824d15d632f40d941bb837a141a01dc03902ea08ec068819b0376071401d829e838b18a411d812109fe06f60ce8a74807700ec27a8328837705d406890bd09020a7a0d9cc73047a2b3a0cec6e90dba06c20cdc19b003606741108120833b1bd437d819b033a03441108c1b0366139c89980c48367067437d803903361bbc37180d10442306c0d888ab0036017c2b38543053e00e437786e301a2088460d81b11156028405391f92632103a0d8c5b1081d06a614e8e86833b066c37a86ef0d3e066c00d82210242066c00d86fb0dea067436180d100be08842b386db070e479c2748f94833b1b0c068805f0442159c36d90dd064a13220cdc4a100bf1d3401c8175033a0adc2e7801b036208a402f891917ba08dc39e83a7033606a437d86f521ba10cc2af82610b66001434e85ed0f26310c44341a98e7a06a20d8c85b0e9a05d40ce82b70b9e00e437d84110dea10cc5ee8237131620d461983c8833b06c4361874d02ea1cf42198589033a16120d8c74d02ea1cf40d586f50b120676114819c83571cf437a8584835316240cec1b90db1066e34d8b62815f010c05980af0d6e33420c9d12721b2247c47d8be0831718fc004408186ee09a2036c66b15f500f61c78e32805301841ad8e8300c20cb41698c29055611bc0658005007a470c95b80e103c60304236806d005203142a7873b11421a1437f8383146e1a8201ece8300c20b4c614828303161e042d3859f0b5a186430a93630326036c040803d16b610348c1408181c6036c02180330a4e0204359908b26b2368c26641939d060a0c0c9418b9d060a0c0c58193a5de1acc0c9418b9d06018414186d1031a0b4c61482ab01b6) (ReplayFast.packedGroup 6 0x2e451d85611c4e0d6c69140b980c225ec0b28097198a23fc31e8cdc80fb0e3c554406180c22b24411801b1476277c569873900f901860c98ad3239e277c030803d0e6628ec03ec15f06162aa2030c07d19ca02e40b3817100c101f6569807d03262b2203ec02926ce05c401f814502be341c1c1807c82cf2b240b38ad30327277c55481a5003628ea0b3cce50172345c0b38abe82e3208c55489df15a61ce419f85e50a3e28ea0a2c579084902e619689df03aa33940c98acd0172072c56440b9957e277c095815f158a0f4c00d8a3b021a05143b28767079a1dcc05c81ad02e2024466641938e7e078c68b87ed0396064c1a841cb8e7e0d820d4c1150011064624688f682f700fc15b41158c7e031e0028014813707fc361803c80930a1c7ca403f82f6104c01f809b009242f402d80e1000a04b410f87fa8137016c01f80d1237200e404d403f818e05ec8dc86290476012401f80d1022a0df424091172492093c11e813b0501031e1d98bda8093031c02480b517460d6a063c6950093034437b8039009202c402d809b98362f9420840498dee1bd42118298802b026c59680150322031c592873d0091031e4f78ae9002a2cc41b180c683232ba400a8b310682000200ac029002a27bc1a78ae9067e000200ac09b165a473c00a819113de2ba40fd81b10abe23920c8c355032100561c1809b165a473c060873d03220cb414181cf15d20e6c36883a7002a14f42af8555163a2cac08883a90ee21dcc41787c7073e23743848b31069a1a6c592401581362cb40c8835505061cf41d3818d0d321a5c6c48d6d1f220ef40dc801483232be44f783370001026e4f78ae9067e026c00d854f0181026e57490fd003607ea045c09b011502de05982f08137026c17d80b682bf006c05e4127824e15840c841278ac22f5205ec53d017a06a42a881f7159e2b1c0938979058a2b4a093c02913ba072c46c81e10c5618a462e80d115a61cdc4ee803d1762057c093924904322c6425d41e193ba072c0ce803d1762057c09391630432431441692490f9e2c640f0415f95a61cdc4ee816102be2c641cf87c9104e08643038cbc8433129c25a9245159507de38f81a90aa225d40d481f7093e2cfa0fbc73d0a9215440eb913f12ed075e0eb84990b15075e367897503ee2f540c841a9817a28e439e853d22a228ec162896083230d6c00040bd8a7a153c608854b18121b3c4e181d70322184401e87311476122465c883b0fd621cc10c834b017a108411181a905ba114c51a8a2d080612d44a340bd807a270c45e88c1017a28d43b68357000108661628a3a8323187c4e181d71476122410c82210322088c3428dab0d3a35ba111ca3b007a10841a58d0884431b3c1108a35096a14dc20c8cbc8443032c51d88bd118222fc014862b0c52317401e834b0179086651d8489043228c40ba8028843325844e1857907da018c2528d52842f090411a8cfa841f006c47f40e38a36038a103c41106c908065a78354831f0a840c782a283ff3acc00041fb871e0e3406041f78abe017c308402385c2008a096c1050259024e1c5809283e700e434940f588ea03d20f8c4870c9100360068302810f13c4043419d8d0a06720f6c6b70165079e018835883c3075433341138c52044a012c025088d077639d81f683a31dac11e41cd86660e9a07ac54901e907160f886ba837b07c421440b785ca0bf4702409b9ce63e1c171808a8097012c4c8809b12d900f60e68ad515ae1cdc01489c1038a078c51e91c3012200f41ca8ab912162f540de814b02dd00f64e081cd15aa078c01491c3016e071451e890b17aa0d6c0de8b3b007907365ea8ad7039a28f4470890a839b00a40e2ca21138106f64f087b9147906ee42380130b8506ce4ef897b00c62afa0cdc73b154611da052c2f913e50226009801b023a006c014819b041202cc0f690af0ac6007c0788e1718ce1b640448121003e00a40cd820903da42bc0788e1718ce001400d80c1071e08340d9859f037642f437a868506aa02920ddc0391eae36e404e41b3807218b453a85cf0755066e1418013114e03cc57040df8a722652040c33f13a101062d587228027020402280df0162020402082a30026066c022800f00361cec09088a10f620ab40d9419b8026240c1ad80de81cf093c04f40df849e027c81b8012813f2f5400040138336093c1aa81bb01020114058819b049206ec04f873f0102010400982a90546006c090820d01ce3674989409f837602040228041156a02040dd80df008a0104058809e81bf066c0408045008216ac05a8ab506aa1ae497980de8377093c0cd41b39eea00720cdc35102370cd40004081820a00a41278daf0052093c1a7824904020cb4002810702360304081812d1b5602043468673025214920cace8f236105fe1c1827514cd059e36191351e7a126c3ff8caf0e7e0f8a067c10b0181027608280051af204142b18005013a0e3c063c01b0181027608280cf065a4c92040c005013a2602024c02905060d540248209169e1a9c06382b1074e1864040412d800a4cac4f74117819e04160148283190608348c880390be602d43d580e78c2a22b206bc0b5000102761628af881332ce40004093829647f2039c17500be025202ece41120a0be41718ea68097025c04c80c0807f012c0cd82210df600fc209404b8002)) (q (ReplayFast.packedGroup 6 0x38c01f800f080e00bc01889f107da032c01180411abd008e071803f001e00bc0118d630d5e000405a85f900c1008e071803f080e003c01780310196008c10990450d5e0004026c0b50321008e007802f0d560d24000802302ae006c15740318d560d240ff402f801e038c203803f019600bc83e8d6120863c445e289cd0cae00c40fa8068805f038c007803f080e00bc00080b507da032c4f88a3700c217e49aa863f008311f4108402f865a08fc0d2400f805e033402080cb01c600fc20381c7217a174402987112116003c74380c3214a1b5c6d1818b010e31cc1448a210351010606690bd0ba2038c203803f00a6032c017908b23ca42940b586f900820272017c0cb01c600fc20381c7077613dc27881990196038c01f8407217a03e40e383ed08b200bc6af8df7208244740428617009a402451b8af110a500be06580e3007e101c0e390bd000a0fb431f802f1a8a336c51b81a119e900be85e80cb01c600fc20381c7022a060407c80530c7e17bc2dc845907da09040178ddd010a00e4304815b03fa3bc2017c005019601e4681802f1c29071e83e8d6120863c4400280788333032c071803f080e42f427b80f9031700242208e5b1a9629fc819418183be46fc05481bf0331033606685f281f33574736907720f229fc81f40cda17a17440718407007e032c127823d00c2060484585ab05460334862818b01f10606071824f047a057c20384f704d614420b5cc7301f211640b58df7198601e46ee40f997822f12071c0530935023610b923c806b17c42fa803c802f00d4046842d13d214c40e38017003e0732029cbd10932038c02981d324be375a071c1d30052029c050803900a6038c0e9802901522cec41180f8828b085464140f983a600a405081e3028a16b40c080f9124210b20c0c1d3063a014c06c81e3226621ac41a835a828b445c0eb80f983a60c7402980b101b2078c0c080f91e8a14bc0a24181845a06040ea800883af074c6eb805383a612640eb828b00a6076c3ff875283b7014c0e98029015212640eb828b11ce2cec71b823d2731014e24c81d7195e014a0ecc00920f9075e0e9809e83ab09040c841d3820a092412787ab03c602d439f85890df202d405882a1055a072e36f818c836713a4000419783661c1427c8197024106ce85e803f01621b0c11541b1835a405413781b3036202c43208060836706c4058800503660aa43208014836735040d992190362120c05a80ae836706c40588483016a027410782a88363120c361848316d906b680a826f02f6120c0d6800120ce350426784f320ba192c49d81b1083a4194338886d0f1e419c83285c11dfe0bec00281f88363419c82e864b000237ac0028eff05f619e20d6c48320ce02c483285c11aa63bfc83181ad0c82079c08a83f50f1203243d482971a860b1a0bdc26f07da05ec0588eff1aa606b6018906520c616e4002864103ce1e1c3f085fb0b2a07620bdd015217a0004833893b0d8605ea0d2c6c3049e00f20c9d0bd0d85064631f806082f7240477f41758ff61ac20b8c0130c6505be0c892fa82cf0d0450b4165a4f63da416a416394e60b144b341558162093a0a4c01b0e89043e08789c7066e294a087c33f065e2722040cb5302920d14040404982420122086c3d1021a043c52e41378cfa020c2b940bb894202ea092c37301c103fe0628e25018e04dc0928ba70e66286c06289b5003629f45aa8163071e06c41ca8b75029603fa092c01b024a286c00d8a7d069e2d54090816316d20e3c0498e41072a2dd20a6c0c51a9104de50d833f16a9049609081631c6d03fe04b816e8127052c19f81cf071e04a41658311073e1c2438583af0125034607f8804816304dc06880b102ea0272058c15501623cf40aa80b1029a034409b812509e2133c5868483083a087484984391cbe418c6f590611dfe00ac69b81690b7e24b45e540b1826e02c404e4155826e38ac04e414d81a204dc25240d1826e00fc24d8125016a00fc070841d0b6e034400d837d0dee452c1c38aff083d04de0b28b3f02ca04dc2e6814d06d218c48e781550b9e05ec0908d4923ce44cc16f856311f6297a0b2c1370c620ef20aac1370b9a055209bc73d026e238c09b8155816a049209bc13702aa241c36c873d14c105565c48124829b1cf437d85850df61efc09bc14d093d04960148e2b026e00a40928346829b016c0bd4137807e00a409b85b701c200fc24d413783c604dc0a2cd6d06b504de01f802901622c346eb412b8da20e1a093c73b226103ee0908a911c6d02ee1388154817300fc0ba407d9b62002c7bd4061805202e41ca801b14762adc03e812113be2b240868aa9067e38dc1ad81a515a602e41c1806112f6236c0018661025620d456640b9803628ec4ef807d15520e3c0d8407d805201f4569873900c225ec05c838307320e5405d8a3a817303ec47280b881f702e4342807d15a615942ac8a3b15a2053451d806112f6236c39c8005026e2a6c1c18b210da209cc7158484817302e44ef40bb956e052c09b40b980fa0184245803d15a62aa40ed8aad12f6245c41b87fd01722b348d4912715a20f2c562841708cd02e61a1806100fa2b4c2458ccb06be006c31e407d82be01f40938a3a80fb157c03080b9036625ec4ef81d3099e025c0eb802115a22b34562814d025602ec03e80fa8173) (ReplayFast.packedGroup 6 0x1ffc0b181d90322094a039c16106120026001808d00e600240b086e70de616c498c86b506b5023637c800880e70024039927d081d01ce2088dd700fd002600480b10a6a200c0304009816202f40468453088215dc0b18009048208d4678400f801e01ca01cc039026d05be007816e82eb003c0ba41c9801e081207dc00f01f502de00780b68113003c044404b801e012a057c00f015d071e0078ea8806f003c01b41bf801e07b20d7c00f086506b601c866082a3003c0a84141801e05020a9c03902a506a601c85e8834b003c63f4077807201da0d0c03914c9014600780508267003c099419b801e38a20ccc00f18a5065e01c8c5c832b003c36a418b801e23fa0c3c00f04e106060078b4c82ff00e463b417d801e2a420bbc03907bd05ce00789c082db003c358416b807222aa0b4c00f12e1058e0078f7c82c3003c73e415b801e388a0a5c00f11ed051600788ea8277003c961413580721f2a059c00f016504c600781e4825f003c4ab4129801e2572092c00f1331046e0078992821b003c4cd410b801e2582082c00f12fd03e6007894c81cf003c4d340e3801e2542070c00f12a9037e007896881b7003c4db40cb801e26ca05fc00f133902ee0078978816b003c4b240a9801e256a049c00f12d502460078948810b003c4d1407f801e128203ac00f137901b60078958808302ec007c085001e038402080a901c50106048800f0ea2032c020806d010a024c03a8365016a02fc8bd84130086174485e84b700fe020c6a840bf84920102048c0cb008202d40368c1901b501a609587028083032c1ad80df11aa032c1a883150052010406f808500ea09b40b68faa8083032c1a8800f005201b43a885af052e0df404280df012202c41968075024a464441e86370c720c5413f8245017e0e0408588ad0eb614f40e480410ab201a2071c3e700e9037e0af807500c21224042806d00c202444ee8a390e6e322206dc00f01b3104c1fe800281af39c46fc816920f1033619f89f6819700040428075049e32b4244823d00c10316466845914d5030e6be84511ce1028e66184511ac102862df85b91db500ce09080331c81025600784a4812701d4007820680eb01d4082408b97aa0cd489a87b080f7103c001407388da01cc849846d00e602e404a407380be2cfc8d2405380a6000202ec07b093d00fe03d803f02aa25c201fc0b1007e022c04986f700b900fe101803f0762016c039817a812709ec71b82ff05d23a92043c3ef0812000a03dc105001e01ea042c00f225501ee895807a8007000c007912b0006041403dc36500e9000e5b280030bbe353c061807b04b624a406f808680f7000c5b2809300f60214050400381862d942ef82c5014606bc5b3832f0006006c53940a381862d946a785df04b6028c494839d010d030e3d585de810f021c00040938bbe024c8de40a39a9e0b140518b87014f058425540a39a9e0e5428e82c51a9e2df412d815d0da20dfc0df82b31f12127c0f88f4a8143006c4b34093844e177a043c01b0162353c513832d02c6000e03d8085010e000c0948a78810f0b145b940859342024c4d2400382160e2c001407b941a0b144a9407982ee3b9203ac00f01c2003c77f8079046601e403a800f019609ac03d91b9052e021c04290150b96138403a800f0192464481d82c906f5021e030800f00f646e4320407b801e3fa403d8075010a02a40bf800f07f9021692f836680f701ec15080a904b604ea03dc00f00ea02a41be807b083a0ff203dc4ab156101e60078d5280eb01d4007841280eb01b403c807b00ea174403fc00f06fa1d4405080a7082209246248c590bd501d603c807b00ea003c05a87fb13b2280203dc00f076242f40d6819680f3003c137806100eb003c01f9065001e18fc831406d801e0382029c32d0d862f52007c00f00a619f4341804d020a198c0f98083028a0d42029c00f009a04bc082835506b600e4231820900ea3462026c0e70063093c011cf65003b1a7408d400f801e007459c832d06422f5200ec00f065a1b0a007c1050046003c86282a1003a00c41c18078806304141cc8383001e035c00e80230a7a1d6c557850d0e3601b411e804c801f006c01180310692014c24d80d7003a003c0cd807b0a7a152c4078187063901ee1c1801d00f311b4683406982420742026c46d017a341a018c0d7003a0414011800f08da279429e811302fa00c41c18d068063003c011810501463a3c4c391b1027608cc0b9401d803600c40268001004604141a48069033a1a54007801d020a003c06c80db126a01fc01c8075826a04c2026c04d020600c40078613009a040c01881050046003c1df89e9000202d403685070dce0a82026c04d000101a61ca8ca8809b008c0188349033a02d400d8105009a0e540ca404d80a601060268a8516ee17bc5d6916d0ee220bc87f8b9a8063006c0828023001e014c0208121006202d41a4873b08ee0e5406285e300d201345b0406980a6006c01881211ce603143378105004601041a4873b08ee0e541c180b500a60414135846d009a288c5428b770aa201ec1ed814b0e121c343b887bb0ffa0dac3028627173621643ce825703d601d4234404d8e6e0b0c51c80bd119101060908e370063043422e402f867e2382011c03f01c5003e51b80e3007e003c017803100463c3c026841a8047))) (q (q (ReplayFast.packedGroup 6 0x4ec0c58070804f004459f885b004e00cc60c804b104900ce59f8027239e216c008803300ea13a4000835500fa010c412806b21b2350c01c407da39e04844a1818480eb00cc59f8027239e048442d83e1002201fc747808500fa00040218121031237ec051807501a605f2042c06b104a04ec86f84ca80ff2cfc013873d239e216c1f0801100fe01ac425813b104901fe59f91cf024200cc03e800100660d5459f91cf0242216c03f89430eae0c5c072407f824206040c4407d82de0622019c033006101d6061818880672cfc8e78121006e39cc011834f043a001403f803310b6007437386ab034a0f84008873d0d6a4c1c73087d7018e34cc1bc864d02b201d403e80d51ae501fe8e78b3f0242004407f80371cc100ce04a801c804f1cf42c681b9239e00440138831006600740218161015900ce8e78011167e216c01388310242104c01981b31c1605bc000402790b6104c0134039824a036c06f812f06c6032a013c04b0dea009c2af84f70109009e001807f1e7a012c04780930816003c37586df1e7a0fbc2d891cf028a0fa401c8027162d024e0478f3d00961bd41fd840115b610dc69a408f9e7a1bd402588f4806b00d4030407f80fe49f402586f5010b0d9447a407f80961bd41b28deb208e1114832404b809649f403f80d88097024c2ac800f220e1bac37c804b010a01fc36f86f5085e007c04792db0ab63bbc0c382a51bd624dc0e34093877e1be437a82a1001e10ac883856509ee13ec042807f0df21bd4059800501821a1c6f5901508ae16a203fc07f010b1bd437c8555077e14c415086d880eb01d404980bf01ce1dd404240ab80a6006c09084fd09ea13ec00d80b101fa004c390811d01e21822006c2a90036003404e812b19d900361da8013001900a60558029013a093a055c01b0e7a157c00886c4812b010c0184089803a0d6a028c15100a1020e027831d02d219b4739811101420b0c160809280af003c3d640559afa01547384047801e011a024c0cd02ce27da023c0470f5900b600780dc803b003c00e80b1190900760078011024d003e0118683001e38b409a400f801e007439d8703004606b4127401d8cfa1a0c041802d0dea1be404486830d0a006c00e85a3211639041548ffb139e1894897401d8df2007434286df0e761a0c02b818d074e1a6434d8473012a082c00d802d00922824089812c812b1b7c0c6824d003b1b7c0c6873b003a0e9a02bc05d005a1bd437c80890d0a006c0908e411176273a016c6830cfa020c34286df0e761be405b86830f620254055818d0dea006c016810f0722015a016c0b3051e00b205bc0b70dea1a1400d8647006e11e205bc685020d02ae34186df0e7606343d886f9003607ec1c2838f012a03cc53140898d0a0224055873b031a1ec43898000815719f43418082812b1ec41d3871504c611ca044c685030a1b44370868500360224090803c81130e141c78a68810f00445e0405f929e043202dc0b10551014e00d818a809f008c0b9404b809e445201fc19f01d100f601b8e40804f4bec249814a8033052c07d4011808e006400780b10d860044127823d007a018420d800302d202ac01a82e11bb50066008803e801f011c0074011800e009c00882d90162197c459924d01620262008c0f7008e009c87080111cb2006402e810907ca021a013c027008f017c0034027804e0c7c02380b1049e014a023c65b03de0dc42d3816a804f003c058824b00a5003e003805d0355001e00d80bd0166001c0238095035e0014343800f077a18b43078026801f02cc05880011bd602dc02581a71271001e00d8047012a02f4007800700b606fc0d78d82808f011c0588d96808f02f40a680bd000a025405880470762003c02d91e902f61fec6a180f8808f02c404486c30246045c0098046824706bc04a41178972011a044c0bd01121bd405e80050036030408b8a6d0259022637b8088812b02f400d812306ca02540598005000637ac00a81a30095048e05880af048e02f404a87250d3635dc04385cf1b2e1182085c013024502f605e8155004502f60588099021602c48de80b9016202f41fe83b1001e06c40ba410b8172000a079c32f000102f605c8094815f02bc011809e815f0d6c011c023016200a4057801b035a054402882a0815f2e8c1a880228143028403040519f560142050c2c50215014612e806102d23fe402880b9000600d443885cf234a1a14873894280a301847fc863f1a5a05a415480a11db6079c3c290b90d8e014479240a5803602ba028cedb02be3ffc0ca80511c82400c05282ed03823e6c8a68f6280e7006c323406381e60522019c0730086473c2af813b0166155439e83791d1e33b442588050d9a442c02191c5027642248998033089627e40928063227900ce0198a7116860e2c5b84073807249f437586df239e0514540807280830af40d44039807202c400d8a27016500e609b80bd003604ec77780b104020d4439d86850d721a0c33e8c190072213c04185a70372070c0ee817702661434020407b8ffe01ea09bc01b02763bbc09c820113ce2aac0a940bd803602ca021c01b001300240a28043017a09246d78471035a1ad205ec043011b000c02e83fc80e71ffc0014043827602cc00481c9215a19440b0872900864db41d6404380861de460c86bc801302c40048a3700e6) (ReplayFast.packedGroup 6 0x1c4c1558de9003500760058013001e00cc00e81190095007601a800b001e1b0c27d800901720a4a007c00b020e002c02980350016002405c80ab0ba62ad412f81968017002c01a8023017200040198209002e281a005c01d003200d400580b900460d3c02183d924ee31ea005c00b001200b405c8030801700d40118009003202e4005801d00860a8400781bc803b002405c830d1569003e5fc82488017008c1a785051942010c870802e801300d40058193006a002c05c80530046004c00482a880170134005801d0069002e005800f0069002e01a930700860064011834f017200846ab88b10c8a00a400588090ff2101c5764035806a0cb47214033848e00ca01acdaf000100c600b80fe805f1d740148457116100160028782805b001403c402b800a284a014c0050d91006e0028e18802f00149aa4015800a33e2006cde5254a1f5402288b9107e16740bf83e88017002c22880051e21002e6ca8005800a00bc01d8005005e00640068233046a002c05589b0801708cc11a8028800f001c0174005849e0064002800b001a2a247fc80ab0035002e00580ab000a006400689aa800b00540298019000a003463d4015800a02c400c800d00b60054055801b00710056002805b016200640068bcd022a0a0c09f81cb0f55001602180150492001403d85e700b2002c05580b1022a027415c87ab002e000a00ac00b00260022005c043000a0064058800b0df20a4a002c043000a02ac00a809d0f561d540164015800a0114004c24901620a8c15588910e0e12740048130800b00ac00c80b1000a005400688608057010c00c800b049202c41518903041a0ab40e28354801702c4021800d126222c473982ef001635ca014c00d08b5006e649800d815e00c41278249003200340318943185e056c18a927701620f62006c0190062006c12780b1000a0aa400685d1217a00ac27b8037033e033c096400d800a006c12780b100620aa400a8019001a3fe401a80450052468201ac63f200500c61278043049e00c4127824901620992013c2d511160b5a00dc01b0032013401380ab006a3eac17f8182806b00bc02680270162006c481927707b200c6004809c804f006400d80271f560c044924027805e001400d821d12060924105802723f605740b840278032009c00c8031207a1682015c01d23c9009e0a387010f49006e00d81bb005600d40218026806b001401e8027016200fc01a807b043a448446a403f8572115c15f4035806a40f201ec0270162006401e86650a0a44cc31080fe807b00f41198249005d007e00f804e807b335c1828d3e807708c40004039822a42041778f62806f0aa409f8115007d00d648984570bc500ce46a802f82da002400c801b00c21cdc0af80a102f200bc04b80ba80632d0400c402d81621cfc92586c4804f00040ab80188043007439d83951221001e0328067000d007e3558020800f007c094800901521cd4003802700da038431a814f144e038a013c01f014e038c00d80910012073c05481290912153c33f8027107204bc00c87730a51009e00480a9000e006c048819d0032052c403401f800a03e200cc00900320cb4013803102950066013801f0302017c003801b003202d408d83890336341a00fc01f000a0b140824027858a007e13f801e80330e5400c401f80be02fc0028015000e0b040308027003e4c92013c32d237a281a00fc38300e600660a082a0802f20d48b74009804e00242c18503003e473c00b8031005a00f48e7801f0032242c01a8e37071e020200cd1cf003e00640048555008238dc040804901ea0d041a589fc805b002400b801f239e1be401887ab0105005e6d78009003a010c013801f0aaa1cf42c18017239e004401b8054801300b40048027006600e40a14033805a009c019803980760172019c009006600b48e7805100121c1400f801d0e7a1c0c365868b0ba2476401c8033005a0a9c1428bd513c900e600480890067002400e87aa805b0044004801d003e1cf48e787050e06476440c86cb00ee174403480b3188100260088039008e00b41ba8057239e00b4013803900121cf400f854506aa16240da81b700662abc37e875b0b0e0cac36880d1027a086c203806b01ae0662019c8c500560cac0d087290ba203f48628888805b00cc000824b005a2f52019c033005a0262020c01f239e00da01ac797121500ce39e89bb00660c9c015824f0eb61cf4045800080671a74104809e804317dc01a401f8abe00cc007801f065a2ce45ea80210056082419140218066003c00f8bd516720cb443781b700221a242af810123b238fc09a401f807221bc0da8033002200842af91cf0002007c02092a700de04ec0218a9480df00442af8292808314040c5872101d9007e019800f007200041ad873d0abe0d5443781b500221a243408027080e13c408f801f00860824020401f89e2101c27e800f06b6087400884cf00d639c483c80d71bf241cc788907d12e603ac2df86091b8e2f2c00f8295010d01ae03584591a1901ae6fb8df5198637cc6be8ddd0b72110444a80eb1bc618246e3842b00de007c14a831b0c0236cc0f48d9e809704ec08e403980ba009a019c55f0e7a00448e786c50022157c39e86fd0d961b342d28027239e0174215886f004222840dc8e21077200cc6d7884f047a2f54062809a8067)) (q (ReplayFast.packedGroup 2 0x804000801105460c54652800905ae009c32f8024801b00446dd400b8046000400180050002002c015800d00260924064825d0a7d002e002802b049e00641a78001049203246bb85e704b60ab40b281c50ead002612d82d4800300d4005800f003a00cc00480132342042c077880b0242040c05c8001031e) (q (ReplayFast.packedGroup 1 0x400b80c68003002400280010006001c00a40098002000c00f8005849e0014004804301490026000808c800b093c00080030016003412480051aee) (ReplayFast.packedGroup 0 0x22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29309 : (runProg 6 (evenMask 217) (s29309,get4 s29309 0) p29309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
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
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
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
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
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
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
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
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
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
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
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
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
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
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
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
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h38 h44 h68 h76 h82 h87 h88 h90 h96 h102 h103 h108 h116 h120 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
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
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s29309 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3683,(R Z7730 u116 116),(R u1 Z3 1)⟩,⟨Z917,(R (R (R Z4976 u76 76) u90 90) u120 120),Z917,Z917⟩,⟨Z1837,(R Z6191 u82 82),Z1837,Z1837⟩,⟨Z2700,(R Z7034 u116 116),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z225 65),Z3880,(R (R Z7848 u44 44) u108 108),(R u65 Z225 65)⟩,⟨(R u24 Z1087 24),Z5183,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2040,(R Z6619 u116 116),Z2040,Z2040⟩,⟨(R u126 Z2997 126),(R Z7173 u82 82),(R u126 Z2997 126),(R u126 Z2997 126)⟩⟩,⟨⟨Z455,(R Z4304 u120 120),Z455,Z455⟩,⟨Z1306,(R Z5374 u103 103),Z1306,Z1306⟩,⟨(R Z2184 u108 108),(R (R Z6776 u68 68) u116 116),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u126 Z3226 126),(R Z7274 u82 82),(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨Z705,Z4786,Z705,Z705⟩,⟨(R Z1499 u95 95),Z5774,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2479 u44 44),Z6899,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3465,(R (R Z7623 u44 44) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,(R (R Z7759 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z972,(R (R Z5048 u76 76) u120 120),Z972,Z972⟩,⟨(R u38 Z1881 38),Z6280,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u38 Z2756 38),Z7096,(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z276,Z4012,Z276,Z276⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5223 u90 90),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R Z6676 u44 44) u108 108),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u127 Z3057 127),(R (R Z7199 u82 82) u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4560 u103 103),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1387,Z5403,Z1387,Z1387⟩,⟨Z2303,(R (R (R Z6824 u44 44) u68 68) u108 108),Z2303,Z2303⟩,⟨(R u127 Z3251 127),(R Z7340 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z723,Z4828,Z723,Z723⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5840 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2527 113),Z6935,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3521,Z7645,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R (R (R Z7788 u44 44) u108 108) u116 116),(R u65 Z66 65)⟩,⟨(R u24 Z989 24),Z5075,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u38 Z1932 38),Z6504,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u24 Z2875 24),(R (R Z7123 u44 44) u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z328 79),Z4123,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5287 u103 103),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2125,(R Z6724 u68 68),Z2125,Z2125⟩,⟨(R Z3120 u108 108),(R Z7231 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z579,(R Z4698 u120 120),Z579,Z579⟩,⟨(R u32 Z1407 32),(R Z5530 u90 90),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u38 Z2350 38),(R Z6848 u68 68),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3317,Z7466,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z750 79),(R Z4901 u120 120),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1759 u102 102),(R Z6008 u68 68),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2546 49),Z6978,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3602,(R (R Z7678 u44 44) u108 108),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z158,Z3828,(R (R Z7823 u44 44) u108 108),Z158⟩,⟨Z1057,(R Z5113 u90 90),Z1057,Z1057⟩,⟨(R u38 Z1950 38),(R Z6559 u116 116),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u113 Z2955 113),(R Z7155 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4274,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1290,(R Z5333 u90 90),Z1290,Z1290⟩,⟨Z2155,(R Z6746 u68 68),Z2155,Z2155⟩,⟨(R u126 Z3210 126),(R Z7250 u82 82),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u79 Z660 79),Z4751,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1454,(R (R Z5581 u90 90) u120 120),Z1454,Z1454⟩,⟨Z2387,(R (R (R Z6876 u44 44) u68 68) u108 108),Z2387,Z2387⟩,⟨Z3418,(R Z7585 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z788 79),(R Z4935 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1800,(R (R Z6084 u44 44) u108 108),Z1800,Z1800⟩,⟨(R u113 Z2633 113),Z7010,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3644,(R (R Z7707 u44 44) u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3690,(R Z7738 u116 116),(R u1 Z12 1)⟩,⟨(R u87 Z948 87),(R Z4989 u76 76),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6204 u82 82),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u49 Z2719 49),(R Z7042 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3884,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1091 24),(R Z5194 u90 90),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u38 Z2044 38),(R (R Z6635 u44 44) u108 108),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u126 Z3008 126),(R Z7180 u82 82),(R u126 Z3008 126),(R u126 Z3008 126)⟩⟩,⟨⟨Z469,(R (R Z4412 u90 90) u120 120),Z469,Z469⟩,⟨Z1355,Z5378,Z1355,Z1355⟩,⟨Z2189,(R Z6786 u68 68),Z2189,Z2189⟩,⟨(R u63 Z3232 63),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z710,Z4792,Z710,Z710⟩,⟨(R u32 Z1503 32),(R Z5783 u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R Z2503 u108 108),(R Z6904 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3491,(R Z7631 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3721,Z7764,(R u65 Z34 65)⟩,⟨(R u24 Z977 24),Z5057,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z1917,(R (R Z6332 u44 44) u108 108),Z1917,Z1917⟩,⟨(R u126 Z2788 126),Z7100,(R u126 Z2788 126),(R u126 Z2788 126)⟩⟩,⟨⟨Z287,Z4026,Z287,Z287⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z5232 u90 90) u120 120),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2084,(R (R Z6684 u44 44) u108 108),Z2084,Z2084⟩,⟨Z3068,(R Z7217 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z518 15),Z4572,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1392 u95 95),Z5408,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2319,(R Z6829 u68 68),Z2319,Z2319⟩,⟨(R u127 Z3257 127),(R (R (R Z7389 u44 44) u108 108) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4865 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5853,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2531 113),Z6942,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3547,Z7650,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,Z7799,(R u1 Z89 1)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),Z5081,(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R u38 Z1936 38),(R (R Z6516 u44 44) u108 108),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u49 Z2917 49),Z7128,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z4158 u103 103),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1235,(R Z5295 u120 120),Z1235,Z1235⟩,⟨Z2133,(R Z6729 u68 68),Z2133,Z2133⟩,⟨(R u63 Z3140 63),(R Z7236 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,(R Z4733 u76 76),Z618,Z618⟩,⟨(R u32 Z1412 32),(R (R Z5561 u90 90) u103 103),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u38 Z2357 38),(R Z6854 u68 68),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3324,(R (R Z7481 u44 44) u108 108),Z3324,Z3324⟩⟩,⟨⟨Z758,(R Z4908 u76 76),Z758,Z758⟩,⟨(R Z1763 u102 102),(R (R Z6019 u68 68) u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2550 49),(R (R Z6987 u44 44) u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3616,Z7683,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z164,Z3847,Z7828,Z164⟩,⟨Z1074,Z5131,Z1074,Z1074⟩,⟨Z2001,Z6579,Z2001,Z2001⟩,⟨Z2965,Z7159,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z414 1),(R Z4284 u103 103),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1294,(R (R Z5337 u90 90) u120 120),Z1294,Z1294⟩,⟨(R Z2162 u44 44),(R (R Z6751 u68 68) u82 82),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3214 126),(R (R Z7254 u82 82) u116 116),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨Z689,Z4761,Z689,Z689⟩,⟨(R Z1470 u31 31),(R Z5635 u120 120),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2401,(R (R Z6881 u68 68) u116 116),Z2401,Z2401⟩,⟨Z3434,(R (R Z7592 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4944 u76 76) u103 103),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1815,Z6107,Z1815,Z1815⟩,⟨(R Z2645 u116 116),Z7014,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3651,(R (R Z7713 u44 44) u108 108),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,(R Z7745 u116 116),(R u65 Z21 65)⟩,⟨Z952,(R (R Z5031 u76 76) u103 103),Z952,Z952⟩,⟨(R (R (R Z1869 u68 68) u108 108) u116 116),(R (R (R Z6216 u44 44) u82 82) u108 108),(R (R (R Z1869 u68 68) u108 108) u116 116),(R (R (R Z1869 u68 68) u108 108) u116 116)⟩,⟨(R u113 Z2733 113),(R Z7046 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z247,Z3986,Z247,Z247⟩,⟨Z1095,(R Z5200 u103 103),Z1095,Z1095⟩,⟨Z2048,(R (R Z6655 u44 44) u108 108),Z2048,Z2048⟩,⟨(R u63 Z3025 63),(R Z7190 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z478,(R Z4438 u103 103),Z478,Z478⟩,⟨(R Z1364 u31 31),(R Z5391 u103 103),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2231,(R Z6811 u68 68),Z2231,Z2231⟩,⟨(R u63 Z3237 63),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z715,Z4797,Z715,Z715⟩,⟨(R u32 Z1514 32),(R Z5821 u103 103),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2510 49),(R Z6909 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3498,Z7635,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,Z7770,(R u1 Z38 1)⟩,⟨(R u24 Z981 24),Z5063,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z1922 u102 102),(R (R Z6431 u44 44) u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2808 63),Z7106,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4040 u120 120),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),Z5248,(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2107,Z6700,Z2107,Z2107⟩,⟨(R Z3094 u44 44),(R (R (R Z7222 u44 44) u82 82) u108 108),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4626 u103 103),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1397,(R Z5415 u120 120),Z1397,Z1397⟩,⟨Z2329,(R Z6837 u68 68),Z2329,Z2329⟩,⟨(R u63 Z3270 63),Z7437,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4880 u103 103) u120 120),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1712,(R Z5866 u120 120),Z1712,Z1712⟩,⟨(R u113 Z2537 113),Z6964,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3559,Z7660,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3793,(R (R Z7808 u44 44) u108 108),(R u65 Z126 65)⟩,⟨Z1023,Z5086,Z1023,Z1023⟩,⟨(R u38 Z1940 38),Z6539,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2929 49),(R Z7134 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4180 u120 120),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1274,(R Z5304 u120 120),Z1274,Z1274⟩,⟨Z2141,(R Z6735 u68 68),Z2141,Z2141⟩,⟨(R u127 (R u126 Z3154 126) 127),(R Z7240 u82 82),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4739 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5567 u90 90),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u38 Z2366 38),(R Z6862 u68 68),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3328,(R (R Z7573 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z762 15),(R Z4919 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1783,(R Z6036 u82 82),Z1783,Z1783⟩,⟨(R u113 Z2575 113),Z6993,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3620,Z7693,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3858,(R (R (R Z7834 u44 44) u108 108) u116 116),(R u1 Z200 1)⟩,⟨(R u24 Z1079 24),Z5150,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u38 Z2032 38),(R Z6591 u116 116),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R Z2986 u62 62),(R (R Z7165 u44 44) u108 108),(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨(R u65 Z437 65),Z4294,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1298,(R Z5344 u103 103),Z1298,Z1298⟩,⟨Z2170,(R (R Z6756 u68 68) u82 82),Z2170,Z2170⟩,⟨(R u126 Z3218 126),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨Z693,(R Z4770 u90 90),Z693,Z693⟩,⟨Z1481,Z5665,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6886,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3451,Z7604,Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4950 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1821,Z6139,Z1821,Z1821⟩,⟨Z2664,Z7020,Z2664,Z2664⟩,⟨Z3665,Z7717,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3704,(R Z7751 u116 116),(R u65 Z25 65)⟩,⟨Z963,(R Z5038 u76 76),Z963,Z963⟩,⟨(R u38 Z1874 38),Z6256,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2744 113),(R (R Z7050 u82 82) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u38 Z263 38),(R Z3996 u90 90),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1111,Z5204,Z1111,Z1111⟩,⟨Z2074,(R Z6663 u116 116),Z2074,Z2074⟩,⟨(R u127 Z3049 127),(R Z7194 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z492,Z4476,Z492,Z492⟩,⟨Z1375,Z5397,Z1375,Z1375⟩,⟨(R Z2240 u108 108),(R Z6818 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7290 u82 82) u116 116),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z719,(R Z4819 u90 90),Z719,Z719⟩,⟨(R u126 Z1546 126),(R (R Z5829 u103 103) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u49 Z2522 49),(R (R Z6914 u82 82) u116 116),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3505,(R Z7640 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R Z7779 u116 116),(R u1 Z42 1)⟩,⟨Z985,Z5069,Z985,Z985⟩,⟨(R u38 Z1928 38),(R (R Z6475 u44 44) u108 108),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u127 (R u87 Z2850 87) 127),Z7114,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z300,(R (R Z4110 u76 76) u120 120),Z300,Z300⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5256,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2113,(R Z6719 u68 68),Z2113,Z2113⟩,⟨Z3101,(R Z7227 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4640 u103 103) u120 120),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u32 Z1401 32),(R Z5519 u90 90),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2345,(R (R (R Z6843 u44 44) u68 68) u108 108),Z2345,Z2345⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z7458 u116 116),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4890,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1752,(R (R Z5963 u68 68) u82 82),Z1752,Z1752⟩,⟨(R u49 Z2542 49),Z6972,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3579,(R (R Z7668 u44 44) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,Z7813,(R u65 Z130 65)⟩,⟨Z1048,(R (R Z5107 u90 90) u103 103),Z1048,Z1048⟩,⟨(R u38 Z1944 38),Z6548,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2946 113),Z7144,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z383,Z4238,Z383,Z383⟩,⟨(R Z1285 u90 90),(R Z5327 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2145,(R Z6740 u68 68),Z2145,Z2145⟩,⟨(R u127 Z3165 127),(R (R Z7245 u82 82) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4746 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5573 u90 90),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u126 Z2380 126),(R Z6868 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3357,Z7578,Z3357,Z3357⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4927 u76 76),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1788,Z6071,Z1788,Z1788⟩,⟨(R u49 Z2597 49),(R Z6998 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3637,Z7698,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3864,(R (R Z7844 u44 44) u108 108),(R u1 Z211 1)⟩,⟨Z1083,Z5173,Z1083,Z1083⟩,⟨Z2036,(R (R Z6611 u44 44) u108 108),Z2036,Z2036⟩,⟨(R Z2990 u62 62),Z7169,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4300,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1302,(R Z5349 u120 120),Z1302,Z1302⟩,⟨Z2180,(R (R (R Z6761 u68 68) u82 82) u116 116),Z2180,Z2180⟩,⟨(R u126 Z3222 126),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨Z697,Z4780,Z697,Z697⟩,⟨(R Z1494 u95 95),(R Z5763 u103 103),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2454,Z6892,Z2454,Z2454⟩,⟨Z3456,Z7614,Z3456,Z3456⟩⟩,⟨⟨Z886,(R (R Z4972 u76 76) u90 90),Z886,Z886⟩,⟨Z1828,(R (R Z6152 u44 44) u108 108),Z1828,Z1828⟩,⟨Z2669,(R (R Z7029 u44 44) u108 108),Z2669,Z2669⟩,⟨Z3675,(R (R (R Z7724 u44 44) u108 108) u116 116),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,Z7732,(R u1 Z5 1)⟩,⟨(R Z939 u23 23),(R (R Z4977 u76 76) u90 90),(R Z939 u23 23),(R Z939 u23 23)⟩,⟨(R Z1839 u44 44),(R Z6195 u82 82),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2706 49),Z7036,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1088 24),(R Z5184 u120 120),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u38 Z2041 38),Z6623,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u126 Z3002 126),(R Z7176 u82 82),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨Z459,Z4306,Z459,Z459⟩,⟨Z1307,Z5375,Z1307,Z1307⟩,⟨(R Z2185 u108 108),(R Z6777 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3227 126),(R (R Z7275 u82 82) u116 116),(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨Z706,Z4787,Z706,Z706⟩,⟨Z1500,(R Z5776 u120 120),Z1500,Z1500⟩,⟨Z2495,Z6900,Z2495,Z2495⟩,⟨Z3467,(R (R (R Z7624 u44 44) u108 108) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R (R (R Z7760 u44 44) u108 108) u116 116),(R u65 Z30 65)⟩,⟨Z973,(R (R Z5051 u76 76) u120 120),Z973,Z973⟩,⟨Z1885,Z6311,Z1885,Z1885⟩,⟨(R u38 Z2765 38),Z7097,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨Z281,(R Z4018 u103 103),Z281,Z281⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5225 u90 90),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z6679 u44 44) u108 108) u116 116),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u127 Z3061 127),(R Z7200 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4561,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1388 u95 95),Z5404,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2304,(R Z6825 u68 68),Z2304,Z2304⟩,⟨(R u127 Z3253 127),Z7346,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4835 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5843,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2528 113),Z6936,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3525,(R (R Z7647 u44 44) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R (R Z7789 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z990,Z5076,Z990,Z990⟩,⟨(R u38 Z1933 38),Z6507,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u24 Z2878 24),(R Z7125 u116 116),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z331 79),Z4126,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5288 u103 103),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2128,(R (R (R Z6726 u44 44) u68 68) u108 108),Z2128,Z2128⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R (R Z7233 u44 44) u82 82) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z586,(R Z4710 u120 120),Z586,Z586⟩,⟨Z1408,(R Z5544 u90 90),Z1408,Z1408⟩,⟨Z2352,(R Z6849 u68 68),Z2352,Z2352⟩,⟨Z3318,(R Z7471 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z751 79),(R Z4904 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1760 u102 102),(R (R (R Z6011 u44 44) u68 68) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2547 49),Z6980,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3613,(R (R (R Z7679 u44 44) u108 108) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z159,Z3829,(R (R (R Z7824 u44 44) u108 108) u116 116),Z159⟩,⟨Z1058,Z5115,Z1058,Z1058⟩,⟨Z1978,Z6563,Z1978,Z1978⟩,⟨(R u113 Z2956 113),Z7156,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z403 u88 88),Z4275,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1291,(R Z5334 u90 90),Z1291,Z1291⟩,⟨Z2156,(R Z6747 u68 68),Z2156,Z2156⟩,⟨(R u126 Z3211 126),(R Z7251 u82 82),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨Z669,Z4752,Z669,Z669⟩,⟨Z1464,(R Z5582 u90 90),Z1464,Z1464⟩,⟨(R u126 Z2390 126),(R (R (R Z6877 u44 44) u68 68) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3420,Z7586,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4938 u76 76) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1812 u103 103),Z6087,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2634 113),(R (R Z7011 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3645,Z7708,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,Z7741,(R u1 Z18 1)⟩,⟨(R u87 Z949 87),(R Z5014 u76 76),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z6207 u82 82),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u113 Z2727 113),(R Z7043 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1092 24),Z5195,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u38 Z2045 38),(R (R Z6636 u44 44) u108 108),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z3015 u90 90),(R (R (R Z7183 u44 44) u82 82) u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z471,(R Z4414 u90 90),Z471,Z471⟩,⟨Z1356,(R Z5379 u120 120),Z1356,Z1356⟩,⟨(R Z2212 u44 44),(R (R (R Z6788 u44 44) u68 68) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3233 63),(R Z7279 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z711,Z4793,Z711,Z711⟩,⟨Z1506,(R Z5786 u120 120),Z1506,Z1506⟩,⟨Z2504,(R Z6905 u82 82),Z2504,Z2504⟩,⟨Z3493,Z7632,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3722,(R Z7766 u116 116),Z35⟩,⟨Z978,(R Z5059 u90 90),Z978,Z978⟩,⟨(R (R Z1918 u102 102) u103 103),(R Z6339 u116 116),(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R u126 Z2797 126),(R (R Z7102 u44 44) u108 108),(R u126 Z2797 126),(R u126 Z2797 126)⟩⟩,⟨⟨Z290,Z4030,Z290,Z290⟩,⟨(R u87 Z1167 87),(R Z5233 u90 90),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2086,(R (R Z6687 u44 44) u108 108),Z2086,Z2086⟩,⟨Z3071,(R Z7218 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z519 15),Z4576,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1393 u95 95),(R Z5409 u120 120),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2326,(R Z6832 u68 68),Z2326,Z2326⟩,⟨(R u127 Z3260 127),(R (R Z7418 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4877 u103 103),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5857 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),(R Z6943 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3551,Z7653,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,(R Z7800 u116 116),(R u1 Z91 1)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),Z5082,(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨(R u38 Z1937 38),Z6519,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2920 49),Z7131,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z353,Z4162,Z353,Z353⟩,⟨Z1236,Z5299,Z1236,Z1236⟩,⟨Z2134,(R (R Z6731 u68 68) u82 82),Z2134,Z2134⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z7237 u82 82),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4734 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u32 Z1413 32),(R (R Z5562 u90 90) u103 103),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u38 Z2359 38),(R (R (R Z6858 u44 44) u68 68) u108 108),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3325,(R Z7486 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z759 15),(R Z4911 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1765,(R Z6028 u68 68),Z1765,Z1765⟩,⟨(R u49 Z2551 49),Z6988,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3617,Z7689,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z165,Z3848,(R Z7830 u116 116),Z165⟩,⟨Z1076,Z5134,Z1076,Z1076⟩,⟨Z2002,(R (R Z6583 u44 44) u108 108),Z2002,Z2002⟩,⟨Z2969,Z7162,Z2969,Z2969⟩⟩,⟨⟨(R u1 Z415 1),Z4286,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1295,(R Z5338 u90 90),Z1295,Z1295⟩,⟨Z2167,(R (R Z6752 u68 68) u82 82),Z2167,Z2167⟩,⟨(R u126 Z3215 126),(R Z7255 u82 82),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨Z690,(R Z4765 u120 120),Z690,Z690⟩,⟨(R Z1471 u31 31),Z5643,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6882 u68 68) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3436,Z7596,Z3436,Z3436⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4945 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1817 u103 103),Z6123,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2652,(R (R Z7017 u44 44) u108 108),Z2652,Z2652⟩,⟨Z3654,Z7714,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3699,Z7746,(R u65 Z22 65)⟩,⟨(R u87 Z960 87),(R (R Z5032 u76 76) u103 103),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R (R (R Z1870 u68 68) u108 108) u116 116),(R Z6219 u82 82),(R (R (R Z1870 u68 68) u108 108) u116 116),(R (R (R Z1870 u68 68) u108 108) u116 116)⟩,⟨(R u113 Z2738 113),(R Z7047 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3987,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1096,Z5201,Z1096,Z1096⟩,⟨Z2049,(R (R Z6656 u44 44) u108 108),Z2049,Z2049⟩,⟨(R u63 Z3035 63),(R Z7191 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z480,Z4442,Z480,Z480⟩,⟨(R Z1366 u31 31),(R Z5393 u103 103),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2236 u108 108),(R (R (R Z6813 u44 44) u68 68) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3238 63),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z716,(R Z4814 u90 90),Z716,Z716⟩,⟨(R Z1525 u62 62),(R Z5823 u103 103),(R Z1525 u62 62),(R Z1525 u62 62)⟩,⟨(R u49 Z2511 49),(R Z6910 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3500,Z7636,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,(R (R Z7771 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u24 Z982 24),Z5066,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u38 Z1925 38),(R (R Z6432 u44 44) u108 108),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u63 Z2811 63),Z7107,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z297 u102 102),Z4044,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),Z5251,(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2108,(R Z6713 u68 68),Z2108,Z2108⟩,⟨(R Z3095 u44 44),(R (R Z7224 u82 82) u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4634 u103 103),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1398,(R Z5514 u90 90),Z1398,Z1398⟩,⟨Z2330,(R Z6839 u68 68),Z2330,Z2330⟩,⟨(R u63 (R u32 Z3271 32) 63),(R (R Z7439 u44 44) u108 108),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4883,(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u38 Z1723 38),(R Z5869 u120 120),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2538 113),(R (R Z6966 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3572,(R (R Z7662 u44 44) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3794,(R (R (R Z7809 u44 44) u108 108) u116 116),(R u65 Z127 65)⟩,⟨(R Z1044 u23 23),(R Z5102 u90 90),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u38 Z1941 38),Z6540,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2932 49),Z7136,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z366,Z4190,Z366,Z366⟩,⟨Z1280,(R Z5307 u120 120),Z1280,Z1280⟩,⟨Z2142,(R Z6736 u68 68),Z2142,Z2142⟩,⟨(R u127 Z3162 127),(R Z7241 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4741 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5568 u90 90),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2375,(R (R (R Z6864 u44 44) u68 68) u108 108),Z2375,Z2375⟩,⟨Z3351,Z7574,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z763 15),(R Z4921 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1785,Z6043,Z1785,Z1785⟩,⟨(R (R Z2593 u82 82) u116 116),Z6994,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3632,(R Z7694 u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3860,(R (R Z7835 u44 44) u108 108),(R u1 Z201 1)⟩,⟨(R u24 Z1080 24),(R Z5154 u120 120),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u38 Z2033 38),Z6603,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R Z2987 u62 62),(R (R Z7166 u44 44) u108 108),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨(R u65 Z440 65),Z4297,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1299,Z5345,Z1299,Z1299⟩,⟨Z2171,(R (R Z6757 u68 68) u82 82),Z2171,Z2171⟩,⟨(R u126 Z3219 126),(R Z7263 u82 82),(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨Z694,Z4774,Z694,Z694⟩,⟨Z1482,(R Z5669 u120 120),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6888,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3452,(R (R Z7607 u44 44) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4966 u76 76) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1822,Z6143,Z1822,Z1822⟩,⟨Z2665,(R (R Z7022 u44 44) u108 108),Z2665,Z2665⟩,⟨Z3666,(R (R Z7718 u44 44) u108 108),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3706,Z7752,(R u65 Z26 65)⟩,⟨Z967,(R (R Z5039 u76 76) u120 120),Z967,Z967⟩,⟨(R u38 Z1875 38),Z6264,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2745 113),(R Z7051 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u38 Z267 38),Z3998,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1112,(R Z5205 u120 120),Z1112,Z1112⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z6667,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u127 Z3050 127),(R Z7195 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z503,(R Z4482 u103 103),Z503,Z503⟩,⟨Z1376,Z5399,Z1376,Z1376⟩,⟨Z2241,(R Z6819 u68 68),Z2241,Z2241⟩,⟨(R u127 Z3248 127),(R (R Z7291 u82 82) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z720,(R Z4822 u90 90),Z720,Z720⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5832 u103 103) u120 120),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u49 Z2524 49),(R Z6915 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,Z7641,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,Z7780,(R u1 Z43 1)⟩,⟨Z986,(R Z5070 u120 120),Z986,Z986⟩,⟨(R u38 Z1929 38),Z6495,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u24 Z2866 24),Z7117,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4112 u76 76) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5269 u103 103),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2115,(R Z6721 u68 68),Z2115,Z2115⟩,⟨Z3110,(R Z7228 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R Z562 u76 76),(R Z4664 u120 120),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1404,(R Z5522 u90 90),Z1404,Z1404⟩,⟨Z2347,(R (R Z6845 u68 68) u116 116),Z2347,Z2347⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7459,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4891 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1753,(R Z5991 u68 68),Z1753,Z1753⟩,⟨(R u49 Z2543 49),Z6974,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3589,(R Z7670 u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3811,(R Z7815 u116 116),(R Z139 u68 68)⟩,⟨(R u87 Z1051 87),(R Z5110 u90 90),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨(R u38 Z1946 38),(R (R Z6551 u44 44) u108 108),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u113 Z2947 113),(R (R Z7147 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z394,(R Z4242 u120 120),Z394,Z394⟩,⟨(R Z1286 u90 90),(R Z5328 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2146,(R (R (R Z6743 u44 44) u68 68) u108 108),Z2146,Z2146⟩,⟨(R u127 Z3166 127),(R Z7246 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4747 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z5577 u90 90),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2381,(R (R (R Z6869 u44 44) u68 68) u108 108),Z2381,Z2381⟩,⟨Z3359,Z7580,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z767 15),(R Z4930 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1789,Z6076,Z1789,Z1789⟩,⟨(R u49 Z2598 49),Z6999,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3639,(R (R Z7700 u44 44) u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3866,(R (R Z7845 u44 44) u108 108),(R u1 Z212 1)⟩,⟨Z1084,Z5174,Z1084,Z1084⟩,⟨Z2037,(R (R Z6612 u44 44) u108 108),Z2037,Z2037⟩,⟨(R Z2991 u62 62),(R Z7170 u116 116),(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4301 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1303,Z5350,Z1303,Z1303⟩,⟨Z2181,(R (R Z6762 u68 68) u82 82),Z2181,Z2181⟩,⟨(R u126 Z3223 126),(R Z7268 u82 82),(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨Z702,(R Z4781 u120 120),Z702,Z702⟩,⟨(R Z1495 u95 95),(R Z5764 u103 103),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R Z2476 u44 44),Z6893,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3460,Z7616,Z3460,Z3460⟩⟩,⟨⟨Z887,(R (R Z4973 u76 76) u90 90),Z887,Z887⟩,⟨Z1830,(R Z6159 u116 116),Z1830,Z1830⟩,⟨Z2670,(R (R Z7030 u44 44) u108 108),Z2670,Z2670⟩,⟨Z3677,(R (R Z7725 u44 44) u108 108),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3686,Z7734,(R u1 Z8 1)⟩,⟨(R Z940 u23 23),(R Z4984 u76 76),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R Z1840 u44 44),(R Z6196 u82 82),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2707 49),(R Z7040 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3882,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1089 24),(R Z5187 u120 120),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨(R u38 Z2042 38),Z6624,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u126 Z3003 126),(R Z7177 u82 82),(R u126 Z3003 126),(R u126 Z3003 126)⟩⟩,⟨⟨Z460,Z4308,Z460,Z460⟩,⟨Z1308,Z5376,Z1308,Z1308⟩,⟨(R Z2186 u108 108),(R Z6783 u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z3228 126),(R Z7276 u82 82),(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨Z708,Z4789,Z708,Z708⟩,⟨(R u32 Z1501 32),Z5779,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2501 u108 108),(R Z6901 u82 82),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3488,(R (R Z7625 u44 44) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R (R Z7761 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z974,(R Z5052 u76 76),Z974,Z974⟩,⟨Z1887,Z6323,Z1887,Z1887⟩,⟨(R u38 Z2769 38),Z7098,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z284,(R Z4020 u103 103),Z284,Z284⟩,⟨(R Z1126 u88 88),(R Z5228 u90 90),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R (R Z6680 u44 44) u108 108) u116 116),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u127 Z3062 127),(R Z7215 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4564,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R Z1389 u95 95),(R Z5405 u120 120),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2317,(R (R Z6826 u68 68) u116 116),Z2317,Z2317⟩,⟨(R u127 Z3254 127),Z7351,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4839,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5847 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2529 113),Z6938,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3531,Z7648,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R (R Z7790 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z5078,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u38 Z1934 38),Z6511,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2880,Z7126,Z2880,Z2880⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z4128,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R (R Z5289 u103 103) u120 120),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2130,(R Z6727 u68 68),Z2130,Z2130⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z7234 u82 82),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4712 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1410,(R Z5547 u90 90),Z1410,Z1410⟩,⟨(R u38 Z2353 38),(R (R (R Z6851 u44 44) u68 68) u108 108),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3320,Z7472,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z755 79),(R Z4905 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1761 u102 102),(R (R (R Z6012 u44 44) u68 68) u108 108),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2548 49),Z6982,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3614,(R (R Z7680 u44 44) u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z160,Z3830,(R (R Z7825 u44 44) u108 108),Z160⟩,⟨(R u87 Z1063 87),(R Z5124 u120 120),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z1998,Z6564,Z1998,Z1998⟩,⟨(R u113 Z2958 113),Z7157,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z4276,(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1292,(R Z5335 u90 90),Z1292,Z1292⟩,⟨(R Z2157 u44 44),(R (R Z6748 u68 68) u82 82),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 Z3212 126),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨Z671,(R Z4754 u90 90),Z671,Z671⟩,⟨Z1465,(R (R Z5584 u90 90) u120 120),Z1465,Z1465⟩,⟨(R u126 Z2393 126),(R (R Z6878 u68 68) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3432,Z7587,Z3432,Z3432⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4939 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1813 u103 103),Z6095,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2635 113),Z7012,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3647,Z7710,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3694,(R (R Z7743 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u87 Z950 87),(R (R Z5018 u76 76) u120 120),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R (R Z1867 u68 68) u116 116),(R Z6211 u82 82),(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨(R u113 Z2731 113),(R Z7044 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3976 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1093,Z5196,Z1093,Z1093⟩,⟨(R u38 Z2046 38),Z6639,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3018,(R (R Z7185 u82 82) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z472,(R Z4416 u90 90),Z472,Z472⟩,⟨(R Z1362 u31 31),Z5380,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R Z2214 u44 44),(R (R Z6790 u68 68) u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3234 63),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z712,Z4795,Z712,Z712⟩,⟨(R u32 Z1511 32),(R Z5819 u103 103),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2505 u108 108),(R Z6906 u82 82),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3495,Z7633,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3724,(R Z7767 u116 116),(R u1 Z36 1)⟩,⟨Z979,Z5060,Z979,Z979⟩,⟨(R (R Z1919 u102 102) u103 103),Z6411,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R (R Z2802 u102 102) u120 120),(R Z7104 u116 116),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨Z294,Z4034,Z294,Z294⟩,⟨(R u87 Z1168 87),(R Z5244 u120 120),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2104,(R (R Z6688 u44 44) u108 108),Z2104,Z2104⟩,⟨Z3080,(R Z7219 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z525 15),(R Z4580 u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1394,(R Z5412 u120 120),Z1394,Z1394⟩,⟨Z2327,(R (R (R Z6834 u44 44) u68 68) u108 108),Z2327,Z2327⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7427,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4878 u103 103),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5863 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),Z6944,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3553,(R (R Z7655 u44 44) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,Z7801,(R u1 Z92 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),Z5084,(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨(R u38 Z1938 38),Z6535,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u49 Z2921 49),(R (R Z7132 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u24 Z356 24),Z4166,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1260,(R Z5300 u120 120),Z1260,Z1260⟩,⟨Z2135,(R Z6732 u68 68),Z2135,Z2135⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z7238 u82 82),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4735 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1414,(R (R (R Z5563 u90 90) u103 103) u120 120),Z1414,Z1414⟩,⟨Z2361,(R (R Z6860 u68 68) u116 116),Z2361,Z2361⟩,⟨Z3326,Z7567,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z760 15),(R Z4917 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1770,Z6031,Z1770,Z1770⟩,⟨(R u113 Z2572 113),Z6990,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3618,Z7690,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z167,Z3849,(R Z7831 u116 116),Z167⟩,⟨(R u24 Z1077 24),(R Z5135 u120 120),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2030,(R (R Z6584 u44 44) u108 108),Z2030,Z2030⟩,⟨Z2981,(R (R Z7163 u44 44) u108 108),Z2981,Z2981⟩⟩,⟨⟨(R u1 Z426 1),Z4288,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1296,Z5340,Z1296,Z1296⟩,⟨Z2168,(R (R Z6753 u68 68) u82 82),Z2168,Z2168⟩,⟨(R u126 Z3216 126),(R Z7256 u82 82),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨Z691,Z4766,Z691,Z691⟩,⟨Z1478,(R Z5647 u120 120),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6883 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3437,(R (R Z7600 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4948 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1818,Z6131,Z1818,Z1818⟩,⟨Z2658,Z7018,Z2658,Z2658⟩,⟨Z3656,(R Z7715 u116 116),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3701,(R (R Z7749 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u87 Z961 87),(R (R (R Z5033 u76 76) u103 103) u120 120),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1871,(R Z6220 u82 82),Z1871,Z1871⟩,⟨(R u113 Z2739 113),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3988,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1101,Z5202,Z1101,Z1101⟩,⟨Z2050,Z6659,Z2050,Z2050⟩,⟨(R u63 Z3037 63),(R Z7192 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z483,(R Z4458 u120 120),Z483,Z483⟩,⟨Z1369,(R (R Z5394 u103 103) u120 120),Z1369,Z1369⟩,⟨(R Z2237 u108 108),(R (R Z6815 u68 68) u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3241 63),(R (R Z7287 u82 82) u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z717,(R Z4816 u90 90),Z717,Z717⟩,⟨(R u126 Z1535 126),(R Z5824 u103 103),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u49 Z2514 49),(R (R (R Z6912 u44 44) u82 82) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3501,(R (R Z7638 u44 44) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,Z7774,(R u1 Z40 1)⟩,⟨(R u24 Z983 24),Z5067,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u38 Z1926 38),Z6455,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u63 Z2814 63),Z7111,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4058 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),Z5254,(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2110,(R (R Z6714 u68 68) u82 82),Z2110,Z2110⟩,⟨(R Z3096 u44 44),(R Z7225 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4636 u103 103),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u32 Z1399 32),(R Z5517 u90 90),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2342,(R Z6840 u68 68),Z2342,Z2342⟩,⟨(R u63 Z3272 63),Z7440,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4886 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1730 38),(R Z5955 u68 68),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2540 113),Z6967,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3575,Z7663,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R (R Z7810 u44 44) u108 108),(R u65 Z128 65)⟩,⟨(R Z1045 u23 23),(R Z5103 u90 90),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨(R u38 Z1942 38),Z6543,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2940 113),Z7137,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u24 Z369 24),Z4192,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1282 u90 90),Z5308,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2143,(R Z6737 u68 68),Z2143,Z2143⟩,⟨(R u127 Z3163 127),(R (R (R Z7243 u44 44) u82 82) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4743 u76 76) u103 103),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R Z5569 u90 90) u120 120),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u126 Z2377 126),(R (R Z6866 u68 68) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3352,(R Z7575 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R (R Z4923 u76 76) u90 90),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1786,Z6059,Z1786,Z1786⟩,⟨Z2594,(R (R Z6996 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3633,Z7695,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3861,(R (R Z7836 u44 44) u108 108),(R u1 Z206 1)⟩,⟨Z1081,(R Z5168 u103 103),Z1081,Z1081⟩,⟨(R u38 Z2034 38),Z6607,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z2988 u62 62),(R Z7167 u116 116),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u65 Z441 65),Z4298,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1300,Z5346,Z1300,Z1300⟩,⟨Z2172,(R (R (R (R Z6759 u44 44) u68 68) u82 82) u108 108),Z2172,Z2172⟩,⟨(R u126 Z3220 126),(R Z7264 u82 82),(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨Z695,Z4777,Z695,Z695⟩,⟨Z1490,(R Z5690 u120 120),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6889,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3454,Z7608,Z3454,Z3454⟩⟩,⟨⟨Z875,(R (R Z4969 u76 76) u90 90),Z875,Z875⟩,⟨Z1824,Z6147,Z1824,Z1824⟩,⟨Z2666,(R (R Z7027 u44 44) u108 108),Z2666,Z2666⟩,⟨Z3670,Z7722,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3708,Z7753,(R u65 Z27 65)⟩,⟨Z970,(R Z5040 u76 76),Z970,Z970⟩,⟨(R u38 Z1879 38),(R (R Z6275 u44 44) u108 108),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2750,(R Z7052 u82 82),Z2750,Z2750⟩⟩,⟨⟨Z268,Z4000,Z268,Z268⟩,⟨Z1122,Z5206,Z1122,Z1122⟩,⟨(R (R Z2078 u102 102) u103 103),Z6672,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u127 Z3051 127),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4490,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1381,(R Z5400 u120 120),Z1381,Z1381⟩,⟨Z2295,(R Z6821 u68 68),Z2295,Z2295⟩,⟨(R u127 Z3249 127),(R Z7292 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z721,(R (R Z4823 u90 90) u120 120),Z721,Z721⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5833 u103 103),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u113 Z2525 113),(R Z6916 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3517,Z7642,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,Z7781,(R u1 Z44 1)⟩,⟨(R u24 Z987 24),Z5071,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u38 Z1930 38),Z6496,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2871,Z7118,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z315 15),Z4121,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5273,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2121,(R Z6722 u68 68),Z2121,Z2121⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7229 u82 82),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z567,(R Z4682 u120 120),Z567,Z567⟩,⟨(R u32 Z1405 32),(R Z5528 u90 90),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2348,(R Z6846 u68 68),Z2348,Z2348⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7461,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4895 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1754,(R Z5995 u68 68),Z1754,Z1754⟩,⟨(R u49 Z2544 49),Z6975,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3593,Z7672,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z150,Z3813,(R (R Z7818 u44 44) u108 108),Z150⟩,⟨(R u87 Z1052 87),(R Z5111 u90 90),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨(R u38 Z1947 38),(R (R Z6552 u44 44) u108 108),(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u113 Z2952 113),Z7151,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4260 u90 90),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1287,(R Z5330 u90 90),Z1287,Z1287⟩,⟨Z2153,(R Z6744 u68 68),Z2153,Z2153⟩,⟨(R u126 Z3208 126),(R Z7247 u82 82),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4748 u76 76) u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1447,(R (R Z5578 u90 90) u120 120),Z1447,Z1447⟩,⟨(R u126 Z2384 126),(R (R (R Z6874 u44 44) u68 68) u108 108),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3375,Z7581,Z3375,Z3375⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4933 u76 76),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1791,Z6079,Z1791,Z1791⟩,⟨(R u49 Z2610 49),(R (R Z7004 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3641,Z7703,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3868,(R (R (R Z7846 u44 44) u108 108) u116 116),(R u1 Z213 1)⟩,⟨Z1085,(R Z5175 u120 120),Z1085,Z1085⟩,⟨Z2038,Z6615,Z2038,Z2038⟩,⟨(R u126 Z2992 126),(R Z7171 u116 116),(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4302 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1304,(R Z5360 u120 120),Z1304,Z1304⟩,⟨Z2182,(R (R Z6763 u68 68) u82 82),Z2182,Z2182⟩,⟨(R u126 Z3224 126),(R Z7270 u82 82),(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨Z703,Z4782,Z703,Z703⟩,⟨(R Z1496 u95 95),(R (R Z5765 u103 103) u120 120),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2477 u44 44),(R (R Z6896 u44 44) u108 108),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3462,Z7617,Z3462,Z3462⟩⟩,⟨⟨Z888,(R (R Z4974 u76 76) u90 90),Z888,Z888⟩,⟨Z1831,Z6163,Z1831,Z1831⟩,⟨Z2671,Z7032,Z2671,Z2671⟩,⟨Z3680,(R (R Z7726 u44 44) u108 108),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3688,(R (R Z7736 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z941,(R (R Z4988 u76 76) u120 120),Z941,Z941⟩,⟨Z1845,(R Z6203 u82 82),Z1845,Z1845⟩,⟨(R u49 Z2717 49),(R Z7041 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3883,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1090 24),(R Z5190 u120 120),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u38 Z2043 38),Z6631,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z3005,(R Z7178 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z463,(R Z4393 u90 90),Z463,Z463⟩,⟨Z1341,Z5377,Z1341,Z1341⟩,⟨(R Z2188 u108 108),(R Z6784 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3229 126),(R Z7277 u82 82),(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨Z709,(R Z4791 u103 103),Z709,Z709⟩,⟨(R u32 Z1502 32),(R Z5780 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2502 u108 108),(R Z6902 u82 82),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3489,(R (R Z7626 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R (R Z7762 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u24 Z976 24),(R (R Z5054 u76 76) u120 120),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1897,(R (R Z6331 u44 44) u108 108),Z1897,Z1897⟩,⟨(R Z2775 u62 62),Z7099,(R Z2775 u62 62),(R Z2775 u62 62)⟩⟩,⟨⟨Z285,Z4022,Z285,Z285⟩,⟨(R Z1127 u82 82),(R Z5231 u90 90),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2083,(R (R Z6683 u44 44) u108 108),Z2083,Z2083⟩,⟨(R u127 Z3063 127),(R Z7216 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4568,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R Z1390 u95 95),Z5406,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2318,(R Z6827 u68 68),Z2318,Z2318⟩,⟨(R u127 Z3255 127),Z7371,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4846 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5850 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2530 113),Z6939,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3545,(R Z7649 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z88,Z3767,(R (R Z7798 u44 44) u108 108),Z88⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z5080 u103 103),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u38 Z1935 38),(R (R Z6515 u44 44) u108 108),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2912,Z7127,Z2912,Z2912⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z4152,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u24 (R Z1205 u23 23) 24),Z5294,(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨Z2131,(R (R Z6728 u68 68) u116 116),Z2131,Z2131⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7235 u82 82) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4724 u120 120),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u32 Z1411 32),(R (R Z5548 u90 90) u120 120),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2355,(R (R Z6853 u68 68) u116 116),Z2355,Z2355⟩,⟨Z3322,(R (R (R Z7480 u44 44) u108 108) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z4907 u76 76) u90 90),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1762,(R Z6015 u68 68),Z1762,Z1762⟩,⟨(R u49 Z2549 49),Z6984,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3615,(R (R Z7681 u44 44) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z161,Z3842,(R (R Z7826 u44 44) u108 108),Z161⟩,⟨(R u87 Z1064 87),Z5128,(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z1999,Z6572,Z1999,Z1999⟩,⟨Z2961,(R (R Z7158 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z406,(R Z4282 u103 103),Z406,Z406⟩,⟨Z1293,(R Z5336 u90 90),Z1293,Z1293⟩,⟨(R Z2159 u44 44),(R (R Z6749 u68 68) u82 82),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 Z3213 126),(R Z7253 u82 82),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨Z688,Z4758,Z688,Z688⟩,⟨(R Z1468 u31 31),(R Z5614 u120 120),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R Z2396 u102 102),(R Z6879 u68 68),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3433,Z7590,Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4942 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1814 u103 103),(R Z6103 u82 82),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2636 113),(R Z7013 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3649,Z7711,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,Z7744,(R u65 Z20 65)⟩,⟨Z951,(R Z5019 u76 76),Z951,Z951⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z6215 u44 44) u82 82) u108 108),(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u113 Z2732 113),(R Z7045 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3978,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1094,Z5198,Z1094,Z1094⟩,⟨Z2047,(R Z6643 u116 116),Z2047,Z2047⟩,⟨(R u63 Z3024 63),(R Z7186 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z475,Z4432,Z475,Z475⟩,⟨(R Z1363 u31 31),(R Z5390 u103 103),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2229,(R Z6791 u68 68),Z2229,Z2229⟩,⟨(R u63 Z3235 63),(R (R (R (R Z7284 u44 44) u82 82) u108 108) u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z714,(R Z4796 u120 120),Z714,Z714⟩,⟨(R u32 Z1512 32),(R (R Z5820 u103 103) u120 120),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u49 Z2509 49),(R Z6907 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3496,Z7634,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,Z7769,(R u1 Z37 1)⟩,⟨Z980,Z5061,Z980,Z980⟩,⟨(R (R Z1920 u102 102) u103 103),Z6420,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2806,Z7105,Z2806,Z2806⟩⟩,⟨⟨(R Z295 u102 102),(R Z4038 u120 120),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z5245,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2105,Z6695,Z2105,Z2105⟩,⟨Z3086,(R Z7220 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z531 15),(R Z4622 u103 103),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u32 Z1395 32),Z5413,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2328,(R (R Z6836 u68 68) u116 116),Z2328,Z2328⟩,⟨(R u63 Z3269 63),(R (R Z7429 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4879 u103 103),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5864,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2536 113),Z6960,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3555,Z7658,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,(R (R Z7803 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R Z5085 u120 120),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R u38 Z1939 38),Z6536,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u49 Z2926 49),Z7133,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4178 u120 120),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1273,Z5303,Z1273,Z1273⟩,⟨Z2136,(R Z6733 u68 68),Z2136,Z2136⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z7239 u82 82),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4737 u76 76) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1429,(R (R Z5564 u90 90) u103 103),Z1429,Z1429⟩,⟨(R u38 Z2363 38),(R Z6861 u68 68),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3327,Z7571,Z3327,Z3327⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R (R Z4918 u76 76) u120 120),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1782,(R Z6035 u82 82),Z1782,Z1782⟩,⟨(R u113 Z2573 113),Z6991,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3619,(R (R Z7692 u44 44) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z194,Z3854,(R (R Z7833 u44 44) u108 108),Z194⟩,⟨(R u24 Z1078 24),(R Z5149 u103 103),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u38 Z2031 38),Z6588,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2985,(R (R (R Z7164 u44 44) u108 108) u116 116),Z2985,Z2985⟩⟩,⟨⟨(R u65 Z434 65),Z4292,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1297,Z5342,Z1297,Z1297⟩,⟨Z2169,(R (R Z6754 u68 68) u82 82),Z2169,Z2169⟩,⟨(R u126 Z3217 126),(R Z7257 u82 82),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨Z692,Z4768,Z692,Z692⟩,⟨Z1479,(R Z5650 u120 120),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6884 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3439,Z7601,Z3439,Z3439⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4949 u76 76) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1819,Z6135,Z1819,Z1819⟩,⟨Z2661,(R Z7019 u116 116),Z2661,Z2661⟩,⟨Z3661,Z7716,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3703,Z7750,(R u65 Z24 65)⟩,⟨(R u87 Z962 87),(R (R Z5034 u76 76) u103 103),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨(R u38 Z1873 38),(R (R Z6223 u82 82) u116 116),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2743 113),(R Z7049 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u38 Z262 38),(R Z3994 u90 90),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1110,Z5203,Z1110,Z1110⟩,⟨Z2055,Z6660,Z2055,Z2055⟩,⟨(R u127 Z3045 127),(R Z7193 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z484,(R Z4460 u120 120),Z484,Z484⟩,⟨Z1371,(R Z5395 u103 103),Z1371,Z1371⟩,⟨(R Z2238 u108 108),(R Z6817 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3242 63),(R Z7288 u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z718,(R (R Z4818 u90 90) u103 103),Z718,Z718⟩,⟨(R u126 Z1536 126),(R Z5828 u103 103),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u49 Z2518 49),(R Z6913 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3503,Z7639,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R (R Z7777 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z984,Z5068,Z984,Z984⟩,⟨(R u38 Z1927 38),Z6464,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 (R u87 Z2847 87) 127),(R (R Z7113 u44 44) u108 108),(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4060 u76 76),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z5255 u120 120),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2112,(R Z6716 u68 68),Z2112,Z2112⟩,⟨(R Z3097 u44 44),(R Z7226 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4638 u103 103) u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u32 Z1400 32),(R (R Z5518 u90 90) u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2344,(R Z6841 u68 68),Z2344,Z2344⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7442,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4887,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1736,(R Z5959 u68 68),Z1736,Z1736⟩,⟨Z2541,Z6971,Z2541,Z2541⟩,⟨Z3578,Z7665,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3800,(R (R Z7811 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R Z1046 u23 23),(R Z5105 u90 90),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u38 Z1943 38),Z6547,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2943 113),(R (R Z7140 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u24 Z372 24),Z4216,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1283 u90 90),(R Z5310 u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2144,(R Z6738 u68 68),Z2144,Z2144⟩,⟨(R u127 Z3164 127),(R Z7244 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4744 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z5570 u90 90),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2378,(R Z6867 u68 68),Z2378,Z2378⟩,⟨Z3355,Z7577,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z765 15),(R Z4924 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1787,Z6063,Z1787,Z1787⟩,⟨(R u49 Z2596 49),Z6997,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3635,Z7696,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3863,(R (R (R Z7843 u44 44) u108 108) u116 116),(R u1 Z207 1)⟩,⟨Z1082,(R (R Z5169 u103 103) u120 120),Z1082,Z1082⟩,⟨Z2035,Z6608,Z2035,Z2035⟩,⟨Z2989,Z7168,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z446 65),Z4299,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1301,Z5348,Z1301,Z1301⟩,⟨Z2179,(R (R Z6760 u68 68) u82 82),Z2179,Z2179⟩,⟨(R u126 Z3221 126),(R Z7266 u82 82),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨Z696,Z4779,Z696,Z696⟩,⟨Z1491,(R Z5702 u120 120),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6890,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3455,(R (R Z7613 u44 44) u108 108),Z3455,Z3455⟩⟩,⟨⟨Z885,(R (R (R Z4971 u76 76) u90 90) u103 103),Z885,Z885⟩,⟨Z1825,(R (R Z6151 u44 44) u108 108),Z1825,Z1825⟩,⟨Z2667,(R (R (R Z7028 u44 44) u108 108) u116 116),Z2667,Z2667⟩,⟨Z3672,(R (R Z7723 u44 44) u108 108),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3710,(R (R Z7754 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u24 Z971 24),(R Z5047 u76 76),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u38 Z1880 38),(R (R Z6276 u44 44) u108 108),(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2753,Z7095,Z2753,Z2753⟩⟩,⟨⟨Z275,Z4002,Z275,Z275⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5222 u90 90),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R Z6675 u44 44) u108 108),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u127 Z3056 127),(R Z7198 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4502 u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1382,Z5401,Z1382,Z1382⟩,⟨Z2300,(R Z6822 u68 68),Z2300,Z2300⟩,⟨(R u127 Z3250 127),(R (R Z7338 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z722,(R Z4824 u90 90),Z722,Z722⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5835 u103 103) u120 120),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2526 113),(R (R Z6927 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3519,Z7644,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R (R Z7787 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u24 Z988 24),(R Z5074 u90 90),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u38 Z1931 38),Z6503,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u24 Z2872 24),Z7121,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u15 Z318 15),Z4122,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 Z1198 24),(R Z5274 u120 120),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2122,(R Z6723 u68 68),Z2122,Z2122⟩,⟨(R Z3119 u116 116),(R Z7230 u82 82),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z576,(R Z4684 u120 120),Z576,Z576⟩,⟨(R u32 Z1406 32),(R (R Z5529 u90 90) u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2349,(R Z6847 u68 68),Z2349,Z2349⟩,⟨(R u127 Z3296 127),Z7462,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4898 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1758,(R Z6007 u68 68),Z1758,Z1758⟩,⟨(R u49 Z2545 49),(R (R Z6977 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3595,(R (R Z7673 u44 44) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z156,Z3823,(R Z7820 u116 116),Z156⟩,⟨(R u87 Z1053 87),(R (R Z5112 u90 90) u120 120),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨(R u38 Z1948 38),Z6555,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u113 Z2953 113),(R (R Z7153 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z401 u68 68),Z4264,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1289,(R (R Z5332 u90 90) u103 103),Z1289,Z1289⟩,⟨Z2154,(R (R Z6745 u68 68) u116 116),Z2154,Z2154⟩,⟨(R u126 Z3209 126),(R Z7249 u82 82),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4749 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1452,(R Z5579 u90 90),Z1452,Z1452⟩,⟨(R u126 Z2386 126),(R (R (R (R Z6875 u44 44) u68 68) u108 108) u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3417,(R (R Z7583 u44 44) u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4934 u76 76) u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1799,(R (R Z6083 u44 44) u108 108),Z1799,Z1799⟩,⟨(R u113 Z2632 113),Z7009,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3642,Z7705,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3875,(R (R (R Z7847 u44 44) u108 108) u116 116),(R u65 Z221 65)⟩,⟨Z1086,Z5176,Z1086,Z1086⟩,⟨Z2039,Z6616,Z2039,Z2039⟩,⟨Z2994,Z7172,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z452 65),(R Z4303 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1305,Z5361,Z1305,Z1305⟩,⟨(R Z2183 u108 108),(R Z6767 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3225 126),(R (R (R Z7273 u44 44) u82 82) u108 108),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨Z704,(R Z4785 u90 90),Z704,Z704⟩,⟨(R Z1497 u95 95),(R Z5771 u120 120),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2478,(R Z6898 u116 116),Z2478,Z2478⟩,⟨Z3463,(R (R Z7618 u44 44) u108 108),Z3463,Z3463⟩⟩,⟨⟨Z889,(R (R Z4975 u76 76) u90 90),Z889,Z889⟩,⟨Z1834,(R Z6175 u82 82),Z1834,Z1834⟩,⟨Z2673,Z7033,Z2673,Z2673⟩,⟨Z3682,Z7728,Z3682,Z3682⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29309 ok29309)
