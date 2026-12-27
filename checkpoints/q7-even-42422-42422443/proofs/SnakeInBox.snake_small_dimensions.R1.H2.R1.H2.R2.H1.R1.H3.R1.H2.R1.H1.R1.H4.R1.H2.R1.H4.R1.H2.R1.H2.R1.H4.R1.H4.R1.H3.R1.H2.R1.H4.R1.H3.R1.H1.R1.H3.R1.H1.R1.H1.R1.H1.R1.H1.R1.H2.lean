import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s36714 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162451) (lf 909818389160493094) (lf 90117)) (node (lf 1826959) (lf 864770297587499024) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 864790088797028392) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9298240007368016167116) (lf 12819300408) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5033271307) (lf 3383707) (lf 5033271307) (lf 5033271307)) (node (lf 25841409253391) (lf 7084387473004291375120) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 981894681607225390) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 14965997636) (lf 16577781975) (lf 16577781975))) (node (node (lf 720655664502898824) (lf 963859940924637212) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93694038668630720082395158) (lf 112161863352344) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605853) (lf 981894682144096310) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 115458116829196) (lf 2105591) (lf 2105591))) (node (node (lf 1946378259) (lf 1080966176089964602) (lf 1946378259) (lf 1946378259)) (node (lf 1126004372998013082) (lf 864776894657396764) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16577781959) (lf 117661436018774) (lf 16577781959) (lf 16577781959)) (node (lf 3375389) (lf 111062083518506) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3244381) (lf 101159633649720) (lf 1204363)) (node (lf 105563922071696) (lf 7600761199080276983824) (lf 105563922071696) (lf 105563922071696)) (node (lf 120410282221707) (lf 1080966172666970152) (lf 120410282221707) (lf 120410282221707)) (node (lf 8855513644349823500462) (lf 14967079004) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887580933094851559428) (lf 837759150552727568) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1974447) (lf 981894679593959440) (lf 1974447) (lf 1974447)) (node (lf 65426915254355) (lf 8855256909476329340980) (lf 65426915254355) (lf 65426915254355)) (node (lf 140754200477928) (lf 122610311200856) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 12013756563) (lf 117658683621416) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 109963377033240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827023) (lf 918839889582620730) (lf 1827023) (lf 1827023)) (node (lf 8658067569) (lf 828739305035202572) (lf 8658067569) (lf 8658067569))) (node (node (lf 15944730714125) (lf 1116999922857476160) (lf 15944730714125) (lf 15944730714125)) (node (lf 516151) (lf 918833290499489820) (lf 516151) (lf 516151)) (node (lf 136904835899593) (lf 1117024662405972080) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260715) (lf 115461069619256) (lf 3260715) (lf 3260715)))) (node (node (node (lf 81373256810629) (lf 3195245) (lf 1062950674914705464) (lf 81373256810629)) (node (lf 127005875364007) (lf 1116971880478474256) (lf 127005875364007) (lf 127005875364007)) (node (lf 120960038027404) (lf 136352864600104) (lf 120960038027404) (lf 120960038027404)) (node (lf 1990771) (lf 122606687518758) (lf 1990771) (lf 1990771))) (node (node (lf 112710479126669) (lf 107214061027352) (lf 112710479126669) (lf 112710479126669)) (node (lf 133602810945683) (lf 9298122862643030704144) (lf 133602810945683) (lf 133602810945683)) (node (lf 1108007568553853078) (lf 963880283500363828) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315739) (lf 9127362568) (lf 16846315739) (lf 16846315739))) (node (node (lf 12147925139) (lf 981880387217866798) (lf 12147925139) (lf 12147925139)) (node (lf 66524279119913) (lf 963875879145439256) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876163) (lf 9298086856935755857978) (lf 1876163) (lf 1876163)) (node (lf 3162371) (lf 9933062164) (lf 3162371) (lf 3162371))) (node (node (lf 121506572230805) (lf 117661435977814) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 900825489059872796) (lf 565315) (lf 565315)) (node (lf 16040960235) (lf 1135043459230433400) (lf 16040960235) (lf 16040960235)) (node (lf 3473719) (lf 13556596804) (lf 3473719) (lf 3473719)))) (node (node (node (lf 22541129293831) (lf 3309941) (lf 22541129293831) (lf 22541129293831)) (node (lf 32438747488267) (lf 7600869285471334072336) (lf 32438747488267) (lf 32438747488267)) (node (lf 999912930287337614) (lf 1135024762163740712) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936103172250681444) (lf 122607492825138) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892706443) (lf 131948912074776) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286613) (lf 1134992876326060056) (lf 33538930286613) (lf 33538930286613)) (node (lf 121510733439179) (lf 8855419039062914973748) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 8117396129536604045320) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642887) (lf 864791194952532022) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487979) (lf 138552156323864) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258181) (lf 981896881838440512) (lf 7047258181) (lf 7047258181)) (node (lf 3326221) (lf 8707854076080038838292) (lf 3326221) (lf 3326221))) (node (node (lf 221199) (lf 1135024766928781398) (lf 221199) (lf 221199)) (node (lf 12027736546106338197510) (lf 1080976071224852508) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1639378441399517284) (lf 1004418175020449804) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3547567) (lf 15570108504) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 90119) (lf 3342675) (lf 828755793951522858) (lf 90119)) (node (lf 2214830097) (lf 963849490866044944) (lf 2214830097) (lf 2214830097)) (node (lf 127556839325832) (lf 1135006070465789992) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449960495) (lf 1826876) (lf 7449960495) (lf 7449960495))) (node (node (lf 10403029131) (lf 3506559) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567594852366) (lf 9297996761853464100880) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605361377491) (lf 963882482120966190) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 1004418178912763974) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 1116982328255512604) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 1116988373152940056) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353243) (lf 927853685638807606) (lf 16980353243) (lf 16980353243)) (node (lf 2056439) (lf 9396191244) (lf 2056439) (lf 2056439))) (node (node (lf 6107389979) (lf 109964250579008) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311931) (lf 963856087935942684) (lf 68723839311931) (lf 68723839311931)) (node (lf 1908841) (lf 138552156946556) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 101167015591986) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3440993) (lf 1062950674377441336) (lf 1597587)) (node (lf 417827) (lf 9297861653864642740240) (lf 417827) (lf 417827)) (node (lf 129206509461643) (lf 112163071459368) (lf 129206509461643) (lf 129206509461643)) (node (lf 7584211049) (lf 15839256684) (lf 7584211049) (lf 7584211049))) (node (node (lf 1206980094170578948) (lf 112161125957648) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1974417) (lf 927853683088670736) (lf 1974417) (lf 1974417)) (node (lf 12618104419557713788998) (lf 918836590645035060) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1153058410315186360) (lf 14966227032) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1220629) (lf 131948912074792) (lf 1220629) (lf 1220629)) (node (lf 31339772813337) (lf 1116992771199516696) (lf 31339772813337) (lf 31339772813337)) (node (lf 1056857) (lf 9150449853951027707962) (lf 1056857) (lf 1056857)) (node (lf 1056889) (lf 891789696731480076) (lf 1056889) (lf 1056889))) (node (node (lf 18143888187405) (lf 113263120769102) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564855) (lf 9297969746852769595420) (lf 1564855) (lf 1564855)) (node (lf 1080992019110461640) (lf 981897982155374670) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457327) (lf 129754720993336) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3342701) (lf 945864778902454332) (lf 4765048839)) (node (lf 1035923583015338118) (lf 900815592649768976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129757137707148) (lf 119860458373160) (lf 129757137707148) (lf 129757137707148)) (node (lf 7852679219) (lf 122606955495466) (lf 7852679219) (lf 7852679219))) (node (node (lf 13758472325) (lf 102265520603160) (lf 13758472325) (lf 13758472325)) (node (lf 6863008549520194945170) (lf 9298239956233342550032) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426882073) (lf 1135017069340753972) (lf 66526426882073) (lf 66526426882073)) (node (lf 16846119099) (lf 120955406614536) (lf 16846119099) (lf 16846119099))) (node (node (lf 12147925125) (lf 1135002774548742190) (lf 12147925125) (lf 12147925125)) (node (lf 66524816023577) (lf 13691846680) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892547) (lf 9150666026733141884986) (lf 1892547) (lf 1892547)) (node (lf 3252619) (lf 765693305077186580) (lf 3252619) (lf 3252619))) (node (node (lf 121506840682637) (lf 136353133650040) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630403) (lf 8855301932278463594524) (lf 1630403) (lf 1630403)) (node (lf 16040943819) (lf 9150666042126304673878) (lf 16040943819) (lf 16040943819)) (node (lf 3391803) (lf 15838576708) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740061023700435124228) (lf 3424633) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12550791339) (lf 9150395787665754980368) (lf 12550791339) (lf 12550791339)) (node (lf 925775) (lf 1135039055815114792) (lf 925775) (lf 925775)) (node (lf 13724936103172250566708) (lf 1044940129259290680) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 7600842263877932630150) (lf 138549404860440) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11363464596172608782356) (lf 102258474024984) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 121510733373595) (lf 9298276004821570879540) (lf 121510733373595) (lf 121510733373595)) (node (lf 140754468946156) (lf 74772696825864) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 48929945346069) (lf 1080963977066709046) (lf 48929945346069) (lf 48929945346069)) (node (lf 32439015923739) (lf 1080981565829988376) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906709733) (lf 7896134310629814681664) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 11140562982) (lf 3457297) (lf 3457297))) (node (node (lf 1319067) (lf 1117024659922944112) (lf 1319067) (lf 1319067)) (node (lf 113812943986823) (lf 8855364982673246896156) (lf 113812943986823) (lf 113812943986823)) (node (lf 139104127639757) (lf 1004396185324437524) (lf 139104127639757) (lf 139104127639757)) (node (lf 3260741) (lf 14764900444) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 8707691958588081111082) (lf 1138821)) (node (lf 4362346521) (lf 1134986279256260624) (lf 4362346521) (lf 4362346521)) (node (lf 1663051) (lf 927841584031383592) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 14966898758) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624270987) (lf 13691543619) (lf 13624270987) (lf 13624270987)) (node (lf 11745419407) (lf 7896071233846752313360) (lf 11745419407) (lf 11745419407)) (node (lf 1802450) (lf 8855364992568851546158) (lf 1802450) (lf 1802450)) (node (lf 66527500640313) (lf 1004418179181199434) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5570453523) (lf 100066497314856) (lf 5570453523) (lf 5570453523)) (node (lf 135802102669479) (lf 109963242799128) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766813) (lf 1135019268498227254) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023663) (lf 6789167508031340363788) (lf 2023663) (lf 2023663))) (node (node (lf 14698127515) (lf 927848738507571264) (lf 14698127515) (lf 14698127515)) (node (lf 35738221977629) (lf 1134992876326158364) (lf 35738221977629) (lf 35738221977629)) (node (lf 66528037642281) (lf 1117005970708299854) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522847) (lf 11946098738) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409359877) (lf 3539297) (lf 1062950674377506872) (lf 1409359877)) (node (lf 1368103) (lf 837748699420753936) (lf 1368103) (lf 1368103)) (node (lf 8634004080183119200394) (lf 1080969471201902632) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13577380161132323242088) (lf 1004396186532397094) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 112709673787531) (lf 981874338628845584) (lf 112709673787531) (lf 112709673787531)) (node (lf 32439284441139) (lf 1117004867438575632) (lf 32439284441139) (lf 32439284441139)) (node (lf 12618104419007622332438) (lf 900825490670485556) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389615723) (lf 76974940848136) (lf 8389615723) (lf 8389615723))) (node (node (lf 29139004497941) (lf 819750800632234030) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023607) (lf 112162668757016) (lf 66524816023607) (lf 66524816023607)) (node (lf 876647) (lf 963880283903017018) (lf 876647) (lf 876647)) (node (lf 1056833) (lf 97866467393556) (lf 1056833) (lf 1056833))) (node (node (lf 51131384569869) (lf 131954818023459) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601592) (lf 8855256896282189807644) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1925227) (lf 981902380201885782) (lf 1925227) (lf 1925227)) (node (lf 3227955) (lf 13556596796) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355786375) (lf 3441009) (lf 111056580591676) (lf 13355786375)) (node (lf 57728185999399) (lf 8043564121643404345360) (lf 57728185999399) (lf 57728185999399)) (node (lf 5302214671) (lf 963883575726948392) (lf 5302214671) (lf 5302214671)) (node (lf 16577880243) (lf 1004423674591936554) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973575) (lf 13691543576) (lf 1140973575) (lf 1140973575)) (node (lf 8929061901273685835922) (lf 837755296490422296) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398278219) (lf 1080976072835465268) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926889558125) (lf 6272640657369000624136) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1677910023) (lf 109964250480692) (lf 1677910023) (lf 1677910023)) (node (lf 136902151184567) (lf 131954818023448) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925283) (lf 927851487286640704) (lf 1925283) (lf 1925283)) (node (lf 3318163) (lf 828743699860488212) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489084564) (lf 1117005970372755534) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 178125514752004) (lf 927851484870721564) (lf 178125514752004) (lf 178125514752004)) (node (lf 15772246187) (lf 9298276037806919712880) (lf 15772246187) (lf 15772246187)) (node (lf 3326269) (lf 13288276038) (lf 3326269) (lf 3326269)))) (node (node (node (lf 900799099506311300) (lf 3187075) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15772115115) (lf 900819990696345616) (lf 15772115115) (lf 15772115115)) (node (lf 184725470298128) (lf 900819992709611566) (lf 184725470298128) (lf 184725470298128)) (node (lf 7986798647) (lf 108856349286460) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140973577) (lf 810737553593761820) (lf 1140973577) (lf 1140973577)) (node (lf 101167217918100) (lf 113254932480024) (lf 101167217918100) (lf 101167217918100)) (node (lf 9224371956933029675210) (lf 918839889314185270) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140754468831452) (lf 91268860657676) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 48932092846101) (lf 864793393975787578) (lf 48932092846101) (lf 48932092846101)) (node (lf 94905178124558541550600218) (lf 1135026961187029016) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047274535) (lf 8855401031261475225664) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 120957419880486) (lf 3277077) (lf 3277077))) (node (node (lf 1826977) (lf 1135043453861691459) (lf 1826977) (lf 1826977)) (node (lf 127008023109831) (lf 9150666010240467468316) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177957) (lf 1004418175557320724) (lf 16175177957) (lf 16175177957)) (node (lf 3211591) (lf 6567806593440074252326) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 828760192534904882) (lf 1138823)) (node (lf 532513) (lf 6862891436130552741904) (lf 532513) (lf 532513)) (node (lf 120410416455883) (lf 864793387331960872) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943791) (lf 14966997074) (lf 16040943791) (lf 16040943791))) (node (node (lf 7453250302387237781643) (lf 89619861667856) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 9298023783451228373008) (lf 131403384971431) (lf 131403384971431)) (node (lf 14765670548) (lf 9298239972726016966702) (lf 14765670548) (lf 14765670548)) (node (lf 113643749955258445145505848) (lf 1004423677276291154) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013707411) (lf 105557613084712) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 1080962874132037656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053652125) (lf 9150666024534118629430) (lf 139103053652125) (lf 139103053652125)) (node (lf 1958079) (lf 828739301813977100) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 981891934036115520) (lf 14698111115) (lf 14698111115)) (node (lf 11658630518499585720348) (lf 8855220867485170778140) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 132506789404873) (lf 1117010368754810966) (lf 132506789404873) (lf 132506789404873)) (node (lf 3457321) (lf 12348522552) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 1062950674377670712) (lf 4630683653)) (node (lf 30239321546759) (lf 927820693310341136) (lf 30239321546759) (lf 30239321546759)) (node (lf 121509793849485) (lf 113263120072744) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177961) (lf 1004413778718703654) (lf 16175177961) (lf 16175177961))) (node (node (lf 86321394720901) (lf 89620666875928) (lf 86321394720901) (lf 86321394720901)) (node (lf 100617462112403) (lf 9150512881256066826256) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116066455) (lf 9150449850652492824628) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599027) (lf 93467615510536) (lf 16980599027) (lf 16980599027))) (node (node (lf 10182836931262867980292) (lf 109962841055278) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953542185) (lf 1135009369000722456) (lf 35737953542185) (lf 35737953542185)) (node (lf 106994141370981130044981282) (lf 963882482926272570) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 108861583835156) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663781805736280076) (lf 138551888207996) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953526433) (lf 7600896313666168111132) (lf 12953526433) (lf 12953526433)) (node (lf 7315742763) (lf 1080983771027472474) (lf 7315742763) (lf 7315742763)) (node (lf 3424565) (lf 15570108476) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13355901063) (lf 3539313) (lf 7785349180) (lf 13355901063)) (node (lf 1333122667058085896) (lf 6715425569931664982032) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 131405532717255) (lf 1135020364117164072) (lf 131405532717255) (lf 131405532717255)) (node (lf 1126035163082014898) (lf 1004411580500721714) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 9731956875) (lf 117660831105048) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864371) (lf 927827290380009496) (lf 64325255864371) (lf 64325255864371)) (node (lf 12765696388745191374922) (lf 9150512901047276126260) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 68726792364093) (lf 8560090965708674318344) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838921751) (lf 1116991674574110772) (lf 5838921751) (lf 5838921751)) (node (lf 136351858475188) (lf 117661435084824) (lf 136351858475188) (lf 136351858475188)) (node (lf 8929278100447367282850) (lf 1117002671636545600) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 81368424349716) (lf 3293449) (lf 3293449))) (node (node (lf 270363) (lf 1080981571400237142) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 1135017067730141212) (lf 1630279) (lf 1630279)) (node (lf 68727060930661) (lf 12818939916) (lf 68727060930661) (lf 68727060930661)) (node (lf 3440961) (lf 13556940874) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 1941675) (lf 8043600150440423374864) (lf 1941675) (lf 1941675)) (node (lf 12470512451469747699730) (lf 900825490267832366) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130775) (lf 14966227004) (lf 16712130775) (lf 16712130775))) (node (node (lf 9731956873) (lf 878307490923020316) (lf 9731956873) (lf 9731956873)) (node (lf 1499191) (lf 136347495235608) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 9298023804341949300790) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007727) (lf 9395732492) (lf 1007727) (lf 1007727))) (node (node (lf 84628054252196339615170568) (lf 112162669617210) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 138001260044443) (lf 783712100156768284) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638257863) (lf 9150666030031676768320) (lf 15638257863) (lf 15638257863)) (node (lf 3424537) (lf 97867943788586) (lf 3424537) (lf 3424537))) (node (node (lf 1826971) (lf 783705503086870544) (lf 1826971) (lf 1826971)) (node (lf 8486466157489772093634) (lf 112161863352360) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104127590605) (lf 12819185706) (lf 139104127590605) (lf 139104127590605)) (node (lf 3244363) (lf 8707664934791293583398) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3227987) (lf 91265371176998) (lf 155653)) (node (lf 8191210140627507527822) (lf 109960826650640) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 128106595147913) (lf 109963242799144) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 14966784056) (lf 1957999) (lf 1957999))) (node (node (lf 2885804043) (lf 3408255) (lf 2885804043) (lf 2885804043)) (node (lf 61026049810471) (lf 900822189719633936) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309248211) (lf 1080973873409556526) (lf 16309248211) (lf 16309248211)) (node (lf 16577781943) (lf 122610311200836) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 963877533110681628) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 927837185984806936) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389369885) (lf 1080973873946427446) (lf 8389369885) (lf 8389369885)) (node (lf 2105583) (lf 9395961868) (lf 2105583) (lf 2105583))) (node (node (lf 1946378251) (lf 1116994973108994106) (lf 1946378251) (lf 1946378251)) (node (lf 9224227823600260169882) (lf 109961632088092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16577781927) (lf 119860459274330) (lf 16577781927) (lf 16577781927)) (node (lf 3391773) (lf 11409227818) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3318163) (lf 101160975827000) (lf 1335435)) (node (lf 1335331) (lf 7895909104260166680592) (lf 1335331) (lf 1335331)) (node (lf 129206375243915) (lf 1116994970222805032) (lf 129206375243915) (lf 129206375243915)) (node (lf 1974385) (lf 15570821224) (lf 1974385) (lf 1974385))) (node (node (lf 9887580933094851559428) (lf 864780748316999696) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953444497) (lf 1080973871396290576) (lf 12953444497) (lf 12953444497)) (node (lf 48934106587159) (lf 9150404814656219037748) (lf 48934106587159) (lf 48934106587159)) (node (lf 1153058410315186360) (lf 127556167467096) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161240211) (lf 119857706909736) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 112162400288792) (lf 1515577) (lf 1515577)) (node (lf 761945) (lf 7600923351756606799930) (lf 761945) (lf 761945)) (node (lf 1056893) (lf 76970377838604) (lf 1056893) (lf 1056893))) (node (node (lf 33537051025429) (lf 1135012670153392192) (lf 33537051025429) (lf 33537051025429)) (node (lf 516143) (lf 8043591149838238384156) (lf 516143) (lf 516143)) (node (lf 136905372803273) (lf 1135039060915486832) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309867) (lf 12348751928) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 108856349327420) (lf 2617319431)) (node (lf 127005338427527) (lf 1134986279256391696) (lf 127005338427527) (lf 127005338427527)) (node (lf 129756131049612) (lf 138551887888424) (lf 129756131049612) (lf 129756131049612)) (node (lf 7986913395) (lf 1004400584847409194) (lf 7986913395) (lf 7986913395))) (node (node (lf 13758505101) (lf 98966985670680) (lf 13758505101) (lf 13758505101)) (node (lf 102816619585683) (lf 8855419019271705673744) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 981894682009878580) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 111059801817096) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516339626117) (lf 1080959579020197934) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279119897) (lf 1080969471201902616) (lf 66524279119897) (lf 66524279119897)) (node (lf 1876131) (lf 9298122885732774887482) (lf 1876131) (lf 1876131)) (node (lf 3187075) (lf 747678906567671828) (lf 3187075) (lf 3187075))) (node (node (lf 121506572230797) (lf 119860458971226) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 918839887569354780) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 8855401038958056620110) (lf 16846266603) (lf 16846266603)) (node (lf 3506487) (lf 14093533252) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541129293829) (lf 3342709) (lf 22541129293829) (lf 22541129293829)) (node (lf 10994736881380318601250) (lf 7896017190651223769104) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1071978770998050958) (lf 1080983764853276712) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936103172250681396) (lf 105015708975160) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 11745222791) (lf 131954482479128) (lf 11745222791) (lf 11745222791)) (node (lf 64325524332597) (lf 95660598951960) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003542139091) (lf 9150566944242804670516) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180253) (lf 74771354583048) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429905047) (lf 878307492667850806) (lf 14429905047) (lf 14429905047)) (node (lf 67624059232307) (lf 1080977167783411736) (lf 67624059232307) (lf 67624059232307)) (node (lf 7852630117) (lf 1080976073640771648) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 93469628776486) (lf 3375377) (lf 3375377))) (node (node (lf 188431) (lf 1080983768276009050) (lf 188431) (lf 188431)) (node (lf 12027736550504384708614) (lf 1117004868243882012) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1639378441600868452) (lf 12819005460) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3178821) (lf 15838576728) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3359063) (lf 828755794488393770) (lf 155659)) (node (lf 4362346525) (lf 981863889643962384) (lf 4362346525) (lf 4362346525)) (node (lf 127556839325832) (lf 864791188308672552) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449927727) (lf 1564740) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476770955) (lf 3539327) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 900825488254566416) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605092909203) (lf 1080976072432812078) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528306077785) (lf 122608834773062) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 3422740499) (lf 1116999920441557020) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957911) (lf 1135002771930857496) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853149) (lf 963882482657837110) (lf 14832853149) (lf 14832853149)) (node (lf 2056431) (lf 6789149493632830849036) (lf 2056431) (lf 2056431))) (node (node (lf 10537361555) (lf 112163072270400) (lf 10537361555) (lf 10537361555)) (node (lf 33539064504349) (lf 981870486713860124) (lf 33539064504349) (lf 33539064504349)) (node (lf 66528037642343) (lf 963883583377424462) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408159) (lf 11945869362) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 101162854875192) (lf 7158066364012550996100)) (node (lf 1368227) (lf 783705503087001616) (lf 1368227) (lf 1368227)) (node (lf 129207314768011) (lf 927847081589604392) (lf 129207314768011) (lf 129207314768011)) (node (lf 70926084186217) (lf 15839518828) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1206980094371930116) (lf 927831143100301328) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 16174817425) (lf 963882480107700240) (lf 16174817425) (lf 16174817425)) (node (lf 12617969311018801217558) (lf 8855274923874838855732) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 140754200363192) (lf 122610311397468) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 15944596496403) (lf 136350381572136) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524279136309) (lf 1135007169977434136) (lf 66524279136309) (lf 66524279136309)) (node (lf 1585337443753328672) (lf 9298023806540972556346) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 8658034753) (lf 909804095509397516) (lf 8658034753) (lf 8658034753))) (node (node (lf 33537050976269) (lf 113263121031246) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 7084369465202851627036) (lf 1564847) (lf 1564847)) (node (lf 1117020816129425608) (lf 1080977173957705806) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3506479) (lf 12348981304) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9597689991) (lf 3285391) (lf 990900775847247932) (lf 9597689991)) (node (lf 1035927981061849222) (lf 918829991159250960) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 131955086458920) (lf 1695823) (lf 1695823)) (node (lf 8255332435) (lf 122606955561002) (lf 8255332435) (lf 8255332435))) (node (node (lf 13758603405) (lf 105564055535640) (lf 13758603405) (lf 13758603405)) (node (lf 8929061901273753084066) (lf 85764591550488) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8120901657) (lf 927853685504589876) (lf 8120901657) (lf 8120901657)) (node (lf 9298289549712696230074) (lf 127552476479496) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 810733704834072708) (lf 819754099167117364) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524279021593) (lf 113263120072728) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892515) (lf 9298239979323086733370) (lf 1892515) (lf 1892515)) (node (lf 3260675) (lf 6789203541226405904404) (lf 3260675) (lf 3260675))) (node (node (lf 121506572181645) (lf 138552156643452) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663171) (lf 9150449837458353291292) (lf 1663171) (lf 1663171)) (node (lf 16040943787) (lf 9298239994716249522262) (lf 16040943787) (lf 16040943787)) (node (lf 3506491) (lf 950340) (lf 3506491) (lf 3506491)))) (node (node (node (lf 110510650499207) (lf 3449251) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745452171) (lf 9297969740255699828752) (lf 11745452171) (lf 11745452171)) (node (lf 647185) (lf 1135043453861691432) (lf 647185) (lf 647185)) (node (lf 2023543) (lf 105015709433912) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 138551552344088) (lf 1187857) (lf 1187857)) (node (lf 11363716799950966136852) (lf 105557411561496) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 138003407855819) (lf 7084387493895012302902) (lf 138003407855819) (lf 138003407855819)) (node (lf 140754468946140) (lf 909801897425715208) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 48932092846103) (lf 1116992774085738550) (lf 48932092846103) (lf 48932092846103)) (node (lf 67623924949035) (lf 1135024762163740696) (lf 67623924949035) (lf 67623924949035)) (node (lf 15839592677) (lf 8855365002464456196160) (lf 15839592677) (lf 15839592677)) (node (lf 3490065) (lf 11140628518) (lf 3490065) (lf 3490065))) (node (node (lf 1319063) (lf 1117024662070427760) (lf 1319063) (lf 1319063)) (node (lf 127008023060679) (lf 9298086840443081441308) (lf 127008023060679) (lf 127008023060679)) (node (lf 16980484331) (lf 1004400583371014164) (lf 16980484331) (lf 16980484331)) (node (lf 3293509) (lf 129757942218856) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 909820588183748650) (lf 1204357)) (node (lf 270361) (lf 702640709391581200) (lf 270361) (lf 270361)) (node (lf 12175256455500754599946) (lf 1080963973643681832) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175194319) (lf 13557555274) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476885643) (lf 89619861536784) (lf 11476885643) (lf 11476885643)) (node (lf 16040452263) (lf 8043645186436697161744) (lf 16040452263) (lf 16040452263)) (node (lf 14765670548) (lf 8855401021365870575662) (lf 14765670548) (lf 14765670548)) (node (lf 113643749955258445950943320) (lf 1062972121162809418) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 82814444134824463330082835) (lf 102265520603176) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669463) (lf 112162266054680) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353229) (lf 8855364996966898057270) (lf 16980353229) (lf 16980353229)) (node (lf 2023647) (lf 765688907030675468) (lf 2023647) (lf 2023647))) (node (node (lf 12550627475) (lf 963875884313002048) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311925) (lf 900815593455075356) (lf 68723839311925) (lf 68723839311925)) (node (lf 13282196226605860044900) (lf 1135020369217814606) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211559) (lf 120958225186866) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3162467) (lf 101162854940728) (lf 4630585349)) (node (lf 30239724216359) (lf 864770297587630096) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058123378647646346) (lf 1116998268757737512) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192107241) (lf 1004400584578973734) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10537246859) (lf 1080953530431176720) (lf 10537246859) (lf 10537246859)) (node (lf 92487031301390908245950482) (lf 1135019265948090384) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164807) (lf 918839889179967540) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 630578720528236552) (lf 8389615707) (lf 8389615707))) (node (node (lf 29139004465157) (lf 837765199141748782) (lf 29139004465157) (lf 29139004465157)) (node (lf 31339772715033) (lf 927843783054671896) (lf 31339772715033) (lf 31339772715033)) (node (lf 942183) (lf 1080973874214862906) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 101165002326036) (lf 17249050873) (lf 17249050873))) (node (node (lf 85835946946058649289785356) (lf 131954818441328) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788228421268288241696) (lf 7084387479601361141788) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449976939) (lf 1080981572004216918) (lf 7449976939) (lf 7449976939)) (node (lf 3277107) (lf 14093533244) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 990902974870536252) (lf 11208351879)) (node (lf 57727112241161) (lf 8855220860888101011472) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731143) (lf 981897974504865832) (lf 7449731143) (lf 7449731143)) (node (lf 16846315731) (lf 122606955954218) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154255887) (lf 13691805720) (lf 3154255887) (lf 3154255887)) (node (lf 1482805) (lf 864776894657298456) (lf 1482805) (lf 1482805)) (node (lf 67626206978131) (lf 1117004869854494772) (lf 67626206978131) (lf 67626206978131)) (node (lf 68727329366109) (lf 6789149491433807593480) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691192343) (lf 112162266964020) (lf 3691192343) (lf 3691192343)) (node (lf 136902151184565) (lf 136352864600088) (lf 136902151184565) (lf 136902151184565)) (node (lf 1990851) (lf 963880284305670208) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 8560117993903508357140) (lf 3326211) (lf 3326211))) (node (node (lf 990879889489084556) (lf 1135020366734786638) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1459221259480481796) (lf 963880281889751068) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9224444023324234301610) (lf 1826879) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3350935) (lf 13288505414) (lf 3350935) (lf 3350935)))) (node (node (node (lf 109960357789828) (lf 3219847) (lf 109960357789828) (lf 109960357789828)) (node (lf 15771984011) (lf 918834389205827600) (lf 15771984011) (lf 15771984011)) (node (lf 1728595) (lf 8855256906177794457646) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 122608834625596) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 819744752848519196) (lf 1140957193) (lf 1140957193)) (node (lf 101167217918100) (lf 117653515862040) (lf 101167217918100) (lf 101167217918100)) (node (lf 8191345281055680184474) (lf 7600923349557583544374) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056887) (lf 93467883945996) (lf 1056887) (lf 1056887))) (node (node (lf 84626873552489231146975240) (lf 878307492936286266) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 102816351084699) (lf 1117024657037197336) (lf 102816351084699) (lf 102816351084699)) (node (lf 6912794663) (lf 9150548936441364922432) (lf 6912794663) (lf 6912794663)) (node (lf 3293461) (lf 127554489745446) (lf 3293461) (lf 3293461))) (node (node (lf 1269911) (lf 1135043458626453624) (lf 1269911) (lf 1269911)) (node (lf 118211393151111) (lf 9298239962830412316700) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104396091597) (lf 122605479559188) (lf 139104396091597) (lf 139104396091597)) (node (lf 3260743) (lf 6789167522324991524902) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 828760195756130354) (lf 1204359)) (node (lf 10805813393) (lf 7084252365015470014480) (lf 10805813393) (lf 10805813393)) (node (lf 129206509478091) (lf 109963645501480) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040911055) (lf 1564760) (lf 16040911055) (lf 16040911055))) (node (node (lf 1155085) (lf 783715955024183312) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 112163608985616) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1802388) (lf 7084369478396991160372) (lf 1802388) (lf 1802388)) (node (lf 113643749955257345633878072) (lf 1062972121699680338) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161191059) (lf 13423370280) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 1116991671687872536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135028616763637916) (lf 9298239977124063477814) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 9445859000902036996286) (lf 828739303156154380) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698373275) (lf 1080969474624847936) (lf 14698373275) (lf 14698373275)) (node (lf 11658900736126696767540) (lf 6862999529118679597084) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 136904835915977) (lf 1135024767264325718) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506473) (lf 12348588088) (lf 3506473) (lf 3506473)))) (node (node (node (lf 9463472261) (lf 3211625) (lf 8707854095871248138296) (lf 9463472261)) (node (lf 56628540153895) (lf 963849490866176016) (lf 56628540153895) (lf 56628540153895)) (node (lf 130305886871693) (lf 117661166649384) (lf 130305886871693) (lf 130305886871693)) (node (lf 17248952557) (lf 1004418176765280294) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731940485) (lf 107212852920344) (lf 9731940485) (lf 9731940485)) (node (lf 133602945179827) (lf 9298086833846011674640) (lf 133602945179827) (lf 133602945179827)) (node (lf 1108007568553951430) (lf 9298023803242437673012) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599019) (lf 97865662087176) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182836931263069331460) (lf 112161864310830) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 35737953542169) (lf 109964048203800) (lf 35737953542169) (lf 35737953542169)) (node (lf 1892581) (lf 1080976073238118458) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 9932832788) (lf 17249018049) (lf 17249018049))) (node (node (lf 85837127663780156267462668) (lf 113263389204558) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17248559289) (lf 8855274910680699322396) (lf 17248559289) (lf 17248559289)) (node (lf 7449960523) (lf 1135026966556016730) (lf 7449960523) (lf 7449960523)) (node (lf 3359031) (lf 15838576700) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3178869) (lf 127551134302268) (lf 13356032135)) (node (lf 10920940896786378440712) (lf 7084360451406527102992) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 131405532717199) (lf 981902372551442472) (lf 131405532717199) (lf 131405532717199)) (node (lf 68727329415221) (lf 1004413779524010034) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731956871) (lf 119859854393368) (lf 9731956871) (lf 9731956871)) (node (lf 33538661834773) (lf 981870486713761816) (lf 33538661834773) (lf 33538661834773)) (node (lf 12765561280206010400794) (lf 8855401024664405458996) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 114852675792889672658419804) (lf 828737102253850632) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159251) (lf 1116999922052169780) (lf 12282159251) (lf 12282159251)) (node (lf 136352328261814) (lf 119860458373144) (lf 136352328261814) (lf 136352328261814)) (node (lf 1876069) (lf 1135017070146060352) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 81371645575188) (lf 3326217) (lf 3326217))) (node (node (lf 270359) (lf 1117010366271782998) (lf 270359) (lf 270359)) (node (lf 56630687948871) (lf 927853683893977116) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429788193594314408036) (lf 14966423564) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473729) (lf 14093582418) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 1941645) (lf 8855256889685120040976) (lf 1941645) (lf 1941645)) (node (lf 12470512453668770955282) (lf 918839888777314350) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130743) (lf 122608834625604) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940489) (lf 109962102800412) (lf 9731940489) (lf 9731940489)) (node (lf 31339772796967) (lf 138546786926616) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810525) (lf 112163609296950) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 9395798028) (lf 974959) (lf 974959))) (node (node (lf 84628054252200188107210760) (lf 927843788759089210) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 855786745484361882) (lf 810733698323644444) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15638257831) (lf 9298239982621621616704) (lf 15638257831) (lf 15638257831)) (node (lf 3473689) (lf 101166478721066) (lf 3473689) (lf 3473689))) (node (node (lf 1237135) (lf 810727101253746704) (lf 1237135) (lf 1237135)) (node (lf 7896134315035445444742) (lf 1080959575597105192) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16980484325) (lf 14966669354) (lf 16980484325) (lf 16980484325)) (node (lf 3293515) (lf 828753594928267302) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 286725) (lf 3277139) (lf 990883183661121574) (lf 286725)) (node (lf 1318945) (lf 112159849906192) (lf 1318945) (lf 1318945)) (node (lf 15570903238) (lf 112162266054696) (lf 15570903238) (lf 15570903238)) (node (lf 7584211023) (lf 516156) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033517067) (lf 3441023) (lf 5033517067) (lf 5033517067)) (node (lf 11142112669538808283150) (lf 918836588229115920) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14698569875) (lf 1135017068938100782) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 129757338239044) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 981874339434151964) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 963865983540641816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567320846287716380) (lf 1117002670965456950) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105567) (lf 127552744914956) (lf 2105567) (lf 2105567))) (node (node (lf 3959660571) (lf 1135009371618508858) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026805) (lf 112160655343644) (lf 35738222026805) (lf 35738222026805)) (node (lf 15503777959) (lf 131955087179888) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 127554758180906) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3375457) (lf 990893079265771576) (lf 1597579)) (node (lf 319523) (lf 8043483056850111528976) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 1135009369000722472) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856946281) (lf 15571083368) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1206973497100812292) (lf 878307490117713936) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1581201) (lf 1117002668415320080) (lf 1581201) (lf 1581201)) (node (lf 48934106488855) (lf 7084387492795500675124) (lf 48934106488855) (lf 48934106488855)) (node (lf 140754200477880) (lf 129757338239064) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 14161436819) (lf 131948911853603) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558581) (lf 927841584031383576) (lf 35737953558581) (lf 35737953558581)) (node (lf 1056861) (lf 8043645209526441345082) (lf 1056861) (lf 1056861)) (node (lf 8658067521) (lf 76971720015884) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237069845) (lf 1135014321366990912) (lf 51129237069845) (lf 51129237069845)) (node (lf 1581247) (lf 8855247889082935050268) (lf 1581247) (lf 1581247)) (node (lf 9150666052579048063176) (lf 1135043458961997944) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359023) (lf 120958627840056) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3260781) (lf 115454224400444) (lf 4764803079)) (node (lf 819750800901554310) (lf 6641611572038928285712) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062970472097464460) (lf 113263388508200) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8255348851) (lf 828755794152849450) (lf 8255348851) (lf 8255348851))) (node (node (lf 10537246853) (lf 100066497314840) (lf 10537246853) (lf 10537246853)) (node (lf 133603213631667) (lf 9298140877041540218896) (lf 133603213631667) (lf 133603213631667)) (node (lf 8120901719) (lf 1080973873812209716) (lf 8120901719) (lf 8120901719)) (node (lf 16846250203) (lf 115457848393736) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537312389) (lf 1116988376039227438) (lf 10537312389) (lf 10537312389)) (node (lf 35737953443865) (lf 1116998268757737496) (lf 35737953443865) (lf 35737953443865)) (node (lf 1925351) (lf 8855419042361449857082) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 747678907909849108) (lf 3219847) (lf 3219847))) (node (node (lf 88521223348365) (lf 131955086876784) (lf 88521223348365) (lf 88521223348365)) (node (lf 614467) (lf 7600923335263932383260) (lf 614467) (lf 614467)) (node (lf 15906726091) (lf 9150666037728258162766) (lf 15906726091) (lf 15906726091)) (node (lf 3522871) (lf 720964) (lf 3522871) (lf 3522871)))) (node (node (node (lf 22541666230281) (lf 3252619) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994736874783047434250) (lf 8043591143241168617488) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1071978770998018190) (lf 1117012562409111592) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724918087124272316468) (lf 909832140437930040) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13892706439) (lf 136350381572120) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864341) (lf 98959536488472) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439131) (lf 9150666023434607001652) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224653533) (lf 74772696760328) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 963870385950048390) (lf 112162401181750) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 33539064422427) (lf 1117005965339246616) (lf 33539064422427) (lf 33539064422427)) (node (lf 7315693637) (lf 1117004870659801152) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 97867675353126) (lf 3408145) (lf 3408145))) (node (node (lf 516111) (lf 1117012567442522202) (lf 516111) (lf 516111)) (node (lf 118211393167559) (lf 1135019266753396764) (lf 118211393167559) (lf 118211393167559)) (node (lf 139104396091627) (lf 14966489108) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195205) (lf 950360) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 7453313361573549899818) (lf 77978150488493595035746308)) (node (lf 270365) (lf 1080943082922508304) (lf 270365) (lf 270365)) (node (lf 127556839325832) (lf 109963377033256) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449731119) (lf 1826884) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624254603) (lf 102265520676922) (lf 13624254603) (lf 13624254603)) (node (lf 11745452199) (lf 918839886764048400) (lf 11745452199) (lf 11745452199)) (node (lf 8929206034056095482002) (lf 1135019267961356334) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 1004423676470984774) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570224147) (lf 1134996726765027356) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669491) (lf 819754091852234776) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053766861) (lf 1080976072969682998) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056415) (lf 747674508521160716) (lf 2056415) (lf 2056415))) (node (node (lf 10537361547) (lf 112163273834560) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860085) (lf 1080949679992406044) (lf 68723570860085) (lf 68723570860085)) (node (lf 62129454243881) (lf 981897981886939214) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440927) (lf 11945934898) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3490145) (lf 101160975892536) (lf 1089541)) (node (lf 1400995) (lf 810727101253877776) (lf 1400995) (lf 1400995)) (node (lf 8634058124478226456770) (lf 963875879145439272) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584194665) (lf 1564788) (lf 7584194665) (lf 7584194665))) (node (node (lf 86321394720907) (lf 963859940119330832) (lf 86321394720907) (lf 86321394720907)) (node (lf 131954281660560) (lf 981896878617214992) (lf 131954281660560) (lf 131954281660560)) (node (lf 12618104419557713788950) (lf 9150422829054728552500) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056315) (lf 127556167565416) (lf 2056315) (lf 2056315))) (node (node (lf 29138736029715) (lf 138549404860456) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737953558569) (lf 864793387331960856) (lf 35737953558569) (lf 35737953558569)) (node (lf 876645) (lf 112163609329722) (lf 876645) (lf 876645)) (node (lf 1056881) (lf 990868890010189836) (lf 1056881) (lf 1056881))) (node (node (lf 51129237020685) (lf 117661167542358) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 900819991501651996) (lf 1581121) (lf 1581121)) (node (lf 1117024664621465800) (lf 1117005970976735310) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3522863) (lf 557116) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10134560903) (lf 3375473) (lf 108859436351548) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 7600842263873569800208) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 136353133035560) (lf 5302214727) (lf 5302214727)) (node (lf 7718199347) (lf 1004418177033715754) (lf 7718199347) (lf 7718199347))) (node (node (lf 7526974222789667537028) (lf 107215269134360) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8929043885775664726162) (lf 783712100156669976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1549304248486510616) (lf 963882482523619380) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2072701) (lf 129751499767816) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 837768497676632116) (lf 1237015) (lf 1237015)) (node (lf 106115288719541) (lf 117661166649368) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990891) (lf 9298276008120105762874) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 801722101559345172) (lf 3285391) (lf 3285391))) (node (node (lf 720662262378037388) (lf 963883583041880142) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1728707) (lf 9298023790048298139676) (lf 1728707) (lf 1728707)) (node (lf 16846250187) (lf 9298276023513268551766) (lf 16846250187) (lf 16846250187)) (node (lf 3522875) (lf 111063962566726) (lf 3522875) (lf 3522875)))) (node (node (node (lf 110510650499205) (lf 3506553) (lf 110510650499205) (lf 110510650499205)) (node (lf 15772016811) (lf 6863008529720864587792) (lf 15772016811) (lf 15772016811)) (node (lf 7583948817) (lf 918833291707449390) (lf 7583948817) (lf 7583948817)) (node (lf 8121147479) (lf 4563918908) (lf 8121147479) (lf 8121147479))) (node (node (lf 9346855575561) (lf 89620666974236) (lf 9346855575561) (lf 9346855575561)) (node (lf 101716973740181) (lf 13422100504) (lf 101716973740181) (lf 101716973740181)) (node (lf 120410684874907) (lf 918836590779252790) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606910172) (lf 74774576037896) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 18143619751945) (lf 1116999922186387510) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124558541550665770) (lf 1080983764853276696) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7986815079) (lf 9150512907644345892928) (lf 7986815079) (lf 7986815079)) (node (lf 3391763) (lf 111061815083046) (lf 3391763) (lf 3391763))) (node (node (lf 1319055) (lf 1135039058432458864) (lf 1319055) (lf 1319055)) (node (lf 118210990497927) (lf 8855401011470265925660) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726093) (lf 122605479165972) (lf 15906726093) (lf 15906726093)) (node (lf 3342661) (lf 15570206824) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 990885382684377130) (lf 1335429)) (node (lf 4362346513) (lf 6420169578360718196752) (lf 4362346513) (lf 4362346513)) (node (lf 12175328513094792527882) (lf 1116992771199516712) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194287) (lf 14966931530) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624369291) (lf 107212047581200) (lf 13624369291) (lf 13624369291)) (node (lf 16040452239) (lf 8855301925681393827856) (lf 16040452239) (lf 16040452239)) (node (lf 14765670548) (lf 9150548926545760272430) (lf 14765670548) (lf 14765670548)) (node (lf 113643749955258445950812216) (lf 122609103437898) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10134659219) (lf 105557411561507) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 927840484519739416) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832738461) (lf 9150512902146787754038) (lf 14832738461) (lf 14832738461)) (node (lf 2023615) (lf 7748434228663000907788) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 963877535526600768) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311901) (lf 918829991964557340) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282160193960349040680) (lf 981902379933450326) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375401) (lf 127555295051826) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1409392645) (lf 3195235) (lf 909828285704781880) (lf 1409392645)) (node (lf 25841275035655) (lf 109960826781712) (lf 25841275035655) (lf 25841275035655)) (node (lf 8634058124478159274122) (lf 1135012667535654952) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194349) (lf 122606687060006) (lf 16175194349) (lf 16175194349))) (node (node (lf 112710479093899) (lf 1116982327450206224) (lf 112710479093899) (lf 112710479093899)) (node (lf 92487031319405306755432466) (lf 7896134284241535614992) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 118211661586583) (lf 7600923348458071916596) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 81372987424776) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182836931263069331474) (lf 864786796906020910) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 66524279136297) (lf 1080966172666970136) (lf 66524279136297) (lf 66524279136297)) (node (lf 942187) (lf 1135017069743407162) (lf 942187) (lf 942187)) (node (lf 17249050865) (lf 9932603412) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127537679366701088780) (lf 131954818023491) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705601568) (lf 900822190524940316) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8255283307) (lf 1117010369023246422) (lf 8255283307) (lf 8255283307)) (node (lf 3309875) (lf 720956) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355835527) (lf 3482023) (lf 127550328864828) (lf 13355835527)) (node (lf 57728185999369) (lf 9150368766067990708240) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302181903) (lf 1080977167783411752) (lf 5302181903) (lf 5302181903)) (node (lf 16846315699) (lf 122607492366386) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301739535) (lf 113262784528408) (lf 5301739535) (lf 5301739535)) (node (lf 33538930286643) (lf 109961631989784) (lf 33538930286643) (lf 33538930286643)) (node (lf 67626072694859) (lf 1135019268364009524) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366077) (lf 8560054936911655288840) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838675991) (lf 963877534721294388) (lf 5838675991) (lf 5838675991)) (node (lf 105565532897460) (lf 138551887888408) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990819) (lf 981894682815184960) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 8707691946493453205524) (lf 3211529) (lf 3211529))) (node (node (lf 990878240020267148) (lf 981902379597906006) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1459221259480481796) (lf 981894680399265820) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941613) (lf 12818907144) (lf 1941613) (lf 1941613)) (node (lf 3375425) (lf 115462277578826) (lf 3375425) (lf 3375425)))) (node (node (node (lf 109960827576454) (lf 3375485) (lf 109960827576454) (lf 109960827576454)) (node (lf 8633913991695749628042) (lf 7600878292670588829712) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026216531) (lf 900822191732899886) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130803) (lf 122609640030268) (lf 16712130803) (lf 16712130803))) (node (node (lf 10035172900632860393480) (lf 837759151358033948) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12148162708) (lf 119852807553048) (lf 12148162708) (lf 12148162708)) (node (lf 9224371956933029675162) (lf 8855301946572114755638) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056879) (lf 97865930522636) (lf 1056879) (lf 1056879))) (node (node (lf 84628054144109948558278664) (lf 109963646361658) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 138001260109995) (lf 1135039055815114776) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040927463) (lf 8855419045659984740416) (lf 16040927463) (lf 16040927463)) (node (lf 3326229) (lf 129753513033766) (lf 3326229) (lf 3326229))) (node (node (lf 1269903) (lf 702640708586242064) (lf 1269903) (lf 1269903)) (node (lf 127007486173319) (lf 9298275991627431346204) (lf 127007486173319) (lf 127007486173319)) (node (lf 16980517101) (lf 12819152934) (lf 16980517101) (lf 16980517101)) (node (lf 3162443) (lf 7453250308979743342630) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335431) (lf 3490139) (lf 990889780730888242) (lf 1335431)) (node (lf 12953329821) (lf 900805697044971536) (lf 12953329821) (lf 12953329821)) (node (lf 113813212455051) (lf 112162668757032) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911023) (lf 1826904) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944059559947) (lf 810737552788455440) (lf 15944059559947) (lf 15944059559947)) (node (lf 1581231) (lf 927851484065415184) (lf 1581231) (lf 1581231)) (node (lf 1761367) (lf 900819993112264756) (lf 1761367) (lf 1761367)) (node (lf 136905775456441) (lf 115456506216511) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013723795) (lf 13691543592) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 837769590141796376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827035) (lf 9298276005921082507318) (lf 1827035) (lf 1827035)) (node (lf 2105473) (lf 8560117989505461846028) (lf 2105473) (lf 2105473))) (node (node (lf 8043618171440365453450) (lf 1080971125838446656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532543) (lf 7084360458003596869660) (lf 532543) (lf 532543)) (node (lf 136905372803301) (lf 1080983770759037018) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162411) (lf 108863999754296) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 990893080876646456) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 981863889644093456) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306960629901) (lf 119860189937704) (lf 130306960629901) (lf 130306960629901)) (node (lf 17248952553) (lf 122606687289382) (lf 17248952553) (lf 17248952553))) (node (node (lf 112709673787525) (lf 10939072536) (lf 112709673787525) (lf 112709673787525)) (node (lf 102816485367955) (lf 8855401004873196158992) (lf 102816485367955) (lf 102816485367955)) (node (lf 999917328870719638) (lf 112163609280564) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599003) (lf 101164197019656) (lf 16980599003) (lf 16980599003))) (node (node (lf 99516339626131) (lf 927837191689322542) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524816023605) (lf 112163071459352) (lf 66524816023605) (lf 66524816023605)) (node (lf 1925349) (lf 1117004870257147962) (lf 1925349) (lf 1925349)) (node (lf 17248952513) (lf 127553281785876) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736230924) (lf 113263389466702) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1153027620231119008) (lf 9150422815860589019164) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8255266891) (lf 1117024662674407536) (lf 8255266891) (lf 8255266891)) (node (lf 3408183) (lf 950332) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7305658333200028598407) (lf 3228021) (lf 129749620555844) (lf 7305658333200028598407)) (node (lf 1333122668064743432) (lf 900818891184701456) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 131405532684431) (lf 1080981565829988392) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867061) (lf 1004418177570586674) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892722831) (lf 131948911812632) (lf 13892722831) (lf 13892722831)) (node (lf 64325524299827) (lf 1080949679992307736) (lf 64325524299827) (lf 64325524299827)) (node (lf 12765696388745191374874) (lf 9150548929844295155764) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 114852675792889672658419772) (lf 828737102790721544) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429642899) (lf 1135006073083625524) (lf 14429642899) (lf 14429642899)) (node (lf 136352328261812) (lf 131955086458904) (lf 136352328261812) (lf 136352328261812)) (node (lf 7315726437) (lf 927853686309896256) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 891794094777991188) (lf 3178765) (lf 3178765))) (node (node (lf 516129) (lf 1117010368419266646) (lf 516129) (lf 516129)) (node (lf 47834057990151) (lf 963882480913006620) (lf 47834057990151) (lf 47834057990151)) (node (lf 1639371844329750628) (lf 1004400582834143244) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3506497) (lf 14093811794) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1812045835) (lf 3539325) (lf 1812045835) (lf 1812045835)) (node (lf 15839084684) (lf 9150404794865009737744) (lf 15839084684) (lf 15839084684)) (node (lf 14698602707) (lf 9150449847353957941294) (lf 14698602707) (lf 14698602707)) (node (lf 16577880279) (lf 122609103093828) (lf 16577880279) (lf 16577880279))) (node (node (lf 10805715085) (lf 112161126055964) (lf 10805715085) (lf 10805715085)) (node (lf 30239992635415) (lf 864786790262095896) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369947) (lf 927851486615552054) (lf 8389369947) (lf 8389369947)) (node (lf 14093889000144529899582) (lf 108861046964236) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 84628054252200188107194376) (lf 963877535123947578) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1126004372998078634) (lf 819740897712603164) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040911047) (lf 9298276011418640646208) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 11408998442) (lf 3490073) (lf 3490073))) (node (node (lf 1564823) (lf 819734300642705424) (lf 1564823) (lf 1564823)) (node (lf 8486430125394151096454) (lf 1116988373152940072) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676941) (lf 12819251250) (lf 15906676941) (lf 15906676941)) (node (lf 3342667) (lf 828753595465138214) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 548869) (lf 3293523) (lf 990883185271996454) (lf 548869)) (node (lf 2214830105) (lf 927820693310210064) (lf 2214830105) (lf 2214830105)) (node (lf 13490503816) (lf 1080962874132037672) (lf 13490503816) (lf 13490503816)) (node (lf 7584210991) (lf 1564732) (lf 7584210991) (lf 7584210991))) (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594852390) (lf 8855274904083629555728) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309182611) (lf 927853685101936686) (lf 16309182611) (lf 16309182611)) (node (lf 9150697582724241866934) (lf 14966227012) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3422724115) (lf 1080953531236483100) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 1080959575597105176) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853197) (lf 1135017069474971702) (lf 14832853197) (lf 14832853197)) (node (lf 2105535) (lf 129751768203276) (lf 2105535) (lf 2105535))) (node (node (lf 6107144219) (lf 109964049014848) (lf 6107144219) (lf 6107144219)) (node (lf 35738222026781) (lf 927827290380107804) (lf 35738222026781) (lf 35738222026781)) (node (lf 9076870068535266164902) (lf 136353133691000) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522845) (lf 11409457194) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3408225) (lf 1044936275599523896) (lf 1335443)) (node (lf 352291) (lf 8855139796094808195088) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 109964048203816) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584211053) (lf 15838576703) (lf 7584211053) (lf 7584211053))) (node (node (lf 1206980094371930122) (lf 109964250185744) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 1974465) (lf 1135017066924834832) (lf 1974465) (lf 1974465)) (node (lf 65426915254295) (lf 900822192135553076) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905708339384) (lf 12818743384) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 7748434236364146507923) (lf 131952334995496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 1080963973643681816) (lf 31339772813353) (lf 31339772813353)) (node (lf 761889) (lf 8855301948771138011194) (lf 761889) (lf 761889)) (node (lf 8658034801) (lf 990868890009960460) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537051025421) (lf 13691846819) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564859) (lf 9150395794262824747036) (lf 1564859) (lf 1564859)) (node (lf 1117024664621465828) (lf 963883583645859918) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440943) (lf 127555697705016) (lf 3440943) (lf 3440943)))) (node (node (node (lf 2617368583) (lf 3309933) (lf 909835981346619452) (lf 2617368583)) (node (lf 1035927981531652258) (lf 6715398548333900709904) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1062970472097464460) (lf 117661435084840) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7852679251) (lf 860288695306485802) (lf 7852679251) (lf 7852679251))) (node (node (lf 112710479093893) (lf 107214597963800) (lf 112710479093893) (lf 112710479093893)) (node (lf 133603213598867) (lf 9150666003643397701648) (lf 133603213598867) (lf 133603213598867)) (node (lf 5973401625) (lf 1117002670831239220) (lf 5973401625) (lf 5973401625)) (node (lf 16846250171) (lf 9127526408) (lf 16846250171) (lf 16846250171))) (node (node (lf 12147990677) (lf 1116999921649516590) (lf 12147990677) (lf 12147990677)) (node (lf 66524816023593) (lf 1135012667535654936) (lf 66524816023593) (lf 66524816023593)) (node (lf 1990887) (lf 9150566947541339553850) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 6789167512429386874900) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682645) (lf 136353133387896) (lf 121506840682645) (lf 121506840682645)) (node (lf 680003) (lf 8043645193033766928412) (lf 680003) (lf 680003)) (node (lf 15906726059) (lf 9298239990318203011150) (lf 15906726059) (lf 15906726059)) (node (lf 3359035) (lf 15570108484) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9739988966106397196292) (lf 3375481) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10994736881380117200906) (lf 8855247882485865283600) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092016033906830) (lf 1117024657037197352) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936101522781798452) (lf 105015709204536) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 13892968591) (lf 136352529055768) (lf 13892968591) (lf 13892968591)) (node (lf 64325524299797) (lf 100059182333976) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139083) (lf 9298239976024551850036) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606910172) (lf 990866690986704904) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 13745439023113) (lf 981884785264377910) (lf 13745439023113) (lf 13745439023113)) (node (lf 67624059232299) (lf 1135020364117164056) (lf 67624059232299) (lf 67624059232299)) (node (lf 7852564549) (lf 1135019269169315904) (lf 7852564549) (lf 7852564549)) (node (lf 3440913) (lf 101166210285606) (lf 3440913) (lf 3440913))) (node (node (lf 10551816850932691550222) (lf 1135026963804553306) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 127007486189767) (lf 7896134290838605381660) (lf 127007486189767) (lf 127007486189767)) (node (lf 16175177963) (lf 1004393986301149204) (lf 16175177963) (lf 16175177963)) (node (lf 3227973) (lf 127558113624156) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 8560118005998136262698) (lf 1106053)) (node (lf 2214797329) (lf 1116971880478343184) (lf 2214797329) (lf 2214797329)) (node (lf 15570903176) (lf 112162400288808) (lf 15570903176) (lf 15570903176)) (node (lf 16175194347) (lf 13289119814) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476787339) (lf 105564055560256) (lf 11476787339) (lf 11476787339)) (node (lf 16040452267) (lf 7600923328666862616592) (lf 16040452267) (lf 16040452267)) (node (lf 14832787605) (lf 7896134300734210031662) (lf 14832787605) (lf 14832787605)) (node (lf 66528305946681) (lf 122608835002438) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5570256915) (lf 95668450738216) (lf 5570256915) (lf 5570256915)) (node (lf 101717107859607) (lf 864790088797028376) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733389981) (lf 1117004869988712502) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056383) (lf 747674509863337996) (lf 2056383) (lf 2056383))) (node (node (lf 12550643867) (lf 927847087293972544) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860061) (lf 1116978477548240924) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129454227497) (lf 1080977173689270350) (lf 62129454227497) (lf 62129454227497)) (node (lf 3490079) (lf 115460666966066) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3514795) (lf 1044936275599589432) (lf 872488965)) (node (lf 1466531) (lf 819734300642836496) (lf 1466531) (lf 1466531)) (node (lf 8043708269824413548682) (lf 981890277923356712) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8657969257) (lf 1826932) (lf 8657969257) (lf 8657969257))) (node (node (lf 9731940491) (lf 963877532305375248) (lf 9731940491) (lf 9731940491)) (node (lf 1466419) (lf 1080976070419546128) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713690646) (lf 9297996781644673400884) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8389615731) (lf 129757338304620) (lf 8389615731) (lf 8389615731))) (node (node (lf 15944596496389) (lf 810743601377476654) (lf 15944596496389) (lf 15944596496389)) (node (lf 35737953558553) (lf 109963645501464) (lf 35737953558553) (lf 35737953558553)) (node (lf 942181) (lf 927851486883987514) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 91269397528596) (lf 8657969217) (lf 8657969217))) (node (node (lf 51131384569877) (lf 119860190797914) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806208975238779568160) (lf 918834390011133980) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1117024664621449416) (lf 1135020369486250062) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3162419) (lf 13288128572) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208302727) (lf 3408241) (lf 945866977925742652) (lf 11208302727)) (node (lf 31338833174537) (lf 7895990169053459496976) (lf 31338833174537) (lf 31338833174537)) (node (lf 7449731147) (lf 138552156323880) (lf 7449731147) (lf 7449731147)) (node (lf 16577880275) (lf 122606955724842) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 13423370264) (lf 1171471) (lf 1171471)) (node (lf 8929061900174174208146) (lf 819740897712504856) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1794139) (lf 981896881033134132) (lf 1794139) (lf 1794139)) (node (lf 68727732019293) (lf 9127755784) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1677910035) (lf 864790095440904244) (lf 1677910035) (lf 1677910035)) (node (lf 136901614297269) (lf 119860189937688) (lf 136901614297269) (lf 136901614297269)) (node (lf 1925315) (lf 112163609378880) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 828743699323617300) (lf 3293443) (lf 3293443))) (node (node (lf 8117288054694580748428) (lf 1080977171206242382) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 178127595151426) (lf 112163609083932) (lf 178127595151426) (lf 178127595151426)) (node (lf 16846250155) (lf 9298239996915272777818) (lf 16846250155) (lf 16846250155)) (node (lf 3309885) (lf 115462009143366) (lf 3309885) (lf 3309885)))) (node (node (node (lf 79174032212100) (lf 3539321) (lf 79174032212100) (lf 79174032212100)) (node (lf 12550758539) (lf 7084369458605781860368) (lf 12550758539) (lf 12550758539)) (node (lf 925713) (lf 8855247898978539700270) (lf 925713) (lf 925713)) (node (lf 8121147447) (lf 14965833788) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140973581) (lf 783715955829489692) (lf 1140973581) (lf 1140973581)) (node (lf 12349513906) (lf 13690535960) (lf 12349513906) (lf 12349513906)) (node (lf 138003407790235) (lf 900825490804703286) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105000063196) (lf 81373255860236) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 48929945329673) (lf 1135007172595253302) (lf 48929945329673) (lf 48929945329673)) (node (lf 94905178124558541550665754) (lf 1117012562409111576) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274567) (lf 9298086860234290741312) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 11140792358) (lf 3178773) (lf 3178773))) (node (node (lf 1564833) (lf 1135043456478969976) (lf 1564833) (lf 1564833)) (node (lf 127007083520135) (lf 8855419025868775440412) (lf 127007083520135) (lf 127007083520135)) (node (lf 139104396091621) (lf 1004411578487455764) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162439) (lf 15838642284) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 828760191998033970) (lf 1597573)) (node (lf 270353) (lf 6641530507245635469328) (lf 270353) (lf 270353)) (node (lf 12175328519691862294538) (lf 1135007169977434152) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943823) (lf 14094426194) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624500363) (lf 734172510832263184) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 9150449830861283524624) (lf 96218744414351) (lf 96218744414351)) (node (lf 1720468) (lf 9150666020136072118318) (lf 1720468) (lf 1720468)) (node (lf 113643491687329514818043960) (lf 122609640079442) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10403094675) (lf 105564055535656) (lf 10403094675) (lf 10403094675)) (node (lf 135801968418983) (lf 963869282075574296) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353181) (lf 8855401025763917086774) (lf 16980353181) (lf 16980353181)) (node (lf 1958111) (lf 828739301277106188) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 981890282822516800) (lf 12550627467) (lf 12550627467)) (node (lf 68723570810909) (lf 7600842270470639566876) (lf 68723570810909) (lf 68723570810909)) (node (lf 136905372803303) (lf 1080981571735781462) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424553) (lf 11946328114) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 1044936275599753272) (lf 4630618117)) (node (lf 56628003282983) (lf 112159850037264) (lf 56628003282983) (lf 56628003282983)) (node (lf 130306960629963) (lf 13691846696) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175194345) (lf 122606687125542) (lf 16175194345) (lf 16175194345))) (node (node (lf 13758472331) (lf 1134996725959720976) (lf 13758472331) (lf 13758472331)) (node (lf 102816619602099) (lf 8855364976076177129488) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116164759) (lf 8855301945472603127860) (lf 135804116164759) (lf 135804116164759)) (node (lf 8255135803) (lf 91268592222216) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182836929063844724740) (lf 878307492130979886) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 66524279136281) (lf 1116994970222805016) (lf 66524279136281) (lf 66524279136281)) (node (lf 876579) (lf 927853685907243066) (lf 876579) (lf 876579)) (node (lf 17249050817) (lf 9932668948) (lf 17249050817) (lf 17249050817))) (node (node (lf 85837127663781805736280084) (lf 136352865214584) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705568800) (lf 918836589034422300) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315742795) (lf 1135024767532761174) (lf 7315742795) (lf 7315742795)) (node (lf 3326259) (lf 14764703804) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208417415) (lf 3506545) (lf 129749620555836) (lf 11208417415)) (node (lf 1333122668064743462) (lf 9297942718657935556624) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 43435743043599) (lf 1117005965339246632) (lf 43435743043599) (lf 43435743043599)) (node (lf 16309182643) (lf 122607492431922) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 117658683621400) (lf 5301985295) (lf 5301985295)) (node (lf 31339638579221) (lf 112160655245336) (lf 31339638579221) (lf 31339638579221)) (node (lf 50033349713947) (lf 8855364995867386429492) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329235005) (lf 801715504489578504) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838659591) (lf 1080962877555081268) (lf 5838659591) (lf 5838659591)) (node (lf 1116998273120780468) (lf 113263388508184) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1597603) (lf 1080973874617516096) (lf 1597603) (lf 1597603)) (node (lf 3227913) (lf 828743703081713684) (lf 3227913) (lf 3227913))) (node (node (lf 990879889489035404) (lf 1080981569252753494) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1459221259480481796) (lf 1080973872201596956) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930667) (lf 14966390792) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408193) (lf 13556711498) (lf 3408193) (lf 3408193)))) (node (node (node (lf 109960827576452) (lf 3391869) (lf 109960827576452) (lf 109960827576452)) (node (lf 1400973) (lf 7896026197850478526480) (lf 1400973) (lf 1400973)) (node (lf 50033618214931) (lf 918836590242381870) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130791) (lf 129757338239036) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956877) (lf 864780749122306076) (lf 9731956877) (lf 9731956877)) (node (lf 12349513876) (lf 131948911853592) (lf 12349513876) (lf 12349513876)) (node (lf 9224371956933029609626) (lf 9150449851752004452406) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 101164465455116) (lf 1007735) (lf 1007735))) (node (node (lf 84628054252200188107210772) (lf 109964250529850) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001260109979) (lf 1135043453861691416) (lf 138001260109979) (lf 138001260109979)) (node (lf 16577798375) (lf 9298140903429819285568) (lf 16577798375) (lf 16577798375)) (node (lf 3375385) (lf 11141021734) (lf 3375385) (lf 3375385))) (node (node (lf 1564827) (lf 79167521751056) (lf 1564827) (lf 1564827)) (node (lf 127008023044231) (lf 864786790262095912) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175177933) (lf 14966636582) (lf 16175177933) (lf 16175177933)) (node (lf 3195211) (lf 801731997163995174) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597575) (lf 3539291) (lf 97864319991858) (lf 1597575)) (node (lf 12953329809) (lf 918820095554453520) (lf 12953329809) (lf 12953329809)) (node (lf 129207314784459) (lf 927843783054671912) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040714415) (lf 14765514844) (lf 16040714415) (lf 16040714415))) (node (node (lf 15944059559941) (lf 819744752043212816) (lf 15944059559941) (lf 15944059559941)) (node (lf 1433745) (lf 963880281084444688) (lf 1433745) (lf 1433745)) (node (lf 48934106587207) (lf 918834391621746740) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956185273) (lf 122609640308818) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161207443) (lf 113260637044776) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 864791188308672536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827031) (lf 900825491073138746) (lf 1827031) (lf 1827031)) (node (lf 8658067577) (lf 8707691942095406694412) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 1116998271643877440) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 900818891990007836) (lf 516155) (lf 516155)) (node (lf 132506789388489) (lf 1135026966287581274) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244331) (lf 111063023042616) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3178861) (lf 8707908139066776682552) (lf 10000375941)) (node (lf 100617059360903) (lf 1080943082922639376) (lf 100617059360903) (lf 100617059360903)) (node (lf 129757137707210) (lf 131954818023464) (lf 129757137707210) (lf 129757137707210)) (node (lf 1153054011731837160) (lf 1004423674323501094) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537279629) (lf 95668450738200) (lf 10537279629) (lf 10537279629)) (node (lf 133603213615283) (lf 9150548910053085855760) (lf 133603213615283) (lf 133603213615283)) (node (lf 1108007568553951382) (lf 927851486481334324) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980598971) (lf 9127297032) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312403) (lf 963865988708352046) (lf 10537312403) (lf 10537312403)) (node (lf 31339638497305) (lf 927847081589604376) (lf 31339638497305) (lf 31339638497305)) (node (lf 1990885) (lf 1135019268766662714) (lf 1990885) (lf 1990885)) (node (lf 1157563659344281792) (lf 129752305074196) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 86322065875085) (lf 117661435715670) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 9297996768450533867548) (lf 1597507) (lf 1597507)) (node (lf 7181262891) (lf 1135039061183922288) (lf 7181262891) (lf 7181262891)) (node (lf 3424567) (lf 13288128580) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3277173) (lf 1062970465587003480) (lf 1122313)) (node (lf 1400875) (lf 918833289694183440) (lf 1400875) (lf 1400875)) (node (lf 1071978770998051014) (lf 1117010363385823272) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727329300533) (lf 1062972119552196658) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 11745222795) (lf 131952334995480) (lf 11745222795) (lf 11745222795)) (node (lf 64324987412501) (lf 1116978477548142616) (lf 64324987412501) (lf 64324987412501)) (node (lf 12765696388745191309338) (lf 9298122882434240004148) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 114852675792889672658288700) (lf 828737104132898824) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159239) (lf 837769597188259894) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 136353133035544) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 963882483328925760) (lf 7852597349) (lf 7852597349)) (node (lf 3293453) (lf 909808493555908628) (lf 3293453) (lf 3293453))) (node (node (lf 221207) (lf 1135024764781297750) (lf 221207) (lf 221207)) (node (lf 12027736550504854511682) (lf 981896879422521372) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639378441600868458) (lf 860288693293219852) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3522881) (lf 14764703832) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2885787659) (lf 3359103) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 9297978747454954586128) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 112163609231406) (lf 16309215443) (lf 16309215443)) (node (lf 16577880247) (lf 122609640030276) (lf 16577880247) (lf 16577880247))) (node (node (lf 10805715081) (lf 927831143905607708) (lf 10805715081) (lf 10805715081)) (node (lf 65424633258023) (lf 109962840096792) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241869853) (lf 963880283634581558) (lf 6241869853) (lf 6241869853)) (node (lf 2105595) (lf 111060070252556) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 981886984287633466) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078618) (lf 837755296490520604) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040911015) (lf 113263389507662) (lf 16040911015) (lf 16040911015)) (node (lf 3522841) (lf 11409063978) (lf 3522841) (lf 3522841))) (node (node (lf 1564815) (lf 837748699420622864) (lf 1564815) (lf 1564815)) (node (lf 8486466154191170060422) (lf 819754091852234792) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484301) (lf 14966734898) (lf 16980484301) (lf 16980484301)) (node (lf 3244369) (lf 828753596807315494) (lf 3244369) (lf 3244369)))))))
set_option maxRecDepth 524288 in
private def p36714 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x75e11781d6a15b0ea485645e38456178a8cdc03d229a052a8ccc177232f20a43bcc86b0ef1465683e824b0af6102a124c58504911e2e3c581e6a32700e41eb5191a2460f5a8c7c10907a91e5e4358796a31b1f0c408c82f10211efe43587bea31709a41bd5189831e07328c3c665230b0f5c8c1c7eb10c1460608383d4a2ff016c2c28400a2fb08bc35f86b905a145ee07180df005545e62a4801f21d145de398852aa0df065c8375141a2ee4504576832f181945061a29140959f0d141968acea2ef2cec6778333184d45d6105838722e706140db51718332036410151578ad216aa801c1b70f0f1f843c34f458432455a787c6bf06f918467a2900303563c3a307c6110c1e15628b7c18b005545b6414886990d621a28b5d16b22da2bac1988ae6a2db0d2419b8c0aa2d70d2c19a8347163d45a62bd85a6a2cf013c8a8c03d00dd0f561e08039026e448c1ea4cf799ee45428b2c3cd092d458e0c680b30399458639a85f50dd1457e28f868107d613028aecb5300ca2a928adcb4522b30e1c59b51578e6214ac86c83b4a2ab0f2c2e88558a2a7152400f824a86ff0e9c1bf4cf799ee0d141978c1499ef30cc1998cf6a2a32ca457c832d1689453e00b801f00dd453600d806ea297013c12551498b0615fc38d514784d20df2159c2290565451635f837e9a7b35945f183871a79450e2dc822721710ef639b83bca2832c841968b3a8eb320f44118758a27f1ccc876910f0ab21704374513d863e057c039513b845615ec123513981a60a2a1c0c3a7070144de1d386bf070144d60c781d2a0eb1c7c32e86de814301fc2dc80a120ea44c2899c61d0c321562898c22700fe099a83ac7f70eb9328e83a91312266326c1a48ca2a2670cbc19b8cb8a26341d458d8b0d06622c3a897c7090dfe1aa2896cdb909fa36fa843c3c50b7e421c89543d3806e0f4a895c227010a099a3f5c8230fd51dce4118772a25318f431b871aa24f0d2c3325125878206b485490cb22471fb43bac7d30ee944862a285470d95447e29e853f0d9541f62c2907ca23b1c2c38683e508bd446e2b4857b21d94466387870b04860a6a88bc7370dd9445643b8879109d444e39283b28de3032c05f80b30de2014c015511187820f4e2b283d2a17b158c85e476f8c92041c09b82b30f5e1dba887d0ed0e661c6a886c3c90a42147c200510b8d3a1a7c38d5109810a09923d7c8710f5d441e06e8100a20b3e6c1278f6aa2073f242b18fcaa2030494246430587420c1287fc03307a6019c355c6ab0fc943561ce90d4a1fb00cc1e950fb879201540738400849308ac02d8293049143e6184907c885f023421750f78322063421750f58a3e4204015818b040543ce23784691551437e1ce872d21ae437c3d2c7d503ff22043d241ef83de07fc08050f1904e1e0e43c8782a12f132c84b50ef8cde078a876c6bb0d721562875c5c90c4143a61158248a1cf0234218507d845641f2872c3a50779438e35e85110dd943860c384dea1bf181c119828a88c714840738462a1bb023421950db8d82120c27a50d98fba20b6417882ca1af0e8419690d584320eda0f1c3a10466181c14581e3060d434e35b818906dd43461d386c70c1e1c6a867c51d074e1b2438d50cd8b361a820ebc657024a0b320eac1d503d2075a85cc53921721782865c2df020e04e2864c345066633c2863c57300920f8a3aac0930a9615242a28275032600aa355c8730ea91a9e35587010d4d431640588810eed430e36985e0a18300bc421c0f301491d263f3862d0e92210c2ee50bf8e861f8a1e7c3c1079d42f636a85e0a17714e485cc83f10e220ca85bc5b70bb90f5e1e083d6a16b16e42ee50b387a61784858c7e7215f219442150ab8daa199a3ced0ab0f391d363a6885f0ccd42b6342816306391fd63fa90ab90e21f8a854c56700720f5a853c109027142963428163097d428e10681e70a561e2444088248ee3212c3b850a183ce206443c878aa13f11b42ee509d8fea21c43ae509b82aa19b40bd869921331df4417886ca12f0e840a9866f060e1a643dd888110cd01de35e84f480eb01dc0078074a1230f2c84845e38af60c3c02b824a8bbf178c29685dea12b418c0a550938b6e1782848c5d1012e10c2847c0050006423a831c117022a080a231c61f08c51bc60df81c50166080c08a90628ddf1bbc37f86f0a0c708ac066802b037e0714831508f8c920aca846c52108c51fbe43887f48e871d0c3f75089800a000c16e90888fef21c43ce47f18fe21fda845c005000216e413248058e9a201241dc56f07c11d163a2883aa1130d8432482b48f671d343d947f18e8a1fc2843c415210b1d443d147fb8fea21c441f479390e61e4a3a8c7510ff5420e3d8879f90ca1e7a3b4c8550ed142060ae8161005541fe0af815b005541f602d824aa0f7147420c846283cb07940f086b506e21b8483cc7c7110221d21dac39d076941de1768119059941d683a907706860cac58f5077a0ea33dc1948b44a0eb0cf4192833b165141ce0f581f303a536d65af84c71b6941c60c68191086541b60f681f503a541ae834906b20da3ef2837c7070dfe09bc1c05069a0d20b8c16a8f96a0db0b647c5506b9f3241a67d582dd1f11419e813862d205141962378a9aa0c7015c10143d187820f42830d06120c600bc77750639d6a418601880351d61) (ReplayFast.packedGroup 6 0x25642358cc719b2334c30985f30c7e16642cf90ed24a9495e23782a719c9495628986eca4a70fa42325251a0fe0d62927c3e5080949362899116a49720644135249876a06e4923c7850fb949162898448a1eb09a489b474b817243d20a7c151029e0acc3d9874aa44f06149135243831606340155227871e489a920c2a7197148fe0c881d2a47b062c09f81d0a4771c0438486eca4731d8442452378bfe1bba91ac27504f948ce33e871aa463194438d519f8c1a0a223c6c21d2269111e8cf84468ea31d443c6522f8d8e0e028d0c4fb09fa46840e9522d830a0e1c0dc51ed872a47b2338c38f0ce148ae388829aa4530614913c6b506e148963929223876a4886370885f0fad487e8bf841901ca038427984850055487640784aea43706448ef5219a32e05ea90bc0c7028a073a420c7451081485613685d2a42741fc18f52118d9213e2907c5f10ab1483605d80af0055482e23e84f8a41319cc0ac84ae8ce31ad40c2839f0a061c8c1068825104e1f1c3c1885f06e20dbc0db81b90dc21b7c861807f0b72192408385dd107e1fdc3d7878f04ca0acc338860b1065481e01f80cca40b1e0c3c552038dc248063c3887ca3ff062435b8370a3fb104420c8ce30d6613642398515092147ee0c484dea3f318e420751f78822106487f8ce2a3eb0f9c2ac51f3809e43a28f8c57b21d147be0aa817aa3db1c941da51eb832213da8f4c58507fd479e0fa8100a3cb061c28091e38d66137a8f0c5132385477e20c84f6a3bb107404c51db8832118a0f2c6b50dc2079443a81ff0511476620c91d783361b2427b51d587ca11828e9c3e508ca474638884c0a39f082c8e6c72f0769472e3b587dca3931cc41da51c78bf21b9a8e2d0f10371470e2ff80c3089121663ef8858a3831d043f151bf868a0eba8dec77d0fb946ee1548a6890af20b442b51b9855233928dbc2a500e946d6306828aa36715ec8a551b1900a1fa28d7c6b309b946b609c800b015146ae29586e12353217c41351a78182073a8d2c5231f454426309917f221242328d1c7eb0f1946860c88ce2a32b012c0268202a31704fc01551878af245c62b485a6a2d7079c41b51478c26119289ec567230d44e62b49168a24b13ec24d511b8c2618fa889c3e509814426671841121ff1acc87050fd82c61a14852847f0642049416750ef8e46435e281852aa19b049432b82cea1971de40bd50c38dbe158c37046f1807e1bc2859c3c12165426e1159194a12f0ea489e476f84521dba843c3c121fd33de19a90ee9117132484d48898ac6430a443c337212d22161d3918a910714748b84881810a421a43cc3a3227121de1d5914690e745ac67b48718456446a435c39d222521961e090fc90ab00e4892483b8b7e44221e1c3c3107520be39890d6904700e4865481d8cee43323f0c7330dd50ede1ce83b685130e8c1444263844e098a133c22704cd0996113826487bf0f0c1ef43e387860f8a183c3a1060d08f6112823c85170e8c145428587460a1220ac3c508290c0e1d0830286030e84180436d873e0db2143c3a3050d0ad611482b487670e741d943b1873a0ec21d7c39d075d11e61e3847887c30f0c1f047898fc21e223efc7e10fbd1f363f087cc8f8b1f843e247ad8fc21eb23bfc7e10efd079e41781e68f0b20bc3c247d3905e20723b5c82f0ed51df6417877c801b1f4c00647d18fa61f423b0c7d30ec11d6e3e9875a8f6f1f4c3db474f90461d3a3afc8230ebd201e411880690a7215442947a990aa1ea23ccc8550f311ee643587b8901f21ac407411390f2044a42fc87910ed206643c88188f9321e43e44833910220ca3a9c8810ea5205e44088169017220440547c791021f1a3ddc8810f75212e425885e902b212c40a482190ca20823ffc8650ffd1fe643287f8902721cc409478f90e21e3a3a0c8710e81200643888008dfb221c37e487f91161bf241cc8830df920de44486fc906b221437e483390fe1bf229cc8370a711e4641a85388f1f20cc29c478d907214e20f3c78f03cd1e263c881e68edb1e340f347538f12079a089c76d022500363a9800c8e9f1d3c006474b8e9600323a3c74700191d063a0800ca33f1124219436f873e0dba1b8c39f06e1104e1e28412882f0f1420b447b878e11ea8bbc21922ed3c3e1d38f0e80ef147403b43bd874a0ef28a5c22b229545561169154a28b0e9c8a250f98b0a43e28cec73121a944ae2df912aa233038c88c50f7879643da217c3cb085d440632b9100a1bb0f2c86e50a9878242a2869c39f21a5439e1e590e6a18f0f0c86350db8a3a436a14dc3ab0535119e290846689e314742784435879610d2216c3cb085941de117907688c31484230445f8a42117a232c52108c90c6e1d4831a863f0ea418f432187520c821c1c3a707050df61d3837c86f70e9c1bd424b8456092a123c22b048d0936115824c859308bc16442cd845e0b32246c3cd09190916115824487ff0f241ff44c38a3e130a260c51f098112fe28f84be86330ea418c431d87520c72168c22f05a10b2e11782ca859f08bc1674275845a09d2200c3c908010ff61e483fc87f30f241fc43fb87920fea218c3cb086110ce1e584328977147c25d44bd8a3e12f28bfc61320f513e628e84f889eb147427a44f38a3a13ca27bc51d09ed41c61e59070a2a70f248bf45578aae454a852c51f2149)) (q (ReplayFast.packedGroup 6 0x1a23cec79d07ad09361268e230ac2382a126c24d1be91db63df876ca5f3151430052f785ee4bcc17752f582221d02979c3a707524b0608c82d0a56b42640bb424d849a382c95a92bea1cf171487352bf87520e94439835b1c014ad634492b51baa4bc40198dfd07ae38b43f4864925814aee95d8bfe849b0b4c1268dfd05aa4afc70042d585aa381a95fc3a9074a4afa978c3a707520eac122801b05a2151c123424d874e0ea41d582cb0592151c00d824c8117022c13a52ef80fe0292976c7430fc60f5a975c3a707564ba62e8809704e94b9e2dc878ea5cb36d49428b58a5c71dcc09c52e18b7e105296fcb5f100b20146874ead85a60d526dac49d098a36d2402c32f066e35923f9c8050fe53a9e55f84c7141d3a8e06b81e69cd727f41988a009cd3161402d824c9ccf399c7348ea70d1a3a8a734c6910d1e3ab2733ce671cd21a2c73552dd87520eac89d52db8b461a8296cc5c521b94b5e00c80cca5ab01441ff52d3810a16fc20b52d18d161992967c3a707524b36092865705a14b2e2e28600a5931eb443f51a18cde4a4439391a0a24f449c09b52c7870e32ba8c6c07f015144c61b08ba98b7244c25ced18d25392e6e5ce8b9b07122ea21f1c56f008a0f8a962c57907fd4b0e326811108f14b064258664a57f4adc1ab52bd8c92199295dd2bb065a0ccc58752bb95ca0cbc60052b987520e941aa52b78e0e1c5435052b587520eac959c04f04894a662649298a5630e7c35a88329b1f363c6588389194d363e1c683931a3d2a766c7846f08d22a726c7caa308d6363a957c48b098548c632a9230a55b1ad437052ab8122021c22152a98182086c0e952a783361b2427a52a58e661a928d4c72323514a8e06c80db0055472e8e583b6a543061435a836ea53f1a0c19043ef87de166c202529d8ce60564183529b8a0606e294cc1550cda12b2914c2af05e9334e0c2838f19a5331e1c78cc699a7334c91452978f8a20c26e6c4cb098e373294ad07f00560ae418e529388d22f5a8e2c20d030e13fc8e2852aa5230cdc947c1530cde0c1a946c16309854a2e27e8ae0a513084c0bd4d99a51236642658b4ca51313142638b52a50f19b434a5285899636d208fc123023e080a941cc2118d248a45c6528188fa12ea93fcb610a062b5a93ec1470399351635a86b31a8949ee10883930e4a0cec1d95253874e063c101521d81ca184c9295217831e0e02901c515242e480c0154dc582b219cc90e87d895732ae4563846b1b892ae62378469157149e630f80e708c949de8c18660a3bb03848ee516f82b245ba93ac0b5083a1102939c165040549c616991f920d51f263e487d6a4df1e9414451c9843247228fac6b723f5471e558846f1b79334e66981b88b5f144c35e841923be471c278843f03ea120c2f491f508c116b62d6853b0b5d43d60c790f4a4db09a41c0526b88fa12fa934c76d0ef205ca933c1df02e5498e0988207036d497e35986e0a4a3334c0db52418a062f8a90fc15b0631480e0c5813f039d47f60f0836ea3f3046416451bb82c613028d4c52b23521b7a8d0c7c510fd4076158901ca3170f341e584f2a2ff063c0e8516f8ce60c12796c01b029533a620c8ce8997332e40bd4f27859e0c726a3c195040533a637f870319cb13dc0fa908c99c71ad43598d4699bb48040dc4cd98a0e4762669c7850f95331e0c286b5240606e265cc7790ed932b60fa84f6974f11f48524b1b806e0f5c4adc0a512b31d843f641758e8a1f92063cce523762e9c92f8ce5042e11ac6698cc719b2184c90f8ce9018e256465681ed043a47642328cb91636338c1f284fd19ba131c0aa80cb22ee075441481290ef205d40798f2c92b32e9c92f8cd3018e499465640c799ca031c1c49240818f031c5d3821b24be256c4ac8cc719a60304534c1d520da074c9318100818f339453480c723f233a2063ca69174e031c0f6821d22fe32e2063cba724be29a42358cd919a6256c4ac8f27018e02d48b78cb9231645fe5d38ce5042e47243ee87d308d633643098cd322fe423467184fd23f945be5d3925f19ca29a46698f27016a031c2358cd90c26331c4ad8959074a1cf4872925122de462e0fa80e5231607428b7c52108ca080c1f4916e9e4f33945d3925f08d633643098cc712b625640ea906d03a6468479384650316063407983e9005600f47735265819644d2672cce508de29a42348cd9174e086c92f895b12b2334c66380c1220e07540e99263807a01ac921525f99a614545d352578d8e09c41c051f7807a465401551c3807a46e68ca806ea21346a42954ba799a62e9c674925f238644225d3ccd3174e495c65c820b23da1f743c2925f072a140c7a291092372026c07d81bd1dce05bc58d51b9a21247dc66c8469237147de5d392571972082c8f687dd0fa6140c92f91f70881497e92f8cd2a4c31de43ec83b6a4bf144c6698ba724ae32e41058ce923da1f743c287d3072a13ec2838ce3030e1acc0db84dd24ab04a42398496a3bf1af48ef5109a21229a490fc46f19ca47e639a9254a21333a45348ba724ae32e410591ed0fba1f4c416839d12b62564237846b0a0645dc6728cc719b2334c884861323ee033c0fa845f07ca337492e8ce30a0e487c220843f007647e292ec7d3030e1acc0f384a309b9496e1f48460a4af0a9492b8a68a4b31e0c0dc525592b6) (q (ReplayFast.packedGroup 6 0x212c4f88e530da619824f8c641260639343238e34911338949a289f10c824c0c4448e359cf23aaa4f8ce931c4a157438687050e261b9c35089f11d3238d471f49f18b72089c2ae8e371d063a1c36989f121713a661e085b9044e3a92444c5b9044e157475083c1111238fc74c86471d4b468c1e94ea18b72089c2ae8e7f1c6e3a0c1e386d30c8e42e2749d3451c4a3a4c3458e4f1d023a84444c3c1111242c41e94e939d5638949a28e788b1716e4113855d07820f5c3f187e70f1e42bc2c585dc9cf315747438e53006e16e485986d91cf13a1632386649cfb00840a54e778fda37be3b092ee9b9f13fc6e747498e920f5a6e9c09b04f932be08c814a82eb11349a840d1871632ba003c17507ad00166f78de51c4a03446e9855d000a38542db8e2f1c1a42cc36a8e08800b00dc73e80371ba616dc00380051c4a15742478e371cfe3a1c32390b90daa39ba6e9cdd3006e3a126e9ce930102123c74d8e251ba63a147578ea50fda1fa42b086470d161d8442580a90cca19841cb8e769ba7389474287b18ac20f5a068ce2502ae034426bc5611c19055e01b8e0c81a337bc6f2935f0fda4d6c3f18e0d0fd2212c4008e250ec20f0424784fb1bfe38bc70c8dd31c2a08a4088864d0f62020426b800d08f202a405280d102ae08243a98e1d0f021a2c0db82dd0cc94d7e1eb8e0ca6b7389499e82790a3e14847068e2f1c3238546fd83c10ac200dc32383d7044e16fc3f1878f1d3f15c42b78df722a6384274ac2190e620edc73dd0d922ed39864ac83d69be708a43c786491be537be730849a9bcf147c29085710ade379c8a98dee9c6f147c29085710ade38dc8a98e7a9cc338347108e251c5e39843458e1c9d1f010c07986aa9cc338d47304e3d8a3e148471e91531d1539ce01e8e41809e01ca71ac5610a6615c42b78e41006e147c29083d70fd2212c33086d71c6a454c7394e418a3e148472091531d1d398601b85610782147c28e935b1d2a0f5c3f187ef1d3e12441e691011cc208a43c785b70b7e3abc13c8e52a607147c28e8de09d3f147c28e85350c824c0c6f08e9ea6b700dc2b083d70fd2212c9ad8490a6bb0464167535b8ac2147c28e811b091a19043308e8d8dae382271fc51f0a4215c42b78e3f22a63a3284fc3c107a61f8c3f785b71c3e1f9c85787ed0ec200dc2ae909f23094d660d880a8a6af10dc99653558d2620d64348834a6a714d420b442f887210ba9a8c0490ae60f829a7c7470ff2387a8b6c2130e5214ac8b68698a333055410984c70e464664295534d8696222a9a5c72921451d363a687e8a6934cf424853478a9a12329a2c51d0a424d0e04b85d108694d060948496a67f11a45ae533d8a3e14749984b718e1a1c143754adb95b613fc2818b70a677051c0e8533981ae467a6d8c51f0a3a36c427e8db69027204c3f253378e62435406b860d24dd4cd628f8aab0a3e14842358da6a49b17fc92653338e5e0ec241ec83d0fd60f3a6f0c11b091937766f08ddd26630f34880532f854a0d72996c51d0a424cae2e2842ca65301441fd53278d92066c1c0530b872a0e3c596508f8ace216c43087af0fd6423c1eb52238e4a1acc91152938aca4c2a8f4c05b23d14a2e9498bd095b74a2c56d53258e721aa28f3c1e923cd3a9e2658ea6a647157c96853218af6385a98fc28d21d14c0e0409302a63b3aec16f8eb4a637192c326836ea63315e41fe53178e1613c23dac8070f694c5639c86a126271c4431f5311a17642a2982c54704954bce2e28430a5b31744219528d80f6079a924c0f30155461604080a4a1570f1c087807d0e8142a631685dc9c3f02042db84148fe715bc02283e0878711ec3f983c29c2f0c241254e078d7e1ba26fec6852519378e1fc840100a2103a6ecc26f032e0dea657c38f0ccd217610592488f630444326847a826f002c15a408b995e382c6ec813701164ae4700408b9c0e37f416990a91bc638b42b386490f6237e4982808b1c5216c442e4845909621123d8ce2d0c92159c1698e070f62000c0888e171c3e46143334e1f8dae123c70f47b186c2192415a87b50f621ebc403879f10b6199c36a86d71c52387c8958e1325b2133c270847b1c2d42a609482f481071cac1db4047844a020c023800c85f72ebc678838719d904de09b82d58ace38b209bcdfd026e378c16a8e2d05f642ac70b42fb8c92093417d8111215142ae2478e1f0a46386a854c2b30f5e216c332868f1c3504de6fe810700720b5c9889191026d32be7168dd926324b3c70b93131bb232bc1698e0b21524bcc6f193152156381a854d3190a9a022c6fc85b9259e385c32382d31c0e217636a866710ba42bc85e4cafa59e0e9c1d482c923f2040c65745e1a152211c2f04caf9c5a385c7058de31c0e4c5c657931984f638a298bc70f0e0e4b8e13d86e8995f00e41d383a505ce1b548558caf197621841c392e2a62b42a443053139c5a159c705531182e2386a854c7eb21514c3e2a3853f0b554c36009802101994c2e1eb90b10bb942ae32390aaa6130aa42d4408b874e0eac04553078d1a199296cc43b25b14c161d383ab0b8e022a444c5b911114c0e26884168eb303cc977459580d21d642ca530181860ab23f8c7f108294bfe1d592fd874a07bc1564df581ae437a126cdf525ba093297dc54d04e9388e6fe92cf1c2d1aae01983d70d56) (ReplayFast.packedGroup 6 0x57c87454198e4604c4a0bc50327495056414852aa81b1c2c38882c5281a0c82a09c47f097d1a5638f8694a82307cc03b4695841a1a52a07c54f0c41465e8cb852aa81b07cc1c1540b87ca12eaa04c483083213c2a03c03f0295501615b837ea80714540ea5401845608bc18d4695872e1a529d2c2070a5620a441387790f064e940bb46958a06197434a852aa7ff15d42d35251a5420e3c0c29250a7fb0f949f04e978c363a5a9fdc2bf06fd189619d8624a7f3120c88053f7a13236d2312c2110c494fd632b8320a7e71c2c38893f188fe1962312c131072218929f7c47f27db12fc25d816107f94fae1e683c909754fa611783cd0cae15629f3c2bb063912b633981590e161c4440787bf09594f961738fe4a7c7195c24b46f382de3cba34dd081098112b6256916f08e60abc32c46978d361bcc34b53e188fe12ea9efc47f21494f7607482028d2b20a4413886910be1a5437b9074a18b43149445201a40206da9edc5150891442688492aca7b3008400d80e8a7af0adc85653d582c60c829e9c7030e221a82878d0f10a554f462638c5ea79f014423053cd856e0bd274cc21b1d314f2e281839521b14f2628b86eaa78f0adc8a293c583e60c82973c15325cd12be33684aea787054c0bb53ada75a1dda9e0c7bf060d4efe8318164a77b1c6438b871106420dcc10153bb899635629dcc66f066e1a629dbc3e50c41162e10881310722162c0bc53b58242080a9d9d1bd02e540f636c86d520794ec60848478a75f058c18f53ad8f760c1a9d5c20b27530e5443553a790321f5a0edc18719ba497a0ecc1931d3106ee0dd81d9037905f638587030dd105e60be81db02f14e960ef81b6a7474e4402d861f1d5d4e865b984c71b91335e66b846b14cd4e7e5a48d4f0692361a51cca3f08d228e29cec34b16854e6e02b824aa7332bdc618832f18254e5e8668320a72b2bb40988b82a727066c1c1539180b643a298ed31d1d9d35ae2358d6aa71f05540a98d16a71b132c6d0538b8a0e11f424853898e3e197434a538780220064039538582a645aa9c1c04f009a0c829c0d0b122214dfe0188ec0a6fb131c23c41b382ee077c0d9517782320b3286cd17721b20ec29bdc18521454de608f848c815719bc34c40a78156000405353198806014498c5377906a1a629bac86910a10a6614c8620a6e7086c0e653718c9244f29b7c05107f94db60838e48a6d714fc29d83091c2e006c16846f184561bc2859c56521654d5e33e9356a60f157c9834b9d82b22e72924c02f249142a62ae90a8a537083494d476f85be1dba85cc5752171236610688d89ca713fc72951938ac2464a9b4c03707ad424e2b290929d470e8c75151bf841e46fa9b3c729110d4abe33e92aea5430e3c95051ed841647b28efc50d23bd486e287921a87a70f041e9483b844e20ea1d8c73107614d969b29367130a0e1c486536787120e5447a536592e2268c1c788f6a6c71584432536188d631129afc07f0b7209929adc56707ad4d662708432a6af15542a9908100560fb42604a69843629a2996c41d01c211828ddc68523754c7e2ba85770e354c462bd931ea5cf19bc182522d84d24c9a8d1caa108d63632880c19109e90fee02c83faa17317042b485589d5f15f41fe4eab80aa080a754c46f1b093a9610d80db04053a861a782469d3f48c41674e998a4203741014db5842205da46cc4ff0a55235e46b88d90ab120861058215042227d2401c6891b6a132c5ac45058a0a208440149db898e276a74bc6170ab13a4e385908c9d0f1c0c38586e69d071ccc3504e81830a0e2c394820d09fe14ac4148825104e21a43e387830d36434c16f81b69a8f14746a34e79843603048834e6f843a43925f3cbe708d22fb2729c1871c9d2ad655a84691579394610681b69c9f08340dc4e4b841648b2724c649056538fe27e8b609017202c4334e37807638da71ece21035e382271bc04f1c6b03ec0374df388d2362a6f8c129093537b61ec84049bd70a341c04de9870e04e25cecb9d0955379e24684969b9f0c24166801b1c2d338e28f85211d3d2ea628f8b17898a132c58b49f18a3a14840468434911337c49988dea8eb31d0c8634713844e1574973462b867618960bb858ba37a0eca0abcdcf17e50016712851d0a4200149a2858b26ae171421a807902ae18947288e4b0f6239243f6876126b11896312851d0a42171421a80190022389470687b10fda1d8497780eb00de375a312d32d26ae026c712820103e207e4290805f02021d643b087ed0f623a0c0798e6f03a606c451085f708d2289a2c5c58b1c56001471293451bd216e46f3855d0796147c28e8ded092e0f041e991010fc637cc6f5458b9c4a38ac2ae8005268a22242478e350b16392c71b8e7f044e16e41e393108b1738940028e2b111238d44f8858b0aba00dc1eb87e50e8a1fa442593451ca61a2c3308e3d0a62175c2c9458b9c4a38ac2ae8037000a22241eb87e7215e1fb43b087e30fee0f0471a84fb0e0a1c4c28e822700fe16e42c58ba9014a42cc8c685dd0f1e1a841cf835f19c606141c782090c4a18ac2b681b70f0e21fa71ac5351c6a38f62ae80370e9127c624789f11d2e191c7544e35891e39fc3238e8693e33a049a28e4f0782157411385b907a61f8c3c785710ade38f2444ce25268a3a4c4448e4b006e39442ae83d70fd2)))) (q (q (ReplayFast.packedGroup 6 0x12b63889543095a3a0c2ba858929e60d3c19185ff0b821754a9d82a525c6533c14f8621222644fa42cc85929c144fe89f94d6aa8f131c6b854d7967a131c6af513f8c0646743ec87db0f7e214ca6b8db3098e2c9ca148b06895b550c256832329e533d667a8333168512b614f940f2a8617fc2fd85c1054a4b8c3888e830aea188488394cf040a444c3888e830aea53cc1a7870b0e061bac27d87190e2e3a54256898b227d12b66b1872d1abe33c429584ad105154ee38587032a761ba2aa2cc2718820d24576553baa7617fc61b53d1a7a22be42628af2a7a3132c9e8553baa7653ccaa1c5fb27fe103aa9dc70b0e0654ec3745541856e3c3aa9dd53b2a061c44741829f2a7617fc2fd85c1054a0d6ca0782a525c61c2c38187110dd653ec30d953d04564e8e9d1951106123a5ca35801926b21962a9dc323054a4b8c38587030e2254ec2ba86e90dd617042ff84fb053e1884a6791132a3e54faa9dc70b0e061ba43888e832a7554fe74a8c28aa770a7ca0785fb0b820a94971953b2a7a18842be840caa7b533c388861b06b60c8415d822f0ab154ee124840c853315fc14c55398c9200dc89e500d8b6e16e48064c0f95de30a41978c0eaa6f3ea4766824f1ee954d62348c44aa6705542555531aa363b32a97cffb04a6409a42cc85929ad54b610c820d170150c6a188b50a9bf537c6c252e1810a4b82a95c21f077954a61278f76aa4f3c141298ef0aa4b3f9c1298f70aa4708fc1ad5517aa2e0d6aa90c5671fd9547e62384c715dd54765778c4d069230a2a8dcf7504a63faa971c70b0e064b8a9b8c03326e1546617b951786120bd2a8ad5151d963adc1288ebcaa2b545412a824f1ee554567b382531f4d544e2b285611fd554462bf90e8aa1f15fc14990e8aa1b00cc89e550b8bf605f2a84cfc71ed6094c76055078c8e199aa82cebf1f72094c7b455038aea54062b485a8a9d30e1ca7454ff9882131461d54fd9a9e0d145a450dd8c2e4374a3554fb987e53e62348c38a997532c6c354f79882132c5764f859f0a094c7b154f586622c92a79c7030e221a92a78c45921d552061179480a9df00e489e54ed8aca440aa75c62d1b0953a60c2885ca9cf0cdc67954898422082c56a542ba8565222a72c18709fe39426a8cd511aad26ae22689aaa9c71c2c3888658a9c31cbc1db54df88d235faa6ec4c11b31522e1988349164550aea458349285533f6681846919f94f263858703279135462348d50a9b7051c17b5375a6ea18c2a6cc1f30131535e3978630a9ab1c0c38886a2a9a7106423054d18e5e18c442c91cca99f07ac0fd8100a99b1c2c38186eaa997132c5a444a98cda12a2a64c3c9080d531e0618442a98b049424b54c384d2485a900c6b5030a4802a60c269057e3c3aa5fc6b3030e140426e5201a4021b82160c70b0e2200aca5182c105ea046c32c54bda4d6146aa36c19528d9519ea338dbca913522447354bba9760e241ca8bbca9772fd41c38d4ca76f15f49db54b995022a62a3dc7190e2e172c13a947b011e080aa5bc5090dcd52d61c68d20a9671f5c42f92aca96311ac6a8423d95320e5c52d4049809208f2a57c14703a952960a39402a1af1c7c26590d69503529450d838f150152b61a184cb283141e683c9226979b0e2c1c68bcca9571ea43e054a98d363662a53c03b019906f609881bca94b0e241ca8a18978f13f45e354a38b8252862fd8558a9035204015549f8bea05f2a20c2b728820dfaa4ec46f1ac539aea4e8e6b06920cdc537549d952e283c1978a7ca937526c1c98395142d526e514839114d552661f9805c8367081c09881b294ef19b453b54978a0e379a9fec71127fa3a5a64ac4c71929525608d8490a927005401180cca9230fa402e52d7801e4b5aa47c5b92165523609e81cca91750ac19888c6a9132684197896ca90f0e2c68f51098a064422a42c2b71bb1520e15d82eea9031c6438b811d276951fe1378098a8fb433424b547b8126516aa07c3c9281d49069208be528f30e245db5241a7960e1c69f4d41870e35026e0d2411b8151de4cd8907070e2602a3ac70b0e061bac24782f4a8e71c2c38185090dd551c61c48bb4a7434e8426584c516d151be2be8400a8db121427c540f8796503ca35c0dd08c151a61b08880a8cf11a46d6546581b60172a31c481097d345e336866f1a2d518610c820d04262b4aa2fccc909fa330aa2ec7190e2e4252a2dc5cb04e951668dd8d98a8af036c0af805ca89b14eca26501b85b6406a80bcd7b17920e3c6934f4fa0563d3c16f9016a8ab2f3427f8d7699ff05540a98cfe8d374fac34d4bbf870a0e441c98bbea8a7006413a5423867a34120dec3912846491c0de54519ac6513e2348d5ca89b14f431044878e161c442a98659090e00aaa07c549281d512e2e48430a89302240438202a6c34d8451b5447801e004407454459b4213146cb5443856e4514a20c1f3063950fe1e68490a87b058c9f48320a8774fa417a5079a0f24ab2a1cc14d0641333e27e8ccea86f13fc0c390a2a1e3140c878929aa86b20443ee52b58cda055495a8698a86701340b2543188d22d2aa17c48303394fe628593f8a85b14240ce542b919a0cdc4b14de39bc61012a14c2332539509e381871125b550962ba85a8a847082c1c883b2a843151c2a68620a83f0cec063541d830a3a8aa0dc31d0636) (q (ReplayFast.packedGroup 6 0x1122a90c5612a41581e2b496030c01398673080a6a73b0d1c9ce560596e60d146bc56038a8a14f42d356018a96150c2d355ff8aa2150c3005563845a558aafed0a520f957ee8dd9237255d4ed61d4815b276a57e633d831cabef0ae418c53f78e5605549fb9580abeb490c0e655f3806a06ac05448498ec2212485e55f1871e3482af7c3a707520bb416455eda9421ba2af5c3cf23064c1aad5c0192b5557a69818490abcf256c432484390ca1fb43b08842abcb2bdc5c68131180d578e33c84ba901b2064406461d8756187438d55e1843602fc0e955df8be618faaeec57907f1571e0cc95c699bb337436f55db86a239baaecc6c10ab2109427b55d787ca5712aeac419087d574e0cd86c906fd21f643e87df076906f619d81bcaba315e496a55cf8cf2444aae6c61b07e21192ae5c4372ad955ee38187012af55726381845eab8f0654015442b88fa4f8494084bd0e121a040f990810ab210ac27c4e9383e607ec74984f8ab8b12f425d81fb0e221192ae1c21b220d488691083b2aadb55b42ac4cad88be11843858caca423066c90846c18d821b142ac55c18c264232adfc56726d156f606e8464ab7715dc33e8558ab730a3491b55b7853e48daadac7390c7d56ce39c957eab634f4cabe55af8a66164aad6c48f097956ae008806eab530f9420355a780a21012ad2c04f2621568e043808d21190ace32682b28bb71b542b185da9aff2a6c2358d7eab430ea433d871aa41f179c907534d841e01949a652d9812e4b62acdc05b2b35567e2ce85970ab15676588806514b9566e2c283fcab331a0426055978a8a14f42d555959706019456a55938ca6193c38d44c38cfa1c6c32984c2ab2315ec125558f96922a6c0328c36ab1b1ffc3f354098d825022ac5c5a30c7d562609f814522f5561e09e814322f546d606b91b4aaef0e54a7243c38e6208641db87d910d219b434c81552aee0d24336873104320e7423486291d2a0edc3ec87d50ef2203c4198db5095e4a6432584d3021201141e15577869255daac2c6770cea1562a50c5eb2941560e39d83531cdd560633684c90d3155fe33c86a0aafb19e4abdc3e5222607ec23255798b464c9284ed185213a387aabbd289237b46f48ce44af82aa132425755758b36168487655738e661b9aab8c3e524f155be1a4919caadb008c219556b8cf21302ab4c33b0b15559e2e28434aacb160438d55619b1e5582ab1c22b053548ae9158320aac3356c1c28d34a5930e8c30692c90515557e02a845e80e301c4025805108c955761fc805587fe0154846555b83da07d405f9373291a050c951442d8b9a10b2aacc6ff0e121a92aabc5990b3e43b2aaac6bd0dde144c556539782c646ec8529237272d04ee2ce859721d904d628b86ee800704ec0018134aaa715e420185a8aa9715a42a285c32216169a5bfc38916fd54ae1e4954aa9db2f14691838f1add52a65c08c35071e3062a41c38917e5520639687231af5504e2b09368a74709bc9d142998b960a62a07c5d529d94fe633e9412a5cf0cdc97353e18cfa4f829d7c03326b54e4636093f8a55f1a149d752378b0a4e4228cc15d255d053e0a9814e895b146491b42c182fa12b4160952b2906554ca6a85f528e64e1c38880f901fe0a7ca9a940f05ee0bbc01e9481212e014443994a91f45554e38587030dd2540e3199502aaa31644aa7cd9d09fe2f5aa41c70b0e06520c374554b8afa1562aa1d54b1b795476a8e954f2a863592aa7c34706962cf2a51c7290a5542c685883cea90717d416094f30bf64ffc2ff85c12a560a7c177940f045e10142be93b72946520c439954da5ca3e8a73bce7707ad552e2658b5caa9309447b85543868a2d7a160c2a9058154f6009801b00e5276ea9e89db11c954f626584c511ad5306272819c85830b040be543d84b63abe3cb87d88e2f1c5c5c24c1d9ac634ec1c38be08e2f30741c38c2885830b04757861f054a12b4a9a861b0bf617fc38895031d0617049c3835b27921c5ca9e53c9a87a4292757d3c929821c4416095031d0612b475782a528b20d6aa60c7110582540c74182a506b617fc13c95411f6a353c5e79477870e34b2a3ad4c1226551ce00a801d00e526ce23489b29d5f014475742c1854a0b02939c5750c410b0625685fb28ea4ffc1a784030aea170414f940f0c4251ac2ff85c10582008c38bd47308650b0606e85fb095a01b403587190e2e0b04010809527fa03fc93954758e223a0c1ad947728e954fe1f291baa8ef1c4474185ff0b8251dc20285ff07ca4b92a3bc7111d06550c8dd92e4a8eb1c44741835b299a0c8c20293c90e2212b42e085fb0bfe550c30f9535278e0f2427d870b28ee3a5c15d94750cb151de3888e832a9254fc7f08fb50b2251daaa4ce95133d550e2be913eaa7b186c96a946aaa7746f41d75535809e5442a92c1f309e94f9e04a84ed03391d663ac87e2a747065c1c052e3aa6a312a256c2a90959456e0d58f3c9d93549476444ad8e161c0c37484ad2a76540c8ad92e30e22533c14f940f2a2a08ac2bf944327ce528a8adc70b0e061bac27d93c9054a1c4425695031d060d6c2ff85fb0b8254ec971829f281e4e8c310857d237636643888e8322b6353a9d1d53d04561c2c388861b274654f2256c4ad02f9510e2bf8246a2b73a547a2832310e60d141a3944322b62b7a89fc29f0c41) (ReplayFast.packedGroup 6 0x239c4f289d111b6242c10381871d46251cb4693ab13e6144c4e448dbad2614544e448c187920f346fe969327d61c0425e81eb12c600a400f8025002e132c46088bb0a2a234a460c4cb07920f3425e81fb07964fac388846711aa07cc38484f911b619ac0a688c7060a1eec3ea87c3041a061c75188c101065a32463c3c9079a5a4c6fe88c7099625b24b1c32312c52efe33d86a4937b0f2c1e69175135625f490889d49357082c0c381b6934b1acc39286de9343240c4cec515138126663e492a0932b448c1e8499183f21c6a4c6c67b063504460888361056a420c895498988da42da3fac44d26d21fd470f49778ace158c82e4973831e0dea4b1d0e5285525469638bbe92371c8ca1b455787923f441e58fd7089a3f142ab80eb11f226f40618f03006e0204052875d0ec21fbc3f696430829155e8a78556914b1c8c87845ab856e0c6c18c87092c55155ea6485ab0aae3b1c4a885412992152476388a5123525467f0891b126f094c7b745ab9d8e53241e483cd1bfa26b42d5893712a20d341a784a7119e26dc10881550e560edc3ec8779268236d24a8d4c91f4624de48d85410a920f241e582551fae3f447f085a92d4e26aa2d5d4c912a2154c01485ab059a229e7da8f9105ba3f922d5d4c91d8e25442d594c9119e0cfc48d45ab9f460f347ed83cb1fae25447da891b0b560e1474a84d112ed16ae2a085492d1a129c8bc83511ede16ac1298fe0914b4c244538065119d15ce3fa83d0809315cc02444f18e121ba2253c8a5094e2694014801f004a005c1e588f91322583cb5184f091f30f241e5946a914b5a3415684a7134a007c00b8029004a583c2f983cb09e3144c21f44a7931a13c44ce84a711f20f2cb53899108d6229406088cd8a2a1102306c5a3080913c627883c9079611a4b5244f188de2292253c60d094e268438f89632d1a24dc1d183cb079a083428184f10a562094416883725625a3a306d68d126e0f241e586030c1a117c4c844f189962332253c9732d1a24dc1d18723041a140cb49899509e226640c386b3209649744c490531322183441b84a1094e428426e505387920f2ca358405114a168c237899ca0975a4c4ca968d126e0e8ca1b8155119925ceb46893707920f2c06980d72d4a2292278c98d07920f2c1e692110a0e13c48c5870b03ea119c4c88973071e140c1e483cb2096113482956a787920f2cb4556a5a8d62642b51c5f308d22672b46c29f2d19481626584c713a25a4c4e649af82a60e84902926292ef0f2c1e68977242226bab50c1e921c95a7ea988ec90db25412b4ec21d07795a3614e968cad37131c45d56998e4e5a5e2c8934c92c70f241e6866f0cda258c6fe8994ad1b0a84b465695856e0bbab49c67927d55a36b468991133a11b44525691871e4ab2b46c61f2d195a3e4b986b324222662b46c3c90796039c233568b8c26117ab44c2b72bf14a1e0c2820d0e52131446c8829104a209c43487c70f06434c0db82d705be4a1aad9c5a32b654a5e10990d7252e4b9a963c39517352efe5cd8bbf258d5a1e1a58347168d46c68d8847aa7af0d3c9eb42db85b63d0416e8f3085b70b6c1738f96ad0b1b94371871aad07132c5885681886e4232ac6d58d08e159fe9e58b82acfb2e149e58c4eacf70adc1ae547f832e51fab3cc389255959de2868434aceb025421a56738b0219e496a567189d61262605c33b0652302ab37c5c10b861c6ab36c4cb02a60cdc94453dda8924f72b35c343180152b61cb94acacd30fac9e4c6852791599e2fe85ed0ab15996371849aacc719ec95256618e661aa2b2fd359086e126ab2ec437092141e6391850320f1520e27f90d8a02f132c9e54d4ba02e520c5dd83951a95520e1c39482aa8f551c5a1565b88d63152b2cd3d5024a4292b2bc15d2c81518e33c9462885303842145513aa2659567e4855d1f8d594e7f0868d1fc9594639d961681bf0eac06f8095040534ae1cb8d2aac9f2bbc2658c4cac9b057425f4e078e6e381ab25c4010a8a10d2a36c51b09c2125a873d46d0a3510ee21d90e6a7bf0f241f593df0ab1122e1e483eb02ba12fc2458558ac933e9c3458faaac8f09fc91b413786c204dc133442988524232b22c4372595590e29683d696c711ac5b150c5898a0d2c0aa90c5095d590633c84beac7f09a414d51918b32101288ad1150c61000e8c88002a7ab1a149ea563d87ca56f2afed5fd22a558be029962eac7709fc9af56398b9a139c219411382261e2a3b6c1530eda4b9a8e7c387239d58de0c2838f0371076e28081da9767184c1f9846497372e6c5df8bcd176558d606581d2ac67175422252338a3e48cab18d23105a1542e29f8600a8eb542ca3a535989364d6424b4195832a1214279562f8af658b614890e8a67f4cfc5ab562b83e60dfab14c725030e140442e56278cfe0c7c19082bb06b9589621b8462a7f71b0c9fd56238d7e445aa55c607046652ac14346ab8086158435556218f520a1aaedc73b2bb5587e0c8851121c6587613d81d2a95752ac181561b868e46723ccc7990f8158661a692aeac2f0d4433d86a8ac2b4b54ade5613ac26031c1a58c04ac270cfc1a18c4cac230bb41ae560f931a262c01548d391a62344015560d82f2084493042b382220acaa9ac7112a6a0c7a9dfc5c5086525669df820281472564051560b845a09f2b04c4412ace))) (q (ReplayFast.packedGroup 6 0x23bc105877f013653a2497c131121f01940bc48bf819617dcb05489b913613ec0d3893b019617dc224489b939224cc0d3896d126a0aa444d821513421dfe0d3896d126a582c2ea85f512920e2435a9224834f069c3bf88ef095a24ea3bfc1a712c624cc4b6893512861cbc117820b117e0e1c17a82ef02520c8c3bf48bf925e243c09888be921f069c4b1893312da24d449783910416250c397890f0eff0ecc3ee878522ea13ec0d389bd0ddd069e4b68935129224e447783950efe24bc4e687dd0faa1e143e38931128216ec49992a1034e24f616f8fbc926325b449a81870a020efc45f477f929224e4477822f12620bd43bf82ee926325b449a822f04560c8c45f8349065e24c44a24939845e24e4191890f05de24ba487c96d121e24d249cc949128625f4497896d126a27244998389266626b44e489330d6a25b449a83890e5e1f643eb877910be1b74370865d09f6251427e89411276064406592a903aa41cc44d88bf025211b41e5893d1272573c49f497d845e25f2498c98d126127364b6893524f622fa4e4c22f045a25ca487c339121d27062ff80cb2c1526f62ff893a936f01bca8249ad845a175413e89a1819624ea4ceced506c23b624bec14705e925b615282a7113611bc4a145bb833616ea0d3c3950a0608340d395771ca224cc4a0817f0b751dfe281820d025208b43bf883112da24d49d487dd0f0a069cabb8933264e25024b6c20d06a6251486b88be8eff08343ef877f275624d41a683531262251445f8153099605da4b1c22f045a3c3a4aac41919c9186630c829a921714dc353867b06a9240e1a68e6e91f3081c95085030f9649444168171094d239e38487012d420dfa471c01728e902ae39480aa91af054c3bc87bf02ee4b9c46ac1292451233e30f944a918f192484786649183005c38495751d05202eac0880b095d0f2e26383ca9177072c0469206915f19dc2c3489587262f92410c51b0935204e00b86c30d8e567a330c5f50c7d16f61c78cba8b7708bc11686c90705082610582091145155e28186e08aa755ec88d454f90420eba2a4c5690c0115067a9862d1ea914de39c92da8a5b1cec73744f9872a3d1226ac67b063d129e391852a894b1afc8b044578e121baa227c21129c1105e09894e48827144c24c43dd83f6119a1e6c38b09fe4a1a1e5c1551b690f2619f834b018d0c162818f4485571cf473741a7871e45ca089c1e9070100a606581d4802f005c2ab4025864e50a200bd43f002e00a41558025089e23e408980170052131c23488e2804b005c0148025098a069a089d20511a900961e4860c803f0e54b144017802e0c141e4801f080e02fc8a740178792007c00b8305080e030c8a740178792007c0128017019a044c182d693094a233a089c0fb080d00a601483c9115e26b408989cc8223193408841a7898e239a087c81307a100a62a985410a9e15240d3401f87920f2c00f8029082e043c155c4c7119d00a6014810f098e238a014c10f005211bc26388948053043c26388f908d2235200fc10f0052007c01280170555043e0879693079a00a400f8025002e0f7418288d287bb0f74265851511750f7628a890a879b0f249f5871107960f3425e81fb08ce07cc38484f92d26067c1ee851b0826129422b84cb13a211a44f544a5899626da22bc3c90796105e20286390885104e1e483cb11aa233c202844308d218e447143dd8052007c012801707ba144c46943ddad26144c182c4cb1391069e0d389dc821f2674481810f09f60c1425383dd13c2144c46043dd855e154c2a0854f0a920e541ee895511ae04c493d924713790f761ca83cd092e0bbc0948323137a491c9d543bf872a498c923927a860b0a9422789ac821f0c1408789a1021e00a400f8025002e5a6c28a82ab898e234a087c10f098a043c18285530a82153c2a481a78996235a089c469080a168c4ec410f860a13ec1e583cd0556043c4ea820d242214244be89e124a204a48b2410f8556043c1e68113093e3c02089c3c91df9043e087811307960f340d3849f1fa9069e1e483cb1f99044e089849f07923efc04083c9006e0f443f187e90fde212c20b852d0a6a3f4c89e83970cc1044e1e483cd1f9e02040d581a7041a0f342528113072e0efc01b83d11fba1f8c89e87ef26a50efe1e68fc282270f347e18081077e0f3401b83d10fc61fa43f7884b082e104c29685350a6e0f7422b86610e823a74089410f87920f34463808109aa00dc1e887e30fd21fbc400884b082e104c29685350b7616f4087844d2091043e10684fb093e128423d8e710212043c0db878110664134391866089ab0f241e69045093e410a155c3050556135246dc39d24ba251a26ac8db098e1352475d5c921c9135646a84d5119d236e4e688af935a135647c844f8792453c20342ab860a236c289844f094e11a423584d5098e225415588e289ab276415588ae889f0f2422789dd08d2276430689ac889f1cc41ce820d030e0f241e684c711d6231c22690490946135422748eb872a23aa4a3c7dd23d9113e46383c9079a113422784512092079c250883691b70c1446048c787920f2c1e69047093e413a460c8c10052007c012801711a5230626389c0860b0f241e583cd1bfa4fac25e96930cd61c043848711029a07cc0f581fb09f2119c4b188c7060a1f0c3dd87d51182) (q (ReplayFast.packedGroup 6 0x1e843a081e1030a060c0c08971122622348f685031e8a1f643ee87d50f721e140ff888f0df21ac4357828b051208cc11b823504ce257c3d1879f127e25043a785390646253432f813305d5223e117822d13b2175413e809b1ce206ea3a0c9730b76067c9b287a1004e08b400a87410f961f7443d91ed122e25c43ae86b525421c8c10685030f06155c36f88270baa14ac13e888f1ba6069c115894112c208cc80090050872262a447c22f02520b7c17a894e8e8325cc2dd819f26ca1e843c287410f8e1f5443a91ed0ebb08b44b886b50e464a6c4e785568e831f4c3c289730b76067c9b287a1034e09fc2a18551044608ac1168e9d111e245c4b892a1244e140c94d82611ca243fc04d8ce5006a041c4cb827d055a18044cd80eb08d24bbc4c7875d08321d0411a90009d3b1e141178e1f0a063944738c12905ea253449ec93d1f15387e28187b29ba7052c79a49eb8e4227aa6dac1a704fe08b4980827c99cb25cc116809b04fa27ce2fb898a93df08ac116827d0c7217dca82891c8f6747b43eb885f0e4a06141169679139e21723d0c9730b76067c9b289850f4206144b989a3041624b40d3822d0f661cc47a2885d013609f42ea89a113da181ca6889b90b1216444f788e9098e56c44ef49a18bee272a4c4c06511d11e8627f89e713961e843d9c9d308d611a445b82a913d91e8620c852320a116ee4b9822f045a16ec1be837b13421ab40bf818f1312268c496896f13ce243419687a10f6613fc26f47b3903e1f7c8ce47a1834e262449689a112de08cc1af822b08221e8470f8ed50fee20fc8498f6a8f43262449689a112de069c119822b1ed2262449689a112de08b40d3823304563d8c4c4892d134225bc0d382330f4208ac7bb47a186be44ac3d087b30f461d7c4c48973045e08b41bd818f121a24b44d0896f04f610440d382330b7608ac7b28ef1211206c476c851b1d392626117822d06f6063c0bf89a112e6069c4f98ce51b6a08cc4c488f71ce23c0413d822f045a0dec0c784110b760d7c76b8f531ba6146ca63888108d6225a7a9c22b1c3e1b548034f018b763c044824e7192e608bc116837b031e27cc67289a11b6a262447b81a70b762414119817f06be39c42088f0189fa20bc9d391e29ce308ac7788e711da93b5e27e89049dab08ac1168f6322563db2738c7a30ebe08ac1168f631ed600dc8c64989834e25cc117822d06f6063c4f98ce5134236d411985bb06be08ac1ca89891ce209f476a8ed71ec63db4778912b13161e8c3af8f6b006e3b660d3827f045608b42fb82ad01d64bbc05280811fe93b5e00b85550a8615442a595ca9dab08b41ca85bb132e14040d3822f06f6063c67289a11b6a08cc74ec22b1ee139c613d8e1f84563dd24c4c5bb12e60e544cb85011312374e115822d1ec526264b9822d0baa09f42dd835f04563dc47b585651ba63db4895898b11021fdca63883f1312228a6e9c0170aaa150c2a8854b087255b26dac961072a23ca672c917072a23b24f9c973034e27cc4f2823319c927ce117822d06f6063c1be86ad134216ec4b0896713e623ca672c22f045a0dec0c7837d0d5a16ec48b892311da27ce10585012c52273c91249e584563da24ecc20b244925ce1528972939b0ac47fb49c9845e08ac4e649a1845e08ac116837d06f61c249e2497d83d643924b9c2a712e622dc23789ec92e727644d682a70456268445982171392278c2dd898112fa58044a489730db20e3c27d9531120e09ec4ee497d845e250c46f895700ca0cfc1c68ed712fa0ac44b449c9842e069c069822f0a8608ac2a584fd12e6169c4a188df12ae019419f89c91da6263411989689393255c46f854b0a86169c0d383a3045e009c00a8351263a25a4094814b02a649a44e48189130125ce391822f045608b44a4951513ca255c1c68397130225cc48349e58646250c1a689e911be25a426588d7282926864ec89ad034e08ac23789e5116227cc4a4951513420d344a1889f116a224c65dc2330b224d9a4f9c4fd034e181c39182a7004e150c2a5822d002a16242d389431126268444e88a913d6175413e80cb112e052c0988f3493d7445492f49e5935a2764153846f13ca27ac28388a893d7150c115854b1d92169c4a189a11f6d279627d8503112e22a44f0c0cb13bb087491f49d9854e275644c846f124d274627d84fd124624740c89634939f17546e949cd86a226324dec22d1ef926b600e801500dd2686117822d113a0e341cb88a112e6225a4cec22f045a26724bec5430a96252476d83510b4d25b61278f6e929308aca8249458a261bba4a1c22f06a60bba4a0c555045e150c2a8822b0a964f5449f834f13b524fe117822b27aa15542a185510a9626344ed48e5931a2392455c01d0a8608ac2a580152b06169c4db42ff86d60bf417f916a834f069c15088aa92771ce4ac549398e6a577a49ac8cb098e264a477c8a311420e1c44b48ab926a069c47788ab034e23bc459846b139d22ae2378469115524d614f81a69267549c758493183f60a6a477c0e70c3e558a44dc515028e126a3bfc1912c11069e44d88ef034e25b449a822d0e621dfc4a489630e6a17d4499827d013653a427d84ff0dda1af44a0477f92da24d4398889b11de082c117822d072a140c3bf89330b760df44a086ad2c52489404d85d52c151dfe4b689351136) (ReplayFast.packedGroup 6 0x1d7427d86ea8ebb3d144a0835c8ea30aa432f8133034e0e8c11785430456152c116827d013603eca8285a70cf61d7419086ef029a13ec3a987810faa06e43a7d1c911ed19860998661055208d448e4661922e1cc4a9688ed0266069c1d1827f045e08ac11682ad239217d43ee827d03ce026c0a694e9064213ec91d465f803a00544e482a5054e01bcb00894913a916ee11782ee8307069c1d1822f04561cc48e487dd0faa079c0c188328b1f13fc8704237846e0a9c11b858f124e0a9423788988b1f08dc117822d02663c3c152858f130211bc450458f803a0054037822d1d72069c11785430456152c11689bd1f0a169c4a189c90b1e08cc7f882b1113a0194461458f91e60e2c4a54237846e163c29cc5391315163e0998735055217d4451846b131e184c2c7899f2b16261a2c7c22d034e245c115858f12c208cc7b1458f8e5204cc15488a308d6263c30987350cc2162448b822f04564f544c9934d119508de11b822f045a04cc78781a7137a0e141c388f111da1cc42dd8735055217d447780d308d623fc30986610b1223ecac589092c360d1c3ec87d510d207fc14482850df608cc2c786988b7708dc4de83870a7223f22c7c94111e514e611a8132846f08bc11681331e1e08dc4b881a704fe0ab4117822d02663c3c48981a71142034c47a820d0e6a17d413e809b08d625ec3098539050a08cc4af855f0adb1f743b580f500ca23222afc22f04564674b0d8323131a260a29cc91303fe1f54b0d89752b16260a11bc22f045a04cc78782a912f208d62ff8db48413140493141e58cda05548b54133826616ec4b981a704461d3c10481e5122e24b4489888d0e4a0aa46da86b5124e1754303823723da082c11a87d50fae53443e392b110be15b436e855f0ea108de4968973122e197c10c9224846b14043d941e584121d3c09985bb12e608d40cf9365046e0aa41e281a7044636d42ea879f12e2266c35a81850c0e1c8444784cf0a021d9492f81e50b1e163443d88750b7e1f4c3e384dd2542193423485390ff24b82447c0eb0a06083483c9201198e4b4c01a8def0ff91e7e6da85d50f3d1d461e286b52542489c36e86490b7e1d44969479fa3da1f5c42f8725045a155c28186b30d6a26044bf84691102141c80a423792e616ec11a819f26ca08240998411055227b44dc88e908d2274ca358fb507ca131c4ef423584121d3c0998411018608d4466890c846b1d3c10480c30b7625cc11a9365046e25c41c694a5129d08de1c98389111d08d63a78209018604cc20885bb12e60aa46da85d5046e1e8411a897112fe1acc10c896f244908d63d082a91b6a175411a8589088213ec3b28725296647223b2c1a71336265c30389ea846b0aa400e822b002a541403982350ebb086410988ca846b1ad46da85d50eba266c3908235255a11a443d898f105a51ac25383e512691d766da85d5244a13ec220423792e60aa46da85d511ee23d435a82190e824892104c74f0b7625cc0d3827f045a0ab445f85f726ca09f404d879f041223dc48688970e4a034c10a83b50fba1dac11b4209834e1d7445b80d30b7625cc4d1820904fe0ab43a788bf0f3e08b42fb827d01364d943b280f50ed21f6c8df88e88ecb16ec3ae88b7034e09fc4b982ad0e9e22fc4c4879e8ebb25cc2dd81a704fe0ab43a788bf0f3e4d9449f88a312ba069c45180d312e20614104827f045a0ab42fb827d013603d43b2878310be1d724aec065119524fe4b985bb034e09fc156874f117e08b42fb827d01364d9409996291c3e26f42df808525a64214133479f92e64d9448b892d1226387c476474f8e9e25cc4c5474f8b761d3c4b981a704fe0ab411685430aa2180413e80bf12e64d944e589791c3e23f23a7c9cb0b760aa448e822d0f3e09f404d9493033e0bac1c491c90fba1dac3a7479f8b760aa413d879f135a27ba11bc0f500ca22e20c1c66b287104ce2dd8133046e25cc9b281a704fe150c2a8822d030613ec49f82ad017e578413e81910c0225bc1c48385294a25724b7c98509fa25fa49fc97326ca22fc3cfc93f1395060e11b897326ca08b43cf88bf030609f44d0893f871225e20c1c9cb0712060a3cfc237111a25cc0d3827f055a25cc9b285430aa208b405f827d0c021e843cf89850726223ea52894c8f3f0e241c289e70f3e2572446c92d0712244a3cfc73104320e2435b91fb103e205c3ef8825105e14ac4a0896e846f25cc9b285430aa208b44d18971071a253c3cf827d046e0aa4a5286008f43064428795e0846f069c13f89f3055904ce09985bb12e608dc4d188f712e21e8411ac1a704fe13ec27e89971316064445f82348f4325cc4d187230d6a08b43cf827d0baa4ab443d87d323f6265c2858fb68f3f032c4c54237826608dc48687410f3e08b413e8fb71342150cb228fb08f3f032c4e5474f834e009c00e8023002a086445480d301ea01944694237a3921f5c42f82370e83148c7da46e1828e0d72358c2331ed11abe1a2832d1189197e0d3827f11da274448e821b117e0ab211bc725026616ec11b86e1045a175413e91c90fba1f4c17591fb0cbe1abc06188fc8d5f524c7db84391f61197e11685d504fa032c7db850b13850bae0c188f4846f25cc0d3827f0d661ad44bf88f5032225e445f850f046b4aa41564183819625e2099c5bb12e6069c111819f26ca))))) (q (q (q (ReplayFast.packedGroup 6 0xa0c1818365131608640c14511834e079411586b1060624721b2c2a50abe08d41b2823703ca069c117822b124e22ac4ab856d0a2225a22b6c55f124e0d940f28235003a08ac00a95db2c0226da2afc46f046e08d40998365043a1cdcb0f88b10d6e22cc0f281a7045e08ac44c88ab0cbe227444f851184662732181c235138204ca0f2c1e5060604cc1168235017e09f42ff82a9054a08bc787898b12f20e144a982c106ce271423489ba86cf03748464303802e04cc1168235017e09f42ff85550a8615442a590712ada0bae28895e083cb08d40f282eb117e2472175c36703ca08d417588bf13150bae117822b05d60c8c1a2834711ca1aba175c2eb0abe069c8ce87d90faa1efc43481ff06061cc417583850abe04cc0f28735045e08ac235856d12ca269c4dd93d50bea446c4df85bb0b4619b44e3456d8ada07922ddc58912ca254c4d389410b461a644e3430381a608cc142887906c21bec181456d917e08d22afc1e5046a22fc45442eb83ca08d40cf822f045a04cc78785f505d609f21b3c2a703c90d8e03280f485ff0a9c1ad41e583ca08de117822d02663c3c11a84ad12f10796099823506ca5a741918737043a587c00e801503ca240c4a1806f2c0212b411b8363113e231448882ff12d50d8e0d3860707460d8c44c892b124622f406987270cde062435b820f27090d8e0d38607074608cc1b188b1112622d435b91a086c7069c119860710f21ea44e381a70c0e0e8c393866f06ce0d8c37e4237803a005403781a7074622cc49389e311be25a44f480d30312083c3b68361046d0796099823506ca5a741918737043a587c0d383a3045e08ac2b681e51166249c4f180d3031216ec4b493d52bb6275c4f488df099205541078065197107961b28133046a1cdc10e961f0ada069c117822b03ca226445886b70cbe227c158855e8cbf08d409981a70c0e5a7419183a3045e08ac9ea95db115a22d444984c90cda1c9c2c8937683cb08d40998365043a1cdcb0f856d095a197c3a386892c02259439381a701a6181c1d1822f003a08ac00a93d500de1d3c10782ff124624840c486b703c91d3e013801d004600544694747938e08d432f95db12c9197e48e85bb8562069c117822b0abd0d9e33785bb034e1adc1b394ab124516ee3378727034e181c1d1887f0f8a1eb467b891c8adb04cc11a84ad12a514e619b88d710510d960d3827f05590bfe0328591133908de0d3822b045a08cc0328ed0846b14e415282ff046a08dc117822d02663c3c0d3822b06ca11bc4508897115222641b0838b0bfe08cc44e8ff9128618b445a936711250d963a88539054a15b417f8235046e08bc11681331e1e069c1d18981120e22cc1b283610716034c4ab894313d21db446f45398ada14e411a822f045a04cc78785bb04fa17fc47e838712f116ee117822d02663c3c11a856d0b760e1c4c0865f08de23ba32fc22f045a04cc78780c312f116ee117822d02663c3c11a856d0e9e241a2b6c2ff046a08dc117822d02663c3c0d382a70bea0aa413e88ef013616ec2b688f511da0d84119832d105e1f643ea87bf03fe0c0c37d88788adb08540d380d3070e244c2b6882e8b7708b409982a705fe08d411b822f1e1e069c1158971122e0d842afc2331ec90bfe11a822f045a04cc78781a7074608ac17f855f054e17d4154896111ee25c43a388a327aa0e2c0698993129e1d944a085bb069e232c4cf81552695157e17f8235045e08b40998f0f0abe197c4c0896913360e2c4ab834d0b75197e17f853905fe157c11a822f045a04cc78782a50cbe11bc44f465f803a08ac00a89c900de580423788a111320e2ca8a834d1139157e117822b11ee23cc48389c9054a4f5439688ed1172242444b969712010bfe11a822f045a04cc78783ad05fe157c483865f04fa1d3e23788fd018623ba32fc5ff11f9157e117822d02663c3c11a82ff070e257c2af85ff12f1157e117822d02663c3c11a8387072225344a0827d0eba26041d6822f045611bc74a88ef064603ec4c689132c02545217fc22d026617d411a822f1e1e08ac17f88f511e623b41c2876511e2250474a8323068e263448442ff845a04cc2fa8235045e3c3c1c3839112be244c4a687650abe250473d4235845e08b40998f0f0cbe0bfc4af88f30e9e258439882350e6a17d413e809b29d213ec27f86ed0d7a259a11ac133046a25923a7c2a5054e227c237896885ff0bfc117822d02663c3c0d389e50466244a17fc22b1ed208dc3a8822f1f16069c119828105060e8c1b482b105fe1cc43a782a7122d1d4610c8217041a23dc15288968e9f1cc4394872d133627a44a189568cbf08bc11681331e1e197c0bf874f0bfe09f4061875111ea225c0c4846b120a477c47f475182fe08bc11681331e1e06140c388a112fe11ac8ef897a8e9f08bc11681331e1e25e40c288fc8e8f25c40c288f68cbf069c11b865f05022792330d0af0e8d197e32f822f045a04cc787866111ea25c439889790bfe09f404d876510b9198632f822f045604cc0d383a304fe08b43308751055a17d413e809b29261d943a7879f041a1d4c0a683210a2648ea3cfc22f04564f5447b89011e8a131c45c474f8f021f54727874e8ecb04cc3aec4fb0ddd1d4632f822f045604cc0d383a30ea217fc4c5821923921f740f3814d06320c8438087090cf6) (ReplayFast.packedGroup 6 0x7c699e8e4280cf38bc704899305a605dc71082e71bfe379408c8067000a376c0e5940680cf38341738de5132637fc4ca81f90fc61d0c0f88df70af60c24990914b001e019a0fcc567132637fc16981771c424ebc6eb803d195e072c9b48dda83e338744b7852103f2019c98c81f083f3003c4c281f18eb23842033cdd71c1a0b9c6f289931bfe26544c582d302ee388438681f9275e1fb43ad8caf0a2e072c28a80671bee0c2489d8deb23f1019e6ed8dd7006605dc10081f100ce0404079933523322aca4b7c96f1c3126564c58e029327382416e8e2e932328242628a0e931f003c7964067808603cc033498b9c5e0b8c704498985be46024c3c50309fa2e8a4c2c51f0a4226024c1c17107a926062bc840092ff0aa403a497d8c7216b24bdc97b067e0ce459d497b95da0cec6134979a6623a224bac03d029525ce2bd85a892e3253c5aa496f9c5e4cf46ff82dd1c1125ae29a90b292d34d1c21a49658c7245c2001c0390005253614d82ac827300e44ca81388eb3127c86344999bee38ac7088e0d1bb6386470e83d3093e1d620bbc969093225942b4817709f618e4061896f129a151c32085a70d1238346ed803712d525be27d934892d738bc7068dff1c120b7489e496992ca12642b4896f224a25a44b583d909f6253420385470b5125a60bb84fb0a3a148401e896900dd25be4b28639093125ae7088965093205dc27d851d0a4215e48868969803209ecb04496592ca13ec0bb8449129a15344f849538c8e19244a98e1892cb05dc27d843e92bf147c28e8e5b26623a4242ac51f0a3a397c9988e9a89af199c29a90bc8933389442a84991bca135c6718e2f1d1a257c70683c104ee09ec6fd91431c55257e32086472606386224cce0d1c5e13ec094849923264cf43f68dff0eea38f4411485589f638bc7068ddb000a04a442a849912a74cf46ff4951945213f4512494392862f624a7c4c71b351c1672d844d1cb112c640884b08c57084431541778a3a254c0bb870d0e0a13ec37685f512a2253a4a9c1770e1a1c1427d86ed03e207e4b0e417792be13ec0f881f90a3a14844ae8db112a657840e8812912c2131c109815512d205dc3bc87d921e644b4153896524f636bc2358ab292d314744ae896112be254c3828323067639bc4b2495f89f607c40fc8b712676257a4b3cab309fa2ab24b2cd6109fa359a4b0ce3f16b5257e28e895d92ae2f9427e8bde92af13fc2818dba92a714746678cd492a311a45f084ff1b71253e28e85211b5213fc5ed494dabd2126a4a5c6470c9239fc99e8e5681ab03548cf494989ce59c24a1d471178125069858ad107122b4a49fc38921b1239e1a688e728820c7437f897c92771cec4be95f88bf317a42fc88c2926b00ec8dc492d842604c4281926724c5249e9e48923a46e46ea490cd9109962d2a48bcd8b098e2d2a09bc6490ac61b542dc866710b61fdc3d7813692274c9c1684847908e057425e49118cf21a92315c1550c5508260c3820891e7140447949058a1e06444824493890a04fc249405980b23aaa486c5a10b361562485c19b0d925012484c4830921241e44f81ce920b086c8d34903859e41aa480c5a3121523fe072802a8b5f33a42d748fb818a02cc44848f788fa49ac284941091eb061c1ca91af11e6207c0b8900291e7061c8d793a7275523c691b84632b35211e25d91bb0cfa0b322a5c2a125d101762a5857b0af201740154807900e211a477c6b309fa20cc41284a6901b15f4ab244a98952203426c4017802e599a476c017294123a600b95ec91cb005caec46c1802e1b02215c0170855237e00b95ba91af005cae348d3802e57d2466c0172b111d2e00b874a9197005c92148c9802e556a462c0172ae904ee00b813a9187005cac248bf802e561a45ec017242522e600b9556916f005cacf48b5802e483a459c01727f922c600b8e96915b005c53448ab802e42e2454c0172545229600b92949147005c90148a1802e44ca2d7c0170b5d227e00b91f6913b005c906460f802e183a378c0170de121c600b88709133005c8874897802e43b2449c01720fd224600b90808057005c0154559802e1562447c51524c9223633d939690832c5c063482f886e4caa3fcc65309c612323b8c2e510961dc489345438aaa150c2a8854b13b51fd642085928f8b00d484e47b380ca3b4a3d6c22f04560d3c4c6479f8c2624ea3b6c3c126d200dc8e04015804e0074011801511a6131c4df4765936626a23aecf851d711d4611993668e9f00dc1e847478b4619e499246b183ee264211bc20d046d1abe10688a48cc315943fa465f875a25422ddc0dd2d0115b635e94b6831719d40c5455f869e5a22288c0e51765121e0ad95f6885319d4741436b8e6252021b4c50728110d9630b842886070464af74283802e09fc0d3917a8503525c24d4261871e480211bc723221108d62aa8486829f08a40a74223a1ba56f20dec211037907961cb94188317151c9f74183840e435a099c3851799042e0c5948c80c70394a484061846e0794181813303061cd411a85f521c60aa4153822d04fa026c4e186b70312188c36681a70746088c454898b11222474069821723921f743ea876b03ce1f1c07a90d306e2018c0308fbb0216098433085de830707941158f69060614444b2822d03ca3df411b822f1f160dac1b481a70502)) (q (ReplayFast.packedGroup 6 0x29a602593ce944b225c37349f38d8227424f8d683018d27be04a81a893db230c4f4c2c10475279e04c802a93cb09c42e9475f806a1dcc3af91ac93c704740b249df9ada0cbc68a45a589aa0c7c2bb85a4899f14d42d8847b099e10d24edc891097902c6058802a93b30dcc13e49d7893e0b32383c7070e2a1a924eac4ef13a1274e31b942493a3173421a49cf854e0d5a4e6c2330e4a0cb4a1e83b6939728d42358c388f070cb41198782939352c454549c78d8213da1bcc37904e9271635e819c83431b040d04813874e204c0f849c3915200ac24680b11383235c4dfc421013126f66628469197d26ee28184fd17a926e60cb89b7832600aa49ec0950865239e2b4964490130cbc1a48d0e824f056c09347b7927a3cd23c1c25b1d5e4672038d5bd00e10dc661f8a352b7a53e20a7c8df0d3504ae15b88e6808f1adc10684cb2946209440b90e1078a061c26e88270f061f1c41487bf073e1ca47298e5106e20dbc98d9263010204bc095814f2586428c40480470f6e4a4415949b3a2aa171c221498987d646424c2c47d0a0e4a9a4bcc8a112df0a0c14d495f80ae014c0d4495983ea43dc838861708c9210e0198842926b00f411b49078d7e1baa44fc4cb0e524ee484c966c9133024c0d448878b220d2c34b4871843a462242ac8710a91208e0d488cb046d01663428163272e596401588a9032e06a2002c00500b1203600291b88f63001449a47af800a20323c7c005120d037e00280de8eeb00149ee4771800a59ba3b6c0052d091d6e00289588e370014b18461d800a1872389c0052769130e00284c28e0b001474f46f1800a5122368c0052b25193e002954a8a630014ad04521800a3a9228fc005263d14760029128893f00149184499800a494a08fc005023d10be002889e87c300148e143df800a46521e0c00522910bf600286f0856b0014885423b800a226211cc00521a108de00290948407001483141f1800a1c6a0d4c00504050686002959326f105de46186a4821300ec71a4107800a06fc84a40d1800a01641fe40678a8e193c8f98320800b14840bb8e210eb638340688067013600dc0029319020e17546f28e11091e19848888e1509321f8c9a289a90fee58ec6fd41079c5614843ad80d100ce001498c8e0d006e05dc710851d105e384470e89891c2a0f4424f8081089a1f8c3a187ef07be14c420a40679bb6383403385671c5d019e70681071c4a03441e787e9109626240338e1d1c5e191c96841078a421d6c98c842f1c1a384470a83cf089a25ba068ce2f24aa0424706856700720f5c3f187ef0e8614843ad87b1263205dc710851d0342034442a8e59105e257c11d817503e2569471940d19c1a159c01c83d70fd2212c3f687750fc61ebc03386490e26041c41182b529de199c06884cb046d06863f787430a421d6c3d8931902ee388428f851d055e4cc442a8e89105e257c11d817503e2569471d41099c1a159c01c83d70fc61fbc290875b0f624c6428f851d034204240d482270b7208e411d842f1bb908ee28f851d12be4b84382844d12f108e6706856700720f5c3f4884b0fc61ebc3d88589136e0f0403386490e26041c72494ef0cce1e3c38f823b110d06a60d08e0d0ace00e41eb87e910961fb43ba87e30f5e019c0bb81a90c921c4c0838823056a199c1038cd283530424706856700720f5c3f4884b0fc61fbc3a185210eb61ec498c806703e24d144af85b70352199c29989b3089a105400483e0835308e4084ce0d0ace00e41eb87e910961fb43ba87e310021ec42c489b70eb6017c03381090c8e429ca83918f0ee24ec4a7782070da2222a0d0c9bb1372068417e86d1035208e217ece0d0ace00e41eb87e91096019c4b5866684731b544c241a1844a38342b3803907ae1fa442587ed0eea1f8c3d789b700ce192438981071c92208c17e82b50cce081c1d082390342489c3b6928d0f9526e64dd89b8835338342b3803907ae1fb43ba87e310021fa43d88589136e1d6c02f80670212191c853918f276253bc3b881a9111526e6706856700720f5c3f187af0a421d6c3d8931900ce49544d98661137246cc17c936d12be4d140f8c1f11c9926ee706856700720f5c3f390af0fda1d8403f90b508de02924a9c62d21691ec670e8e2f1c1a00e471287b10fd2212c033895326450f0e1a483c2936f26dc71749b99c724d1471849b780ce38344a994ef0d12147c9e88e1c936738340338e8b24aa3a2499e8e590c921c4c26594ee935b30e4234846b187e0aa451a49a9809e47c24d1c2a91afd26861548a5c933f055490c94a2933b151c29f85a893371f64444c79704b91d6e6eb8e1d1112019c71789530d1e1d6a4cbc0f3210d10be0bb8e210a3a1484217496f8fc61fbc97082771bf5222670e8dd71c5e25bc03388891752031a4cac29d048d262e20385790b4d2226701898b05da04a44448067131237fc7068033275e44f43f18801098a4b0a4c9c28d04f9262e24b81771c42123c99e82f4929714fc2d3488980ce147c28e852f0c821924323898b111205bc4c9848d02060f544a549939316125a444c51f0a3a22224c5c1771c42123c1768e5c931305dc7108e19091e37924b7c68912dd261673a933d1ca925be0338e2f12a61d6ea868e0c8eb3354c2638b3a8e27159c4c4470d8c8e1c4a100d1f1054245a20fcd331092d) (q (ReplayFast.packedGroup 6 0x9c49f44eab9d563e0a728c0611ca1467e9668496a32b125c24d850b091913a62748442a327110c21a91498a0e1122864d0c9229146469c190489f270b747c9518f868a2c428c5cb3b02622f028c2c8f9170d46061a48b80a2f70d1c1a28b64a2f325ec60151738a36139424b48bda80222f26c5cd8b064a508a8b6c70717510b1e03082c70701459609081a8a1db0d144a090eca29f0afc1be514ba30a48e485b5149967a0cb459143b3a4de0eca8a1c061115144ce5c18c43072a309a882c5031b113096920910496ff30945bf4cf999f22d1a876c34521da2ce270ace1515f53096a548395070e30925bfcb9116fe2e02895d07f06f944a63929220a24f491c0dd51258a36123c695c6c10cb132960458e5a858f09c4163837e8b7b16f46524133826634aa891d2e927f6455288fc891097d44561c38d349ca3183c728510fa7762cea886c2131679442e6138c79046633ba09dc13b1cb944260498274a20b34845e1838f1acd43fe3fc849aa1ef2e7c6588395199143c62718496a1db0e1c72f4e9f9d3e2d22871d24b0b1d43764d492af2ba1011e27f80469bff37fc0f850d791863a0a30ac615288543462cf85589c6b064471a50bd84160eda7ffc2331ffd42e691b8936a16348dc20450a7a46e5452850c6bd03e124de76389371fc138d60fb86b1031e38d284cc21b0182040284ad2a90182479a127cebf049e3da2849cf991f72095475f4e61806e3982847cf9921133da41288fb880b30ea402c49e383e6278c3ad82f49bab0934700824f1ba942162b290b10bb93b768828edc8a3314649f0802b08461562841c231048e0f0612683c09d4b1ce431b869d102525260f886d112923a92491c92327a9420637f870b0c7d11362268b3b068e2d4a83fc2bf058a0d524ddc9bb17b213fc6cf507980c2074c0ea803d119541c66dd8f2ca0c707cc04c8892814700dc051874ea09707cc82586550641416e465875aa0b3353c6c493cb179d414e1bb812105a141462f785e50c7618e468a504f8702064c4eb837ca09b15c441e504b8332065c36550498752224c01581a902420c82823cdb103514116993932aa087235c49e501581ae4b22803c2f523120b42801cb8315da310c0f28c0299f330d41998cf8973b08cc5ce50018e4646aa451c0c1043607bca6791e7020214844514ff98182479c71240078ac2001c2c94ff798c2131c57d4bb387be2eca7fac40d28b13fc6a4492249fab00642004ea7986e3a9c63f44c3898656642ac483d8ac220f2777c0391ddd3f4e1e48fd306720d045a24fd39fa6031a28cc15d0a3137ee3408dfa9ed709447b54fd386960d1c5874fcfacfa30a27e6c3a703513efe15c81269f0b2b2c57d8aeb003e2bd27b6c70126253d8e0158f538406047c24b4f2d863e59ec1904f0191260d6a2cac2530b293b665788c57069230aa41ec83d0b2513a621a84e908913b5e04a88d708693b56ac691109da30d2c1a28bca9d573dbc7e881751fad35661f6802a8fe3132c8b645bf85da0c82226c34b068a35620bac5bf010a11343f881749d4f08cc67d4ea58b9a1b2a74fc4c71b013a76030802a9d370ea42ac8dbb093e506a74bce9519653a466148c45266e2fe2493c3a90d0a249c2e781f09d1b031c2658b129d17024c0154c3b95da131c61d4e89ab360fe41fd929e9cff4f54acd91ba9cf73664a2c959b27a939d65728aeb067a2be2738cfe104aa3b1a3a8ccfb186e361c63f875116911fe63fc84968d0f15dc34341df89fa077a72fc94115c1397639a86e89cb7127c17a4e598caa0bba404cb5516762b5400f8b4e900b4b7c402948b1679201640488049caf07ec8464e5594c619745604e518ba6156228cc4810979122e9ab848b0a31393e57584c718593936241851a9c931b1c361890c9c871c9c34c4de58ace503c7f7438387061b0c6f24bef8da2125a0d0c1a103e1228e06c88a282af055c28184fd17dd380e2bc959884730e9c0f882391c0538fe38a81fd098138f60a0802a8f6b1ed49614e3b8e1238ea6bbc8c30d412f1e2818bc69a4b35dc9568d248e9702b43a54e3b8ba636ea71cd38d16a11b2636493929c6b1dc43654e33898e07926d8c0191b6138c620e908c9c5f00141ff4e2b92be0912712c21b039d38866dd81f08d470d3c3514ddd875607c43428ddc9c3f53fc613967f1885387633d834f2cc1386639985309c2b0cbc60b4e118782092a706cf9d089a3e7a423c1d7108d38262e18e038d8615626ffd2330d0215626fdc3eb0b0d37de2358d5c9bdf1b2c0f84deb8cb2047c23f81649bcb1b1c2ac4ddd87561ebc87d4ddb89c24d0a6ebd3430a1a11226e9cf1b0d163c72404c809066e33c26ddc6830cfe15624c8cea7132136d62e681f09b6300840b24dafa23e07c26d4c49f20ed364632a86ca9b1733bc1958d589aa7018444b8cd299d333a46a9905b0d1e41526a9c68d0d22416268ac8c30d4533a681590270d16408a672ccd30e125982671c0610e6a22e43744cdd8462093424f83170ee21562669c7330dd1333e39881bc998f07d40f681d0997307240e181a897bf545c1ae4bcd857a00aa5d9c16503510b1e16385589753230c11d4ba3ac4e0d6a2cac0430ae216525b8d42111552d2e1728fbc962f04640154ad181fa03dc0d441df8d66129c4148825101e205c25581df09b92ab60c386b319b9) (ReplayFast.packedGroup 6 0x504c1ae835b00a21cfc8e883130e221704824862108b2418c4f3832111060bb44104313a3a201b4030904b1246378c1b385c52596410c17a81a906f6080c2178313084e36ba825c30b023a0c340d4802b0ee2412c0f84ddd84f212cca09835b00a20ab46ee85fd0bda480ca0f806106b636ec0289151229a07ec96883209bbb01448a884b3055a018413c941306b637742f585fb1b76480ca0a941f8536506630f946ea82b0ab414a876d09353776156827904f6377414d861f19a137768e8873f055a07d40f681fb052a377487d81cd0e1252f424d541386ba0d6c0289237053e4544a8c5411a5b2118a745c30b023a3a2c0d45409856e58ac79644b389660144154806f007617dc22182a122a20d741ad82f504fa0adc9745405968213145a244db830e136a9fec3e727ef106c2ac51c3a10a3eea255ce950a5620a43bc880f251212ac5a04b7183e62dc22f2c821121617924c4c54b04f912ce02882a922a245341ae835b08060c8c24d849713120bd418593e3061a0adc25990ff22c2179697285e4896712cca4f94bc9313126c27d849705520c8c28582f526620f948e191f71d2917966128fb48967262425994bd0e6a179431f458b9d3e162a9bcc49b26f2125a2c5cd4f05522f3ca6f858b279656f41608d88a7df11f45d953eb921a09c416853dd8bfe25125b1d3a108de2642503ca0708de2d8a9e7c67b20914f1636084f498234e642348c10a66b0ea408e921e97ff1c4471d4ae5818e4cd40638bff066e2b929ddcac908d6371a9dcd12103e14596015811d823a45929dac4b5080934761998d1ca76300ec0df81c510194eae33d86a0a7531afc28f539dac262bba192cae7064a2baa712c1911c494ab687f8281255a0ad299ac34b266938962858e2498170cfc605539793f6131c53153599632131c66d518fa31e4d629c9cb11098e33029accb13068a32ca9a3c49709364d6427093469f9b048408e8fcd05954e160638c030b2233129bcc4e509194db68668490a6cf36d42195365864e2ca260ac3c9065230529abcb5d1b6613246de4425a6b2125c2a6842509192c7e19f8339064e2c7a033c067091917262e485cd056a580a994cb3f08d22d0a963c5692a06554cade51978d4e53cc963518f867e0ce459e50a18e6e42826dac5c91b6943ce516846f180d162e5a48d85197a2f3c396858a9b5722c4ade4cd7880a592c6f184e70f5d33468798aaf08d636aa665cccb08d23342530ccd708de11a45305189843646220bcc1790426465a8bcd451267e1cc4b06497ba2f225ec8c78cb09fa74ca496a861b06cd39d67e98e7526ae0d24a0f5357acd630ca9a9ce1906a94d2e2988e109913131c6444c8f898e11a4647534988d22cfc2638d68a68b181c42c423b80c208ea4adc95b28254d0608d8974a67b0464a62405980b208bc9ea4a07941a11a4503533b88c2117c93c81ed03f651ea99bce4d092d4cd619a8b0ca667453428a8974a64b11bc234949b151d4c8e502846f16b94be61d4867b0ee1297e668846f14bd474629d92f88987474426153218bf6345298fd2d30a914c763998d14a63738fc6ff4e21875238824f3c10b1196279a989c345065a2caa214c42911d94c2e2fd90d6a61317ac6dd930385821db270ace1519f14c061b992e7a5f60b4296fc5450a7a15344d952dbab561a6a925d2db15ee492c61852dba73a5812969c5450a7a16a2720d3871c8222f2968d3e305014b26a7e8c36907b1a0c3428dbb08361002299c53310794b1e20195bca587569c03752ad8a7e5092777c0371ddd4aa60c79108a54f45f466952a38e121bfc3505291a5224ba294ac7110e161964458475f83561d7a85fd0bf26a14a46ae993429bb7110c6ed84489297151c4a54c1195e230441978c2aa51b2ba41c48afaa50f43fc15a4e35843607540e681f70eda38d293dc49709360a0424685090a9149be1ca8d1e981f432460749098a0e242400b52699fee44a47275267845a0494966826f005533b66768387175d2fa65f4846b144d28e651c965b08de28e292fc8b108c928de625846f146d497661b8d870b22361273bc0371ced495627584e30881494e5f0846917b5492e1a48c66a4871134aa2524197c216445f1523f856e0dfc91cc7091e5948cea339451267e1ca4b06523197c236fc1ca8d62a4531534a855227940a2ac42648aaaa29b004c8a652259a7a30742c88716a4430bd415c8280a403125c17a81251226123286ed5ab007a01bc45e961127052dc60f581cc90271ce440949538aba254a09bc2dd026d234e03088d292c7100c86e46338c662dc242ac5c310a9019e32b80668927142c24948e392c6238a8a7c34924011b0e361914ea1df083487749078e6e241a49dc351127522ee21c88baa0a719548295219880657422f7c15d28c517962f785e5242701842ac43c184620f02908c58303e1236e28088da935f081c4d7520f8ace57aa906c0332bcd48162e2965e8aaf1c8c2ab5203acd246ea730c5611cc1480626493f6878713241e151fb8d0a4e5a327c5c10c9d22b603088ac914b500445251f7a3ee11ac6d684cb16ad47de50284cb1561470e6fb8a8ca38307240e187b099e331ec614823319e132366468b95071e31da8dfc34b152d46e6856824127d10b1e0c982c6a35b402481485b9210946ae9939330a34f464c2a68280a343)))) (q (q (ReplayFast.packedGroup 6 0x1c2c4508877285d179602c81d905ea1d5430685e48eab00f40e381c110191796156803d229a56ac0308221101a141c0ce84051c9221da11dc4691b4d0766036806b01fe03e40308dad0bca0d741aa867b1d161d540d48893012e17941aa806d00c203fc07c806b1b5a0d7433d8e8b0eaa06a44498079029a08ec07d82a901d60164191805f08c2378c0cf88d302524f6c66589e703b11d560f98321051a1d548f94de380d636b407c80ff00da01842f283551d1624d416d805908c208ec07d82a90886332a4f1c6a10da22432310d26102e5179607f80f91b5a01b403580610bca00ac04981a900b208ec19189e306b63a2c0b182f5012e0aa407d8443025203e4230805f0c41278e03085e50056024c0d4834f13c60184015827327c224342024dad8476350607d827c991f051c469423b84f201b4035806101fe03e407d823b11a6080c01588ad1196016404c8405086e171415485170a9108ee13c805904760d6c8dd8c8e99db3ebc7be8f6902ea3ec2647c06d00d6018407c80ff04760d742f2835b01f60aa402c832300be2e5c4b29603129615a42bb857b24be49ec09482ed0642418c31089c32cb92e5e02c8404960736b46d384c916ad256e1ca8d408957181c3028b9684770a7c02c8061080a0aa4327890d27c21a742cd85a100da03fc07c832309561804462823b0fc227a4a2e84fb27c60b6c4ad44ab8552016420280610c9e24349f0869d0d3e1624036806b01fe03e47a9802b28c21754191805f0bfe4cb431981f10da21ab4724849109f612ac7da9269112a4d24aa3489593360eba255d4611a9611a4a768e9510b2181c6478b02884b22546598ba1072a33520ecd451267e0844a9d817280b3109420181d9262a016415692a30956530c028806f0076454467683550cf6378cadc827c9bc70144037803b16e251f41904ddd940a131c55544ab88060764676805900a201bc01d8425262a0ab48a893d325460d54298871d0cf60c8c13e826928fa100c2b582ad00a201bc01d827d051a09b4901832105b60534028806f00760f6452f844909f6518402f849708e612ac6ebd39708de4d62666cfc90c5a3f1a02cc29f246e03fc676835500a201b402c80f901f6100c0ec93d3084a4c54191806104fa4f3c7458079012e110c1b38ccd05b6332a666c0eb126a067c45684fb199933b60ec842500a20d3c676915108064c54028806f00760ab48a6827d05ea09a49f182d099db076407f80f901f6109420192a300da0d3c2b5805100c209f42f2802b04e6024c4618bb303520fac25a85590cb2335e17693e28bcb080c08e82f4884b07642f283550cf6100c350842500da014407f806101f20a7c91b93cf20de016413c80fb0646335c24d849709f6433416d832112b610dc8314cd7884a01b42f2835503b2014407f806101f20a7c91b93cf00f2016407d80eb064624d4411819f115a0c2c27d8515199b256c4f38ef901463eb24f3c9e7014632367e582dd1f19279e78482dd1de917960ec8061080617943dbc5eb26151796212832308060764036834f01fe03e402887b705da100c036805101f203fc3db82d3028e01b4028806101fe03e4101802b00f2100c951827906fa0a7c9e980fb055203ac34489e71a9632342fe85ed118633343ad809508820d9c24785e51f1a3f0c7bf81111f811796a90846929da17947cb8f871fb204447ee45e5879e1fa442585e5072a19a2666c3eb002e37ac9fc4c8d88064f4c83e80ff01f20aa4028805f23a21c5c6468ccd1bc61d6c04a8366999b352ca30812907ca3334b20814d28a24cfc9d994e0999b123c23e895d28a23dc41198cec93cf3e2c7d68ef92a723ef23dbd2a300c20bd408e802b2746467a2f2c3cf01461fa44258665257a191c78a4425880656ac8a6805122a217944f382ad084a33341aa42db85b61eda666cccd0a8e0fac1404ccd8bda17f403093df1bc64814231442599a20f94212846293cf07642f28900912b22546b38397178522561c8889492b72c4c66684c71d2d179613c805122a20764201834f20fa179415693d305ea4a8c24b829b259a07d41c045e580c21ce42f385f11aed12ce77c8fb91f5a00dc4ad4313a9762f2a0ecc4b306ba0d6c20180510646017ca09831303b215ac03085e501f603e407f806d053e09f4745892313ce110c974883d278d279e160806105ea04a4101802b012e0d9c310d2e522f117961ae8061080615ac1ad8051055a01bc8a8803b04fa09b42f2855913ce0f9c6eb84428bcb0aec17a41d9862612cc1ad80510c4203ac07d80f901fe01b414f806104fa3a2c2f2844325224ba404b889303b200aa2f2c35b00c209f4745892306ba0c8c02f85e50252080c015809725ca48cc2258fd71f8a3c0c7f180372139179646985e48c4312cc39f84030626504c1ae835b00a2018415695ab00de454401d827d04da0a3c72d862113ce110c2248cd707ce36be2b5855893cf01842b5855907ce3342310c56b24050c4e259941306ba0d6c028827b04f201846ee80f901fe01b418985fd0bfe17b46dd92030e7e4124a42862103e6418c8ee8421080244843d7462186b636ecb1383212a56412a189cddd01fe018413c827b080612cca09835d06b6014418985eb0bf655046dd9203260641e49728fb5244a3f82189cddd053e01b407f80f900c209e413d84030966) (q (ReplayFast.packedGroup 6 0x39cc0158f0123224f540289627253e1c04384871111d201c403a82a900be36646a8943106d658320d0c1a306ba0bd4191805903460d6c1ae830d061601d407c80ff03520aec9e682a9053e03ec9c381a104fa4ba4a2d94c706ce537a272cd3f1ace0e1c5f241a1a79a01d407d953d270e0684981849a83431754154873f092e126c27284fb033a38d4a5286030b5a49747dc925d0c1a0684887821910b1183674a8d4e8967310c613838918350c061c9839117b1068e0d1805900ea0a7c07f80f901f654f49c3947306020d5433d84b3007a24d473988930932464416792fb04f912ce18083550346016403a829f01fe03e407d953d270e125c306847d111a248c8c484b28c1b016403a81a301f60aa4a9e93870c1a4d1c7e9946b29bd18361548281234e4ab49e985472c29162e6bd84fd1ae912ce18581a913b20672180c1a300b201d414f80ff01f654f49c394730646017c1a78deb060200f4217802b03e60144ab5858b270e51cca9e803d0056014403a80fb025203fc14f8deb27ba01d407d827d053e11248a494c709f64d0cade93d30b12518403a82a900be0dac259875918760edc3ec87791bc62bfc59089cd16a912ce74a817916750c060d180592a7a12cc02c93872a7a01d407d80ff053e068c1a78deb01f20c0424b849b0a3645cc9f7430180b2068c1a7832300ea531c20880fb2292125c9c3953d01fe0a7c6f5946101f251cc02f827d05ea18346ed85d1055e4f8c99881a92b9a05342ac856b0b120c046f983af0fb21f743cb87d304ba310c5c191e518790c066138cef2216096c3cc83009be746743ec879704ba310c1ca8b829bd7051c6f5827c8c1b183413e4deb839a183698082f48967183417a41a380b201d407f80f905524e1c0d180512ce601cc01e8deb240a125c7e984b5035205fc25991d1263e4dbc9e9836689670144039803d092e01d49c392051fa611fc24d82a92ce637ac14f827901f603aca3983230bfa145400b955307e212cc28a946109f637cc4de94311aa24a2c1d7924724c537ce28a90f71aa20e4494544b3869e37cc7be8ef900fe12ca6f9cd5125160e546838d931886368c6fa8c849bd717ecaa98e829b1f37cc6cb48af9b1e558466441a380b201d407f80f92a7a4e1ca3981a30cf60d3c457803d126a10bc73981c1031e4db48c848af80b201d40d1834f04f20aa49c38deb264e481424b946b219a22ba6f5c05900ea068c8dd834f05524e1c902849728d64cc4457c2db1379068e13c805900ea0a7c07f80fb055254f49c394730646017c1aa92b3115e2674a8192c70d3a0ad43568deb2bc61a6cab58473007a053417a9007122645f4ab3849b09f651846a8919d0fb250c43bc817319da46743ee928b0fa60e540d184dd1b3d37ae03a82a9258e03fc07c953d270e2ecc82989d505ea04a40a38075053e4acc13c82a900be51847558759233a1f64a1887791bc733fc0b948af80b201d414f92b306aa09e49c3947325464f4c4578de30cf2578c34d956b007a07cc17a83812599378e1aa805900ea09e407f80f92a7a4e1ca39832300be2ecc6f182ed028e0df40ce89090b15378e17a93e326f134ee4ad8d50972f1b0c0ce4b0396fe352c2c894ba83b3415c3169054834334ec6b183891b7d01660d0835d120201640ec82ad160606841ae83550cf6453420285a10b362e5c13e914d0076042471b8283270618649f48491092e47044c74b978d3e19ec030826904da0a3c382890d17de4e0c8a84b0383420d7448081a106ba2e5c0ec80610b36016415692792b562c0c97989092acd2c0e0d0835d172e168432781d900c2166c2ac869f00b20ab493c827b08622c0c6d6d1510eaa263a581d3e305b62982218c4410a92231437541a180b2068421891bb06b5179601d8e3712dd10c60d081d9229a56ac0308059069e19e4af195b30d3655ac156803d00764ed42d0859b0d3e10c413e85e505e910c6327943a834307648a695ab00c206841ad8431172e18e42cc859f0c6e2c0c01d81091c6e224c90e96270ab209dc6f18e3700764534ad5806121ba4ec471d80cd1176107c4b48490960707642188b970c722c0c4d4859f0b3206841ad914d00b2378c1ad806121ba09f433f8dbb0ba226cc9728dac9bc743fc28e830d05e92c0e150843183420d6c0ec914d2b5601641568b972c06252c6f58431007609dc6f19221232a0332218c2ad24f256ac74584311b5a489c581846d26ad3a2ead591929bd706845cb894b2c060764156835b229a09e493d8de3a29a56ac030803d22ce0bb44498283245536b67e28fd71fc63f443308f02957717d4a4f863e83430684469c5a30e720fbe0309427103a18fc29b86751169068646981d9229a56ac03082ad03421ccc17a915107de088421788c10dd621dca1643ef80c21d5437786eb04f217ec88c88968343076415688d307de4534ad5806100b210142d0859b0d3e1a744f382f5007a0a0c55d81470922481c110827d051e068255dc59b0b4256ac0308755240e449413e826d1219234e0ec805911a5279e3b8854891a7453403082ed069e4f8c20293eb240118361a792a687df0fbc17681d9229a4b422f2d3eb051e127a1f7c0590c1a076417a85e500b20fbc9d894a4901b4eec234846f15750fbe156915100964534ad58061044210bc24883ef080a168434f869d0342) (ReplayFast.packedGroup 6 0x1b5c81d4ceb9b2611ac5534b1d963a0d141998cea963b2cb41968b1ca3830dd436551bf8e7201844098704a1ef058487b51ad842e129a72cce590cd143de0729498847b526c11e8a1a85ab0b5487b51a79466284c1ca8a42a32300dc94951898b724a4a20fd10f054e490c20f510fa21e103a55dc735157545e6213802aa0c707ec8314091812206a2892c3eb1c1237fa88cd613273a2c4c1a08b5ea0af415c2214f4b85ba0b9c7a55101827e06fc002802a890b1214880510f8c7208e286ec0cb27b535f610b820d13e90cae1958d7d15c93b860328ee0a13b00cc75e45d18ba2025c4f98dfea0af45249a14fc99f3a3dec7b381751f3d3b7e11c8ed38c721a9a20fc2390c72103c20f4b6b96d613145bb4d659aca132c59e4bcda7462f341be42399da608e476f82a120ae0a9c7e44ed39f4608e476f82a120ae384c7698d98a0af1ce482ad4d5225e14c4841504b854248da821d30d280d403616892cd2c993b7e76f82391fa31ce4a6a863e9f97545461b4edf854e3b7c7e4ced324853e3606280b311793b7e11c8ed3083f545420f4ed38472103a74dc6f1019938ee030889722c137569468aea968f26341924b0d961a0d148df4b0d94020d1c507483da2f62cfa3a8c30106962502334c2ef25820bda195c32b15c9177604682730ba5173602d88bc858f11fc24b423985520a841538239058e173431e86690ea21772334c2a1054e08e416386691d3e57ec6074751977e4502334c2a104720b1c3348e131d3d19a615082a91d3e563cafd8ea71da517362e6951d0bbb563c76f45cd8b123664afd8750858f0184163859d0c7a05dc11c82a71222173461d8fa31c3617722e6c0610b3a18f40bb82a71baa17342eec669228219ec6da45cd80c216742cb863d02ee16c431b82a10c4617747c685cd1fa10b1e11c82a705421bb416392431f46366424e8e131f951bb6a7b92431f450b1e1509237054e188c4b695371b3257ec9c588731f1a3b742dc8f7b04ee110c77b9343006e112c1638ed4864b2c3419292ba8cd3165c2ce863d0bb9015602a95dc8bbb110c13b90430d49107ea7b8fa2858f03cc75e42398b460a9c11c951d0472168c163964f1f450b1e11c82a10b46101c91b82a912da4b941f291f684730a8420392370b32168c2cf86370c7a0a9c15480610472112421f80c9019602dc11082c710e639d41d48e9b117a121c2d5841f0cd220f2163c239089202dc0658277019210fc1508407246e16642d1859f0c7a0a9c03086231f923e8c9e895a907da27cc015904b0dda0b1c5bf42398542101c91b85990b46167c31b863d054e018411c88731d3615342ee89b304f917760648277016e10e471d88bc8473144c2ee85990b46167c31b863d168e110c13e82a100c24ba48aa82390cfa4f447d14b47854e09dc0658439168e397e5bf8f98968f01841d382390e12394424f837c8bbb188c31e86370b3e168c1508407246e403422185990bb92ce64a084cb060125064a08e5f168e0e1c59c504ba35a40822eec4070542018431195371baa25b477b8edd281e4da43f390af216a17742d88559093e3dec97495d326860bbc83583e510810c06a5d8300a01b09dc21c95371dba40348424e158036257a67cccf92626385261cca35187211b461f5049866a2c8a365c5cf0d950fe6acd83f89be737cc7d150438e1219d4728503f8af238ba7e9d279153919c633890ee817b119407291f0816302f40584fd18a6244ea7e5d5371dba159475e8f671f3a00cc97690c69f9354dc7c68fc38b723dea7c6d537210a3b724b6c96d1f450fee6dd831e87f34abc1fc83fb0b020c7a073c61f01cd30366068aec9a0b0ccc1a58d049e5f03cc51a4f219ce23e8a073c0e705353c564fb8a41069228ca606cc0d066e3102784c3331a1d33761208cdc9e07173c28e4e97877a07a489b4b5396420cd45a94e8b8032006ca60800492bf00640ce895e821f043c26645c7a83644ea089c5c70e76439497c81130e3538f62b08565207d374e9f1890c9937334c38492a4982b04741684669833a0012331d237080d14be334852f0cc5136e20884da9817052471e4b1f9ba63c82587c817235d2b9e289849a86572c3c57c832b15cd2c3e1a18c14864b302c1924b0d963e326c587832d1619326e1a28333193538d645883669beb257c8f84b2588d22c92194d07d273655aa193cdf506520c9c19f8b209c53429483e84bb097a160c9cd4e13abf6091491b824702c25662707c5790b510ca65768329181925b64b68ec69bf304841c04df5993a2c441998c029be73ed41718fe49bd704741674de3843e1cec8724d7d87920d049b24d4d87160e5c6a647cf9162117a3afc75f0f9e0e626a1cf0703563cfa677c46f14812c0e77881ab1e5d2bfe5bf8d4b1606164418044e1892e138424d49d1a96a359a330cb39098e350a29bc385072634fa189ce4906f90c061898d29071e35f216ac3011ab60e5c5e0405980b20ea41ad87190a6e03ec16a827d25d60d9c95b93191c16022c7078e290cc2384a16ac05907520d6c29b827901d60b5402c45378e2a0eac03a853705590b5670582d51c16022c73b8df88f334a8c669477f85024d1a0d1c935085e14543bf41a18892110c27389d080e336246a78395179d01660d1835d06b6016403a80ff01f254f49c3947306460684094803d05da))) (q (ReplayFast.packedGroup 6 0x23043f0851711da101c97f8ba911860d4c1a7861d19ae271411082ad24663a2ca0c4fd984f609e403386cd0bf617fc2f583ff0e66207403088c10fc2142428b88ed080e3f5c97f8ba91fb2334293bc98f08013f66320868900c2112c1f483e501ce116422e82ad07720d447a98a5f02ca42fc41181a9002200b40ce835f1f0e491c93b4f879fb222047c352779f8222047bf518d9f5a491c7de4f0f870a2ed26ffc067230d271666b93f08c3b17ac2fd8061074e1b0c787913711da0bb40f987af098648022dfcd9928b20fc49e445878bfe53347c890a107ce117c23280e1277d08ee11d8db287ff019c8c385bf054a2a742df918d069a0a741dd83b900ce461c2d6827b25fe17ac2ff85fb00c2161c28b86e3138a0ffc61b89371b3257146ff847f11610ffe37185170a1209ec03392ff0bd617ec03082790c3a23b43618cd705ea050424783ff208219622c3c457295e5334248849b1f222714850858702361b441f8848ca31b16fc1528067230e2a742df829d00ce461c2d685ff231a30dc1ac8ff5197a3ca449b518d84f6019c97f85bf231a1b8c28b8509053a0eec1dc91870bd617ec0308279246e187447683591c424f24a06845d1ea60ffa8c6c29d0776115ca6684910936241c850811b0da212348fd83588b7f019c8c385ad0bfe01848c685bf265e0d6c88a849b05da39ec934d25d1fc116fe13d94cf053e17ac2fd8061265e0d6c1608dbb222a56f424d92370b7d4636033918700c209e41568a9d01ce49e483e8241061e47a49fc88eca0cb46ac8664f319a9e0e445e744578e02115a1b0d0651b0902168c691f5010a4b8444087fd06c21d8479895f31de92e5e5cb8a12944311a4510461d8b021ebc30e92fc95073aa4541411182223ed2930cf871f2e51a47ec4c8d991a3eb2923d35b0ace49da707cf951eca094c75d4c398ad2383a0e3c0e7187107060e381c1035121562bc90fb0ad20a4c8a98fd7211a10dc42a52338bf61db4a71952aa30f103c8c3840691931c9c9ba8e4283df533c0f791e7043623240d452219d7e3d747b48fb90d563eb28facef301e63ae28c6cec301e63bfa88ac3a90bf64c22829c09911213f6e8ee802a9faf41f41248e209f27147c8b84f9180c217ec44b86ea9f07195490b437783520ddc6f54f5f91260c82421c07f10853d760798ef89e9350d42574f43964201945384c39aa0a30e279cd1151ab53cae3808f2a9e4703cc7914f0da5e23c324bcc2bd12f13cae38487111bfd3ca691b8309081651644534f139f263eda786c2471c56414c1e0412382464f9a77ececf1fda094c7bb4eab9d9e0b7475d4b9794860e3c51848519e7a0b9c7f641119fb63e0c7eb81111f211dc6a90936880cf1d7c03341759f624b847be406780b20a741dc95ab229a05d47ea83a900c209ec3b8803d12ea0f844498755226a064424891fb00cd1dc60ba805906a20a748a680750ee226a42b4894b2c06480c93d47718936125c0ba805906a20a741dd914d00ea3f5402f8323080a48dc428877116c70b6c52f477187760ea413c827b061a4f8c866877110e24c9c246851b0bf6480a428c4050936125c1d4806104f217f42f685150a0e4f7c99890ff05b60df406390f3108221447da49d5a36e01620bac1750ebf0a9402c4431972e12320bac4312026018413c805900ea56ac1d283b907760a749598175007a45441f08051009610142b489650c9e252c28f814f24be27541cc417580b20ee48a68075086205d4030827904f60bd424b849b27c64b3490090071226146c476913703e6457a0bac059053a4acc1d695ab229a01d4218827904f617f42f6817487332d8c755417585a6018417a8497240a4b449f492cd093a0fac340835f0d3600b4676817507a21f8c3f687430fa20e6458190c71e721d7c77e41759e1a05d43afc1ab0ebd05d67a18f491ebe05d47ae4f0d9e563c3479481751e25404e1a9805894bb193c2a44889998a11bc52e4851880a17fc39480610baa32ac2c88a6107ce005c5f786030c62222442840a9a31a02a436bc081202519861cb838b0cc110c603a835900b20eec1dc83a5229a018413d86d723ea25d48a883e10eaa01444ac84050c9e10c28fac6d714be42fe24b81d705b51b5e02c829d25660d641dc95ab229a09ec2ff91f512ea4544999913500a201344ee91f92ad6582422590bf1bae3ed47ef8fe50dae4876535846f19cd42fe453921d1df23ef47d68faf1ed242fcadf521d8a463e4e7c98fe8a3eb0d6402c829d256601d41dd95ab00c217f42f688c304f220743508497240a005c20181d708fe3aac16d8dd6a2f711bc9cb50418e121c4438a8dfe927b171449e4fcd9f9a0b3281ed27920fa039a80fc0e715393f561a6805899572e94673838f19553d6e4068a61264a0e5c5f442559d6209547824d6d868e2b7a41ed17b1ada0d2c41e47758392070c3ba49c5848e0f0435f8231049a091c1228e2b0782006400d89c49e9b11ac5e84f1583ea0dea6c5d1ed1855327654c850314351a4e27f91f485b31ca434942d785ae0b9416c8f4c85af3d6c16b901e81a300140d480d101c200aa2efd3810bbd0cc66c583309133023c44c4331818e32741988cb09c5f04643824bab86662eaa1ffc3ff1c5e00640ce4edf854e490a1b2c3651fa908e613d8238961b2c3478a441f9dbe107a81dd03d2082) (q (ReplayFast.packedGroup 6 0x190420386891f7a02a41e844ab80c2145422081d3086259d21e8cfb514c23afc1f2950d1e464e5a054d0bf131e02a2130c7e30fde05d2054d0bf0252018420385690d1217547da85730c66260440689e3093a44942488fad1df213ec473803707a212ac08787ed0ec202a4103852908d211ac1308a868ae7101c030844b0862239c255cfad1df205d401b857288631244220845913c50ebe03381c7054a037c207827b04f20ffc97f83b907760a741a98351075e10c403084ab0bfa17b46bb44ab997a4a8c9e9904f15060e346c44431aa0a3ca21d7d07d1c56510c20481f50ee1071e13d806725fe037c1ff806104f217540e3856914ba193c1d7884f08620a7ca6791e7114612ac61c899d13a616a416a94652ad60ad41a7920120ee05040a4837b115200ac4df91208957518434e858900c20c8c48685bd0d86335c6a582f502820524234865f29da256c25588588cbf018c7ed45bd86aa0c8483f81338b7a2e6c32f81328863018403380df04f64bfc0e383af04f20ab40738a9d055a213c030806701be09ec97f81c7075e193c1ff8a5d04f2166c203890d121210c444d851506aa41b424890730cae48aa218c061121a039c34e885519ae088417a8141029225bc38593f328de196400c8431000921560738f5a909f018403380df04f64bfc0e383ff14ba15a42ea8855299e228c4278c3913a655acade82b51f6a3544a1886ad129e141c92a8490929f26ec7f8894e909f019c13d92ff07fe071c52e806110aa228c06f94cf075e3ef4327869d0d3e15a42c486890baa166c48689090c822a3c427485580ce018406f827b25fe071c1d7864f07fe297434e856904f20ab40738a9d0b362154486484fa8c24fe4320832306aa0c8424f933d27d241fc9f186030296124401684fb1f6a463469895470e4218c44f5884f10be3492698d12910b2351242ac6410d120ab47de8855151f0b4c75f88afaa1a3eb242ac8550a2a0d54248907327e921560738a61080e0d5472b920324ee4f8a2dfc46908de2a3a1d7c64f0d3e15a44b98407121a48dc1248dff07ca1b4442a8490838f037c1ff806704f209ec0e383af0b7e479c030840f115e07bc95193d322660e044998d4b128606c423480711d9216ec69d48af915e1b5e95183808b7f103c2df43af838e09ec13c806707fe037c030840f075e0a7c8f392370dae0d54a2181ef2b7a4a8c1c08d4b12863544234895a8daf0d3c184837b115d0ebe033840f038e09e41ff80df055a4a8c36b907d075d1b5e1a7830906fa22ba1d7c29f1fa5071e2ea827b04f2019c1ff80df00c2071c15694cf23ce0ebc1aa81ef25460e0436b950524411b5ea30835527a64a8c2079237048e0f04ab595bd1f6a151c38e9201251650c4094894f0a46131c1308d30875f533c207806106460d3c33d86d72a0a0c846138c03055e08641d78c370fb2228c3dc939505d11b5e1a7923706121b5a745cda308d2364a36bc0eb081e4f4cade89bd114e537c36b84370a463eda0e3c067081e037c1ff806104f20a7c9e981c71d160d3c120823f1fae124424d8f2d02360514015836124ea2a727ebc3612c4a2a72796c40f00c23f5c48483609d170ab40e3907d05221dc62328a9c8daf3be47d680371df23eb43b887ed0ec2029497786d68b7b197c2de8b9a9caf4f5493b82da97cb2f941c68bb69bff41f49ef91528b7f407c15640df84f6019c06f92330b7e37fc2d685fd07fe3cb4152829d1d162a7479494a500c217f449b8d99271626ec76484371cae005c1f887ce9caf335c9fc93f31cad3cb61ad80df80c248cc2f685fd1b7616fc1a6827b294a37fc2d683ff00ce09e406f829f299e479c7ec83211e5a0bb480191332441400e499950515fe456c4a14fd9869a0c2491b837b28b23ed457f8fe081bf16fc1a68dff04f20ab480f85bf246609eca52834d04420ab41ff873f07520b4c6ff806104f20c2418782412a320a4c11f801702820524368802b01be118c73d81108b7f37fc2d685bf06b13a2e030907d048e09142a380531d1516fe99785be9e5328d42378c3e8b7f48cc2f685fd1bfe0ffc033835d053a3f6428a8a9d06463ca42df893720053ca691b8f2928b24e147f04fd984f648cc220835d053a37fc1ff806104f2126c2488a9d0236106480386530cae0df47ec5007802e401c24652339bfe44ac1ad923307fe47448b88dff00ce018413d832306c20a7c0f78d4f24d213ec28d8ba71b323a52934c49b05da248c6cc9268a46737fc1ae912b854a0d82803c3f123753f6624891fb0cae3664453945f1fbd3f5e16a89bb1f6d3c56030841924be3c548904e838c0e20da6f0c46f02ad34fe2b3884291ff0e5c1c58d3e8217042c80347b781c223fa214c35305590ffe21480610bd617ec1ff88c300ce09ec97f8e83299e1edc4ce89d30b52380c15a876d2cca1af46f084908f6f01843db4e8384f6019c97f842900c217ac2fd83ff11863a0c61c899d13a60ad43b696650d7a124408d848d2ad607ec745d25f1539187603095e1028a232a214c0610bd617ec1ff88c30e661a242ff86cd00ce09e413d85d50646230440e87e1085223b428b85890c82101c97f8fd71752180c30e82a5299e27a4895946106aa0c8499e93e3029600b48c68c1d10b227166598bc30716348230ecfd904f609e403385fb0bd60ffc399881d00c2) (ReplayFast.packedGroup 6 0x2a0606594029367024c98042eb83220baa4c5c0e524b50a5e02982968d031a0454044858a161212496c3a5214123d61178b16891714fc24548eb872e24b2351c67b0d4523a62a289b291b71404556410783d2041a463c21111e915ce2b388c6887b082c46d439980c223a2121d1b9255d090613c827b048217f42f6824300c2126c2488067151e0e640a482ef27d2195c5fe916927fe15dc2bc894f080e56acb0488bd1d2d0e6612080670486124424d827904f601842b98f651be610f487942438482145412184370bfa09e403388eb05ee2ff424785a722d215dc5408579073123ae4c58b4b21e610f442088eb1ef110f67d183c91e71090e1208437055a118c03385fd0bda17fc21e80610a2a141c39f8f7f05ee0bbc1218cdd17fa252c3344f7f93163de65a58a60810b02142ac494f977634fa2b9c573129e07ac0fd81fd20e624d42034f65908241ac32b91ab26b93d6e5a58caf20d53d665a5917720d537be83183fa99bb0eac15d8cdd1b7616ac4508dee97d30d24a734bbb87d23532487c34b121d286650c846f177525e60f981fb20a5090e03082ad04f204640a482830bfa0afc4bc947f002e090c6054a2197d211bc5108be892f30afc4bc4e7d802239f27a7c145027e00aa6fcc2cd1bf20b2a475d1d507ca07b44754cdd8526337279dc11922ee3e0c1644f39963211bc4fd4f2d81920102791c7b721193bfea0880e69afb5274546493d842635f2048c93d01224efa120c067048137062a3867f283509066e0842d028e09026e0c2f7085b019c21642fd8462093417e442d94be090421692291b8241ac9ae818f04f248bc2a48bfc9b832d2c52f4cd599aa32cc1c48ca8969737041708b4b1e690b8617182e11e8137067cc88ff9f560b9c799442d80ce297c21688ff048243d48359271219a37cc85292e497ef1c0482048ff848209ec2de442d84825a74156424184820a7413c8bf7238e297c216960700ce474451b83411b8247cc84788ff264e146c4ae8fa4885b2fdc52f8a3704f2090414e83a50e6e17ac2fd8067077a10b483581e903d61b8c89b8f931b8201848a68eff05912fde0338bf72c0e2b8a74bd3270cd13706853840a97fb1014207805122a12fde12083bd03d609e474b85fb05ee0a745fb87091cb20c7c8b4916721612fde1208737074a3e4c571c2f702924b0c20743d1a26e0b42124cae317fa0d245fb4241855a09e4033824105ee09248358df319a2039c972953f03ae38a2124c2f714bd090615683d10482019c6e092290e7e581c791922d0a3612445479341091a088420590ad04924aba791d35d1e4537061208dc09c1309a49ae43d184820f446e0c5fb1317466c471c98b081d0f46033922922ee41ac52f4241855a0f44471806705de0adc1208fa316723e62120c3d100ce0bbc15d811900c2052412048e3961a11bc92542418bf623b4450824104f225ba1e8c2ad10e6019c1e892292c0e19a4916851b1f4659246e08fa487a3052403382ef023201848be827907a21b0c4718bcd11da090c4b743d18cd2252c7d19649238d0c5e704838084930ea41248315062e0a441e842d785ae3d3a791d06b026633a40634f1585060ab277fd5351c413b0e08e82c895133ed49f28f3a885b115c39b83a50859161e9db84ba885b53348508f910dd62a242c3842c81bf037ca824a899d863342540c3eb097528a6a5c8a8115120e1c5144cdfa1f6454c14d4987930e337a77ac2ad1de7118c6684ee387ce186c22f4ec387ce117a0c6c18d01312f4e5e984c715a91186231923708c1395e3db8e319162423270ad06f00550a5e14b82449bf74cf49684d778ca612ea6a6c7b708c935161d382c89a7f00ac3db8e308b7f16fc54a4d3ba3f232bc10e888e9a630adc91c837c9a4b38548744c9589222a3c2464bf586ea38ba16ecf8f05ba3f725f2cf5902de3b8a5deca8d1562453c5554b9d838a4402464c66d119121565ce885516112e762658c948c9f0b143274b9b9c920dfa582c4c519b52a3ea4a849a917f22fc2944a8380ca431250bca1708de2e924f5c491219a229a4dfcd4d17ea0e345de494f896a15ca4a1cc6b0a062e3a47fc8ff17c9239e0a1905a90ab13142658b04909f074c89a9108908700cc01c8eb48ee302cc062802a822f00fca038caf022e0dea32fcca719620e1c5cf446188c2117c07295108c9f37647af45bd8a2e07522b9d15f08fe005a294c1f503da0732255c1d7092d10c699e832087ff0c2c18683d186ee1ac40d443af92863ce4937835f071e250a0e3cd571b460e545eb40df9dfa0b747558f6504a63e52054cfb91f6a1a2c7de40859bf61232033c06701be09ec97f83af0c9e0ffc52e869d0ad2071c1a88353053a0eec15283b904f20c8c0428c39133a274c2d482b5153a018499687cf1e2a45dc902408580c2166c203890d12120f6432084ab01520f448798a6108960f9421888e70a524f8c24b8473010a29645228a63272e2e72294ca6108961a24030848f0ae60d7c1898caf005a3e1c294913d1efd15ce8fc8cab22f604421e8c0a900c2101c2b490bf131e0f443198981101a44941cb838d17d211a45dc43d1a17e101c030844b0862239c1e891f906be3e1c2948ef31efe47d47c08eb90ace0204906452991023bfc7618d3f1f810f4664692610ace0b7477a8eab10863de2054c061121a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe9402c94a50847386c1d383a9074a4f7438388731672398a049c2a5012510869c392d30869028e81880a31e3d024e0d187190126018407f80fb053e26a402c80f9040600f415485ab084616b4b01806b005620bc974842104fa15a42ff863312ca36ec39f93b8905f531c2b482791bdd108e01e84d5131a19ec44982bb212e2434a7995590b42108c47485ed0ba5024e417806100b203fc07c8203034600f4094871901f60aa45d98093228201ac01588e7012a065ca30844127ba13ec67c82ef18220abc58e9251159e2f242348bc4812720bc38c8061053e26a402c803d0252017c1548fa3012600ac0358759164250c410c91bd02e5024e04980951f9120be03080fb053e26a402c803d0e3203e407592af1bb609f42b485ed029e237c03c8019270e270426084bb12f220bc23f890d10e63e647cd8fa51dee06c40514ddb84f2376c221809713b5068e38c80ff01f203ec0308f6303460e941d492b9064a38020d1c20303453d8e07d93871cfa14544564719a65a3f4c3af80f908ca01b407f806b0e320aa48cb96011ec53f5e19f9288933326648f64fd393aa03e423282a929e616b27e0c219221917e639985f90d4921263ef91cc814b3ea477b8fab1f363e7c7cc80370b6e21240524cfd855250c46a8832f19f93e56abd957d11663e3e2d0957e8123117c23281fb0121111e27d844712b93e1e2fa806681d3012c07446f38622091a129c2530de5070674a8c30828732141198d06827b086c0e9813d028607027c2d1452ba6146a5cfcb9f1962520c6614f7987862f7267fc3ed19fd3d9610d91e703993cc6765816f1e7915f62be94f09e1f355c5eb8d9d003e368a2cac62d0b2933fe4489464969b127c8e081f0964333fc5a68159164107068a181c09ad73f843168fe28d632574764465f8cbe35ac1c88f0e89df025427786b09e071afc669437981261ac42e783789deb3cc465e4de59bca440a779c22b00b600aa18bc061062d399ea26942489df13bc219489780c2225c3f04e3b9d563afa6b5d487178117862b185e0960b2c140634be585522f92652c51b192930964608cd289e31c04278474d8ace1d325f2d10729bd02860d580a093a714fc4e944ed812a13b44b44bc780c24fec89b925723a2156253bc89d020127ce3378a76920326a4331443188620a9c480835c917322e484049d1a19e0c34ae949278b02100229bc53713a11dd6153835c8cff18f46da44e394fa138c52a464f978e5152271c233148110c6042806108620bb40a381410292138c15382a104ee01645fe84070b4616642cf863d0c6e412c1ad83a91246193c652808d0872253c4f9802b092208841be81230009193e5ff832103f6057cae0898089c710c40a48141028e0bb4042806104fa0a9c1508bfd00b2168c2cc859f0c7a18dc203835b1c76412c271915525d219fc32744e3810a0a9c1ad83a9054209f4493832308861dd424892e50da2138c2464775810a110c15382a106b609f4493832325ca146c271cfb52ba63092218c2a1054e125c24d8623010a018402c840f080e168c2cc859f0c7a18dc825835b1c760ea49e68bef0ab216c46b5809b05ea0c3418589490a3a10c4271911d07da1dd47338b7f1f0a3ed48e18be49ccf399c760842d1f59399e8428fbb085a3b326b5c2a706b60ea417a827d061a3c0a652c09b075201840468d6b194a0bd42ac830d1b6935ae0a392069a8b0084240911e908f46ec4234431875207c487f815b086116fe2df846f1ad5275e6a289d69c9b021c0744dd9801e006c5dd4b3fa9ea2cfa695cd2b018d35de5fb8d7726351c7e4bc956a8db71c7c36d4215842a472c07a49b786f637644db4dff848e510c8909210811f09d4884808f208d34ae2628a629a2b04fc17e4ae38a363934695495f99ba303a484c981080d1b0e2fb8066885b25040328a28810b021421682a700cd10b604280670c72090602c840e82271c2c27b4085822618e4571808482270904042827900c21a9c2d0859b05ee0bbc31c94f30e0e051c0a48141022617b400b817712121b0c15d873b04420ab44b7895f2b21044e03080850d4e16842cd94f30e0e2b6c17b81412ab218e41778601022610b256dc5eb175110b63538639055a01842d0859b29e63bcc2e2916d25950216042842d0bee0902216c42d010a17f42f6898780c224c639d8176885b02142fb824100c202142fe85ed0bee0ab42ff82790d4e53ccaac859b121a2424216849b092211fc32b906b06fa24c40998fb71f6a2b6c2638986926341ac5478061028a253c530442d80c210dc28a8463085a101c8cd8f78885b337c6ff893127f1021613d8279085a18ec2f882a10bea179c15386350c720212171cfa51f6e0b8c7f44ce9955a3d6483583a7093d02165fe808487cf0f9c92f408580c234545a580c7010a33a40ea8424810b018468a8b4b018e33a4042851b264e04ca042c0611a2a2d2c0638e670a1601842078405092e2fbc8a69237010910b6030842d1dea1cec7b285eb0bf605da7b2c42d1dea1cec91494f32ab214c47b24ef5885a018477a8f838bd617ec7bfc73302ed3d967ac8a5e9deb10b435385a125963bd274bd07d080d38561618e1499bb418c26a4be996964d748354b178bd61b9499048e98a9a23a24efcbe913bd041e0fb8106918f14044634aada4e22d2a45fc061117d) (ReplayFast.packedGroup 6 0x131c1c282c1179e386c3998061184a23042fd85eb21ae0ad40bb494d904613944848a1f11d22f8c1c282a9183a0b042348bcf2afa2f6a474cbc31212287c15488e91839242641184e500c224242fa916111722f3a484cbc3183a208c272890901d62f3c0428949886a1e62484cd3d11d323a456b490588de287a474c385104613942378a1f058211bc50f8469179e2f6cb1e8f78870b27144748bb7070a2e82474c387072232a2473d63d289d237e41184e50bea018472e88b91a9d201617d88c5115a34f4311866f100a208c27286ef09f648943f848c5918a02146a748c5915a547441184e50bea22b49128b3d178634841c58cb3058234f460e872708d23574ade83d91016353cb1e8d5e915b2f0c690838b1966208c2728061115a334c8b087e1183a17ec2f588c3118a11bc54648c5a22a4c0c1d58cf1049922b66a7882309ca018446048958136097c13e482f8a123582411c82328f22f0a411c3952be11db679584ba898b2a942628a9e8e3f0b4c86647198552019a389c0852a01165607985948e1b1c341cb839518011c365bd839317011a4684e90b28c3b3d2c80d8f568b7b145c37782eb8d2216f42fa85ff270e01d413d821b05d64efca6f8a690c391a462fa85bd0bfe0d8410d80bf0a2e41b4080461d8a2e41e22dec085017e145c45641358d3635146ac405d80ba09ec09a445784ee253202ec05d0ad204d202ec6910a2e16f48369073028a04fc22b80230c3a006402e88970b4d115e28b870d026a115c7c392a48e1b145c836869100c216b42d3894b010a49141f38cd0886b018421a46918bea04d2319c5f50ddd188603a841e8bf31cd431f45e98c260f94202845f27c2167c2cc93f68aa322dc95145199f4a55247f344edac921a443478fec89c34dc47c543ff87fe3f3225bc53f0a76373a218c647001600048d883d688430f1c38642df855210c20d1c4110885066674a8d56832f2424207414f8342110c87581f08047008c20189d5029e008c201931924320fcc039803d005a0aa42d686892aa6156c4ce80ff01f2244439d82f7064a3f347cd83d70fd2212c7d58f891e660b7c95e414f80460a7c4b140238046068c0cc814f2376074c0cb8e9f1f45065e0a78199032e074e1a88058832f06640a7867b0046068c2c4805f0552065c8cb86a519964b8c99f871d0e763f04a2883b70fb21de43cb825b04620c7c0a6817302520bda0cbc197053e26a20cbc199029e008c33d86a50e763f0438e91970346017c154831f029a2d2c094933f0c4251420a7c02300c203fc0cc80f9029e10840e984b71d3e01b403587071ea62ecc0158197155912de0cc814f05a6211c0d181d30046162402f82a929e6244483495bd0e764b8c7e0889528a1074e0a782d3033203fc07c80fb257212dcaf1956b108e07cc16d8935091e074a25bc14f05a64ae4210802300c203fc07c8e9f00da01ac7a990bf2866208a210c14f05a603fc07c8e1b1512229c1018935108e3b0ca198498829f46cc0118199029e068c07c80fb0842404c6f1842b05520a7c13e825f21223a4425b8e0d1ece08cc68444b7991611a4643442ba9e61192210c0230b12017c6028c9f054a32cc3c1829f18d9099ea3384cb267d066615280590552068c011858900be3f047d195432c9e35944cd94e0829f068c01180f901f60aa42b48279033216b44a596032c022594036925f0aee099c972842b029e130499594d884cf0aa40338fa28333066403085690552019c2f58f7e833303fc0118569055209e407c80fb2bfe48a498f92cb00da01ac033829f0e3e26a466e87071ea600ac5d9818d033232920d1c02301f60aa419181a30ad209e413384212bfe4c7c965806d054a0a7c4d4895e88430a940118267084219ec607442186464a920d1c0230346099a151c2a9267e0d14a2841a380460a8c33d81a285470a7c4d4832300461a9439d8c0f012603fc030870701f21c4c26a81f3009a0c6c15d8d4105ee00f4217807304e62432133c2a52a39068e1528c0e814757ec99a84e11bcd02861d283a910e5024e8c78c2915de0cec6024023812603fc07c80fb0552068c46f88e70046110c2b48061014216b44a59603227225949ff806d00d615dc3b68067054a09e441782f71f9a33b44db81328143018407d80230886024c38c82a90142019c17b8b4b1379028607f80fb0046110c46f81a301261c6407c82a900da01ac2cd80a11ea600ac033829f04f251fc4d48de305ee04cc67640a18ad217a45d485f90c660a8c02c402391d2068c04987192686028c01180a10842099a21ac8c519a51086035806d01fe03e424b8dfb1ea613b44e18bb31276016414f8dc084cf1c6447480a30142024c154894b2c0610d4010828080471544011843481470aa421040a180c20284ab5804d00da16842cd8518814346ec38c88e92686239c21b81a3012603fc07c82a92c0659d421a81a900f2241425b8ae7054a0aa4b0180fb01d6016439f8873014602841af89490aea44fa050c2671ea2408478c900b006a0282051cf5520523c7c0d580a284cf15941e787e30fda1fdc3b0826720123c44af98f4684cf16e413349058126125a474c50711cf024c24d48df81261c6407f80fb120a145422081cf012a5822211cb471ce907dea7993fe8347024c07f80fb074a07dc02c81cd0845024e07d81a30126)) (q (ReplayFast.packedGroup 6 0x4592093c62d1f51035e115811d062a27bc01540a195fe3e9a03bc9b9226d012615280fb01fe03e4035806d0e2e21cc73a8061009208c40938077014209241a580d7107a0a7c63e9237236a1eac8dd8d7302aa09640c98bca84b3081ca0e424980ee0aa438b924b01422d142c880f9009208c40308e7510e60c8c02f829f05762bf48f9853b07ce20f48da87a70f2e0962050c07700da01ac07f80fb0e2e018473a8347068a028456f8193919649f206bc0f900d60124a8795b708c9028603b83470e2e0d14036806b01f203fc19180a110e60aa49258e7500c20124093872f073e473c3ee87d50fa6035c0158893114a351c335868316de47cc35b88330c0a2d94124846281af0aa438b924b00da01ac07c80ff01f6012409391cf0fba1f4c3ea83870416061403b8347068a0284030872f06be0e7c0c98b6f110605340f3831b051a56e404b933b1612035c41e41938f8e0e7c43986b721a647fc157825f0326418c124c4110b1d064e43980a1064606a418e80950cd611844198605107901de036806b01f203fc38b812700c239d4154924b10e60284191807715d6064c5798685215a058c45282af0352220c0bf88cb15ea2b2c35b8387239e1f241b74193853e1c5c03b8af90cda0aa4925872715d601b403580f901fe0124093823100c239d44398323057609248f9853b0b060f9c4528af1101646d42de81ff15961f548e7407780da01ac07c80ff0e2e0124093839f0462018473a82a9249621cc191819318661c9c14f82bb049247cc91b853b07ce30ac06b91b50f4e203c8dd8c2d099219b40aa9299202a11cc35a86b7186a30bc2de88d700ee2e0427d937a832701b403580f901fe1c5c09380610552492c439832306920844180817f11ae232c6328b8f0d6e0e1c8e787d50f8e0dbc15790ad18be05540c9430184220d2407c80ff0e2e02840d4814d03270aa438b924b0e5e01b403580f901fe0124093823100c239d44398323053e0aec12491f30a760f9c62b91b50f5607fc75187d5030a0ed45c783890b7a31aa093c1270326308c60c834915d1064e0308e7510e602844dc81a9290a224a093c0611cea21cc050836d056e0c040158203023e064c09343019cea521443940498e2e018473a8873064601ac036848700565214024830106db0db41a2834b1a510db659b834716590c06024806d06461c5c4398e75090e01ac030802b07824abc154924b073e0c04393859106960d1cb438b410d6a19b41b68833109a18c42ea951d100a1074a63436d868e0d2c30186050c0e20f457e8463129e109c77f43018e2e21cc73a806d0646121c0358061005652141e080fb01fe0db4647830086db0124011908886372704a8e40498e2e21cc73a806d0646121c0358061005652141e0804918d6308c14f8c330552492c3908af904220e241da87d50f8e1ad4191887301f603e41248607256219ac18d82af06da2664869825f171e31940c687a1084e519a024c06d06461c5c4398e75090e01ac030802b07824abc154924b01f603fc07c8727103a2bac6168c350cda0a7ca42824918320e8c30386b5256220dc426887510224a6425780490dba18c45bf868d20f213ec36d404987b2181c1d186fd0f52246448a887305f217642eb951d265a30ac80a933907b6012412f879313821e4423a8c2e8dbb1ad439392b1109a21d4318868d0db92076154871724961c9c036832310e639d4243806b00c200ac1e092af06922bcc336880b95f639d4154924b10e60a7ca4282491baa2ba430392b10faa47221e0c0610e2e0f042ff951c8783350403683230e2e21cc73a848700d600ac07d809704f20f02402c2a926511c5e19180230d4d0aee15d8dc085470a8c97146f3853e48dc272c02308090f06221951c87571c2438083c10de50e16380830d13ad0bee39d8351177d06be47482fb070e06bc59e42fb966206be40288e9070a208c27280610e2e06bc17d835b0e6622b41c38d2d184a20742fd85eb010a230c4f483ab049a08cc63b41af8e2e0e14402834f1a7a202c41a88e9070e20bc4028323070a208c27284cb035e2a1415482c1183a11a41e18d372c7a34e20d7c0652c1a06bc74a483591d251dc405cd4f104613941c288350582201446f834f244a307469e882f0646202c4738d5e9017202c1ec95bd28a120d646f8c1d070a20141a78d3d0e2e2a34b4c846d1abe357434281632226353a402c80512be2312417c7270e56237c60e4805929a34f44748207070a208c272806109e2258c1548c1d0e4e5474912880512be20bc957831f090e357c0af888b113a017ca67482f929a258c15492252a3a30744af8d3d0e4e34841cf882f053e31ec70986071abe19b441a958092bf257c474480591d2257c402482f9a42208c27286ef0d6e20ba4b1c8e912c6257e1c3895e92c7237c4bc8a8c814b01e4052495f9a5a257c4b2898d150a208c2728ce312c5263641184e519c625e62378c1c92cb2594542882309ca11bc55d8c1c92cb0aa44b1c29f129a489438b8c1d1a7a34841a4872b11d2081c63b83b70fb21f543df886903fe33dcac082fb2bf634e24afc94d1a7a34841a48d2d11d2081c41184e50baa17d460e895f18ee181c912885892bf0a7c042494d91d2208c2728061115a0e1c6968f83121310d467248e99212287c56b894d17ba208c27288e917c6) (q (ReplayFast.packedGroup 6 0x44dc164448bacae429416643c78a9a122a181c3031b5101de030807684530f1c114418d8b960632218c567086117a603085e88cff004c6a2401d803a19fa1bbc70f06ed1d2e0008406820f07d40834717800256a2052c5ff01490e1638883848e2b014cb16470d8002426237ec12113651bce01180748dd717c403346e58abe48fa371c2d3217d174611685d08dbb00fc5ce46db80c22f321d3c3a7209d1aae10d874a8aab0eb487644c39c7e130a245c55509151a0e39188ee8cff003c5dd465580c22e6a302c33f125d0dde32a837680ab15e402a431380c20c4a26cc6b309fa136229bc53719a903e645180f900f641ec385921a8a1f143c4f045fb88320d9a2ecc41123c9175e06584488b5332fc4de846b1341164e30982a9010a35fa272c24f1f310ff62348cf285d71c3461a8c0907222e42052c0a5010a028c2fa83fd014a021417582a5000217ec2f58279053e018486b835d06b655040d7840d246e4f7ca82859287fb02941fe84e48b2730a46258aef189a0f0c62344e5810a0a94272829f04f60bac00086a70b2630a45c2964f1d2a408c0d88f1a8b2754547908e1325c91396049951d1c3a303a1fec0a5014602121fcc59b13d902967c38c37014a353c2fa83fd07f2361c2d683471f4d0fe67c383f9014a269c2fa85fb0bd61ccc98e805d0b5226740d78ef525ee4ea21fec5f51f0e269c2fd85eb0b124c7492e43f9814a0ff41fc84e48ae304c431544e5a592563c27243f9814a353c2fa8d850e5e16f45e7820b076a1f6c42989a70bf617ac2ea83f926390ff60528d4f0b7a2f3c10585f50baa15c414f939f24ba0ff22b8c27b014a2a6c9cf8f1701e6139603a8eda87fb353c6c2934518fd0fe66c285890c62181c14f8c7e814b0a9c895407f9b1213f46c1407b800213944ea807b07f246ea03dc3fd053e4acc00082a9054a50c42b889d529be030c272849d004603ac6a88345233a1f540ff87dd04220e7477b8f9b0b2600dc7d480a51f3a444403d807d00fe1f8c0f3874302a6431c1428c7087fb0a7c959800105520a946a894310ae20d149c389d529be030c01180eb00a20ff42a28ef72326164e7cd94df0bfe3a2c84783951cc23e9a2b8c001055253ea272c4e500020a9415494311aa20d14a7d44e5854a016400082a9054a3544011805f286208446c784e50a8346f48f744e58d4e3662267c5a10d4d12e627d844512b911d6501846f16a110de2378d568803100439787251b7d10066b187211acd0ffe531920914b10fae2bd89010b510f6e33f85c887830b4c1ae439f8c72019a126c231049a4b5c029805719710dbe35984fd200108a611492f4863746045c7430186022bec60b833718d50c061808d1d16ed0c061a583351655092681d902b204a1b4c81441fd88ba10120d5cd891a9e0e4c65e41939ed63e6a0c6c28f24e5047e75e8fa71f361aac7b340a384f60aa4033811f0e6603fca6680610bd617fc2b48001055209e489c894b014605941fd91e72b7a44dc55686691995059600094ce823f03fc03085eb0bfe15a40008f910dd615ec35f81650a8e018472c811f01ba0f9a0b2d4cf07f5047e1548aad199503fe37285fb00c217ac38c817701fe1b8c13d800105524bfc7c9840c81ff1c6403080a101470aa42b4857903ee45c43838ada8143103c000c75f000102665818f688093127c1ff40018092008c7d3804901f63bdc000804901d63e6c01b856107ae1fb43b0806d84f24bbc7bd400181f601240008ef680d716e485d90b48003012404c86f301fe03e4035806d004603ac050822d0146000403c80810056059471e83d70fda1d84053818d0406047c83381ab0a81047e07f80f90046028411680a300f200ac040818d023e00040058e3d07ae1f9c85787e3100203ac7cf8fa71f523e848548ed50896133a0c6d2eb1cc905960248f9a814703ac0528f9a814303ac05080a520624064805902f12a620fc3fb91312041028615480eb000201e4040807d00f601fc723900f1fe639147c0900b202215842b883d71cc218b43a487e51daa16c42da85b300c21d14106844b1dae00ac2c981a9243e1ca40a688911a2e45aa04cc6f3009203ec07f80f900d601b401180eb045e02640508193014601e4015811d1bbe01fc72340a3814605940528f1d0c5a3c7a0b2d0310c5a40ba051c0a3014a40c4805902f1ffa40b4b2a903312a615c434587f4814b38f458d40a39e3a3c2c78c8b1f2099028604c804901f603fc07c806b00da03ac05080a30e2a07f496784be814708bc08e80a50055028601180fb0092026405084430d4e4b92050cf1b206e40e481a909f20590266272822f0de6012407d80ff01f201ac036802301460a7c15282791c020474015947f031a02640f9816506ce1c44381870b29aa54d416480a126061baa050c2a901423e620b2c165255e249c18f4165982a4b342a38651097e1002051c0ff01f2008c07d804909ca01b403581931c0208bc08e802b012a06a412484370de60a7c15285fd0bfe41e418083170a8e0fac0b285ab0296028a180ce5f234a1462124c0ff01f20124036806b03263804117811d005602542e282a9054a092430085bd226e09660d78f988493008c07f80490de6139407c806d00d6064c700811d045e00ac04a81a90a7e3e8c35392e5255e0f9425c90452019064e11792eb012e) (ReplayFast.packedGroup 6 0x278c5ed8be313c22f3a4f1c2a908d6287a4f0c2a9010a1e7a4efc2a71785275e108834929c21f7441684cb08d214ac4ae83c3179e2f6c5ee83e508fa57124e8c2a5143d27161a58b84938711bc5f0425184a23dda2e6c0190b9920766018c430726309a2edc6d5103a176a4e0c491091632524dec0531c9916061a691fa87ef16041fb867f005526e6709951488cf012c23349b380c24fb488f841d27da12fc0fd95c0935307c4360888293471ca434c49a18a9a35da4a8c0c5008123964a8850309fe2b12244c6c109ea1224472428b83fe1f1c8fe828a858700841618274823f545408f48a19e9a2872117c22f1c291aae07b86aa8c1f018430741a784fe069c450499ba80a131c2658d728f9344bc3f0451980920b6a1d2c8b11a990c061198c8085571f2443c41ef860207bc19195ab055614b41d282ac85570c8ca8e91190a320aac10e90e50b56580c38082751f1a09f2180c30103de01d445282a70601229619186d9aa3a303c33d95788a33266c1a59048860307bc156895306460874872870103de56ac18088bd063e3e34452430183de0c8c847852d2d3a0cac18086d90a321d5417b499b9e122d7a0f7c2a5133607bc00092c8933707bc000844d03de0c8c000899b0cf6390401e80fb2805266e0f78001228107be15281ef231e018445141ef817e01840f7497992f225024c6cc0b1bf60bc24bcc555175525961548cf505520d141968b26839b09dc95481cc92c711cca5f48c788e6231a4afc28b0f4a20d24aac61312a925364a68ef68327064c7e349539fd609447ba494d9e0a094477847939e7a00e47e3408b81161e4a2b3c08b0acd1fd604587f487f3022c1fc40d78116035a1edc08b07b522660458898829f022c0a7476d81161db209ec08b0279024604580908093022c024493581163b0a497c08b1b59249e04592869233022c6ff408f8116023a48ac08b1d3523be0458d248dbb022c36e48e981162972473c08b237d237e0458e2e91af022c65c40d1811603422e8c08b0ba1231604589e6916b022c6f5475581161d52456c08b207d220e0459366823b022c08e46ab81161aaa2e4c08b0b9121ae0458db4909b022c9a547f98116278a3d8c08b1cb51ebe0458bee8f1f022c708475b811638aa38dc08b15a11c160458934800b022c00246f181161ec2368c08b0f5d161e045878e846f022c11b452181161d6a28fc08b0e3514760458704893f022c378448b81161b4222ec08b0a41116e045851e88b3022c28e442f8116127a200c08b085d0f8604583e087bf022c1ef42b581160ad2101c08b040507c604581f08353022c0d443f1810a09f21dfc97523360004a9e43b3a4d611f4a9243578116226413a4303a46e5444ade42a385520a8a0d5ccf9071e2c745bf40e581160aa404285f700c209ec31a863b01ca075429481ab1cb622d410295c108ca0fc43d7963900421fe20d5c27b01ca14a41818635054218e42fa82a9010a17dc15381ab08ca08120d5d237035503961818635054218e42fa82a9010a17dc15380e5040a119491b81470355039615480850bee018410280e501c23d3a0d5cc3703565412181c2a9110508164d194de83a7081c9e1418d811609e41ab830302fa04641768385119606342e586030d3e2314094825f045a0c8c0e9820503d207ac1dc82ad1d3232bc73e945b20fe243416a8fbd1f760efc426850709f6123c2458fb50eb225c45e9886b0e4a1f743c281b7135607841d98c80877f0b5463f8d89169232f46a78401179e1b4c1d981e1077d074e08c82ed070a0d5c4658303031a1a7c46281d308ba116422d84070b0e267483b430381161a7c17682b51c5e1afc181458786160c249de947a8607022c1768119070a0c0c71789d116991176045835705da1a7c46281d304ee04641c288cb0b96063488382ad06a2075c83b86fd133a262c22e85870eb50d5e04582ed02320e1411688d706ae0c2c44c88ad118a237c2d6894b2c064d741ba837303e210bc0d4845d24e5237e045863717ea1472456c2ed265e18f41dd894b1c120ab21abc2ed115a0eec1ab48d787720d72465c08b0c6e46fa462c08b04d20a3c71741d38116008c02c915103a60ee437e83de88bb117420348ada0ee0c0c31b894a914b00f45b8483b8cf249aa312c1550e62131c3124535a7fa38c2173c2e70daa14d205ec61324f202f23cec5650f3a20ea441c08500e921d614991f090a7184c02a968a909b00fc22448458bf6106498b483f87463a0a276c4ed2ca63e8a383c26904e249ca1e2c3c501024d3a1d4c9df167e2d92045d2bf01161c1a1d2c2a9083e168c03a408b9c16022c01b83a9074a4ae41ad82d30d1238b489e86470c92388a2e3d2dd1be9049e2bd85c680db03ec01180eb1f363bdc01b8845107e1fb43b0806d006e03ac7d481271daa112c03d484580463e9a41fc3d70ac23e9a41ac72f217920ce0278e7300024542417c84720c905b61548af682cf05b40b3916a90472fac1c48bb8903b211429745e18416020a26bc6d50ac6135a29ac6670a6a1782037c00100dd1d363a6935a9017565450e46678ac6199c8c183d28feb0c3c71547dba46e47c420447c9a7821e9a07fc0610a36230407f8cd28f4307fc3dd8cf68f2702b40df889315a10a2e303828a8f230ccc119825a8e1f0d3c26a456783e607ac0fd811d0616)))) (q (q (ReplayFast.packedGroup 6 0x31340008e78894317cc4958c411172397221ec2a91482007c1ca8f4508d603bc6208c57087a17a462f4489855229042448c6b072a3d142358c4118ae184c20c845f07ca4f42244c2a91482143435e895508d6315a228c09b0347068c8f243b398ce31ac6198b8f072a250c2378a411e8a53dc9e884690e2e315a162c0d3053a2fea0f1d59d1805066e41690ef0fa61e1410394e5030e47940b4845103cd00d61d98b5d091223dc93f8783167a2d84055839516924cfc8f687d710be1f743c287d508de281439088d102ba2d640cd8b310d6a2664a74969122ea1b7c31380350ede19cc958419b83c62c4c24488f724fe1e0c59e8b6101560e547a288d107662d742378a05267e2d240ae92e516b200048f687d90f7e0a7c5808aef0126181c0128b23058a198c0cd42c5891223dc93f8783167a2d8405583951e8a47b43ef839d07662d743908b5b138a1acc250887e8337574c162819b24ae2434a8241e3891223dc93f8783167a2d8405583951e8a23441d98b5d08de281499f8b4902ba4b945ac91ed0faa07fc3ec87bf15de1b5c2af8b2321924a748b7867303c608c41578b012ba63bfa36bc00103e6533c92b93fb04ee243436b415d800203748e9815d02c20bc247bc3b3267e0ecc991821b01ba02fc47b43df87be01ba47bc10100022d22452c67911ed122605287830912547459e83b316ba1bbc27d817d08d23a545a48b5725ca58f4991448989122d223c1c2a507664c8a244c0a511a230921d9c2a7076622945a443b396920ecc16f8fa287672d241d982a909124b9492791f689132d24a13873916920ecc15480850c7d0ece58182a9140a2d241d9846b16ad0ece59e8aef16be586c3ec88692a3a162446885990b3e18e44b083b31d2a122427d8a2487672d7c5778589167a4b941d9957106b62c8c89d8b01083e017c3c1496196be1cd4244957b25c9122659e88d113463a5433684fb24fe25845ac819109112c0e2d18b4895fb29cc2378d0c95f30814ade836095e70b9479f4aeb84fa0fc48ab45cb8b96173c15a4ae99e5228dc26792df02ed2b9e2cc90d090071f4ca5f4133826609a413e46e98dd251b2017c8031d8200bc77d4adb80c237640374ad79dde3bec01a8f3695a33a546ad4095a55602540d44acf8cf60adc2d59441053e049c8974ac58cf622f2552cd991f4526961b0968b1afd21f6392887d13492a1691b944308c929768a08f98943f4f4c23249ef80f62a724f6c41b0f9d119e028846690af28742378bd680e7215c552406f80de01ca4f4d51529ed278e14e827507e125e694a8f2290af11bc6d046318e5a14ac42b86308f47135419245958e021c2438892170a39121e02f840e870700bc2ae8594835706ac4bc8b7e862b1c3c0af848705e32274a67424b82de3af208ac5e30af6015c12589e3022a0c5417891f1053e0a8414e93110f4607cc115838305e222221c1c5a10936598c1c183d30a2a297a4f1c5e300ae1e8c2bd824b02c60c5408a82f113c321047d143d382663e6208ac05723e208ac0f581fb0bc604542bd824b062a0f4c01f877105de08da4efd13d1f351e8e2bd805704960c542f1906a87a73bdc1468f7b04fe15ec14f82a10e263ea49af87a30fd60f4c7cd49d785a60d624e8c03926fd271659e8b6111e62d6a2b6c7330ad91cae39587251ba11bc607d86f089eb479c27a451985a614645a549c388de36fa08ec2f705ea047418582d0923348dc7644905a6a60d72481c2d3120523f6a8f8fce8f6b117c84680550bde1eda159c7b5056521e63ad8191123121be10e917e860f08cc43c86fb060d200e01b80331d611e861528084875311ac1d4478b80c204ecb30905109e104ee03086390275113e39988c104f61b9a1d9c8032a7e532a091d2590f1502ae1d980ab17ba048c5c2844f0552287c56b84c900ca083c8f787790fb2020c4ef444f81562f741d9844f09922b5a227c3b3170a2f840558bdd089e287cb4c8ad6889f2f8409183b301562f743368689170a4904721886f0fbe2744091844f15ad048e56b89c5076502ae5e783b30246287c3d08bc315ae0d24265956f08de1f642358be110d22f6c47e8baf0156162448248fd87ca451c0fd88fc920b048c50f87a117860ecc56b846b17b60f94ab787d90ef259b402f840c91fb1a148894859869619bcb36815304664eb23d0c2a717c22414091c2a902461c0cb1e925282472e1415492532ae22e54b1e870b0c0603748ea83e507662b5c265821317c21c9c000868924820d2c09194a309f60a945e189d710b21754373412381ba2b5c1548be10766209441887a10fbe2ebcab781631bfa2f0c10f91070352088c0cd812287672f8c4f083b315ae131c5ee8bcf11fa270a4e8c2a51785270e7ca925287672b5c4f089e3064627445e19253179e3a544e18a1f17c623f44f48bdd0cf254fcabe957b0d420d5416085a1076527a64f089e3064627445e18be1089e1f643bc8e9509f637c41e549e393c22f844f4846f13c6287a4f4cad713c22f3c5f188fd098e2f7426792530d0322ccabe43b389f625741d9847d0d021b024f1c9d117862b5c4f18baf065e2f3c0008b85081e0a7c89d8fff172927464e889c393c2270a4f1c9e317c627845f0925308de2f3c50f8001170a0a7c4f3923712d9279ea7995bc93c72b5c4f084c717ba2f3ca9f925293c3) (q (ReplayFast.packedGroup 6 0x1acc509872d057a2e5c51894e511aa4a8215ec061053a04ac5158a2f107e19ac339866f14760ecca0595cf08fe24349da402b810a437450984ff128a290c0c3820d0e5a018404d80b701920dbc51684b5172e00ac208843923ca207c3c38df1036900ae4c5802b18160af417a44b58d66061c94d8781102e163ca5f841108e6262c605849686df026c359818700c20e5c46d91c5253619743c083b3102e163c4fb8411098e262c51d85ef0055059623793dd02c9082e8f693a723c9068e28395d482cb021486e8165082228cc509820b0c4628e420c81a314790bae28988c12ae5068e5198a131486469c8f28849103d0596519808521ba284c221843f0136144c2838a43003e28f205ac4fb05520a9405a8b8d02da30c41ce851318d247b41ca87dd1e8a131c2838c3f18ba318c0cd84b4816b11a4289872d01860a7c152946101d613ec28386c502ca12d427c81a3016a2e045c58acb16f22e241ce8607098e0f0c3418f45076619cc5bf82eb0abe2df20d1cc351fee2bec6308f451d2a0f0c5bf82eb19f2157c1d940b581ba030c00091e70a0e0a94a3084fb016a0e545bf82eb00c2393c61793fb07ce14ac00b81a3104902d628384fb016a393c617852b06de20942ea81a3902e068a05ac50709f647247a287dd0fa602d4221841123ca2bd42638c5a89f331645c38c5118562bc426384f8896b030c0b28001054a103c2dd93f91c0631645c3891f18a612d400b87dd08861f4c2ec46c598862e0c61e9133184e061c42e922323921f743c287d313561f148f245bb81ba05948e944b598b2362c5c3439f8766132c0e543859dc622c430d855886cb168c11341cb90e60d6c7d141c58a8a0d920dfc7a31ce902d6000840f055216ec8c3839f29e5022e03081cb037e071401f8147247a02d404580bf06ba0d541138f150d8e06a2113c27b2629037e2038a9c811702d40a3835d0d3a0d5401f81c5039648f403081bf011602cc68a88931ebe06a446588cd055902d60e281cb247a051c03081bf007e1bc405a8087119a1edc45486dd137a089c20689cb0b522a7449b80df0e7a12d41c286a0844f018405a803f038a072c91e88a90f6e051c11382a714c1089e03080b5010e1b7401f81c5039648f43db81bf0de21b14203822724ca0812362c061016a021c36e81c50396051c0df86f1096a10ec2918f12896b0d6420394588877576c21d448b880e4e4a05ac1c5037e051c030803f035202d436b443b831a3cea05ad5db038a06fc0d486f10396124421d80ad016a02346d884b5080e269221dc73b038a06fc0d486f1039648f4030803f0dba224420382a508760a94248873b091618dc4ce848d0d8a534c1b046c58c6e0a74733448b892201844e082b508ca122c36288b7153910ee0e281bf0de2101c0e593d325461a8450f89c123d610ec7b68a9c8daf0d64363c0b311251a1e5ff8f5e8cff07e417a406784fa03940334499893224d233ec75b031e21e2331c70121c918ae2a6868710d5187620e844287073fec8138edb070640a230dc6c713c908261cb82088b9b07cc3fa42e185c21872277c86b09dd161e17088fe87cf14ec1f343c78cfa0f1a2b0c5a30de5149e397872a8a4b003c2e64027804e19fa00ec01b0039041e01f81068a1b151c571422785a627aa035c22700d513de0958d3089eb04ac37243f98b420fe2279c5610e9112860078cfe8913254c7d444238646108a09ec13d26e511062678176884f01844db43e78a8e0f9a1fac2d31eb10ea61d48e6a86d339d44398319856e0c62197c41908c109467d582511fd906563a88b7e800f3eb40038fb880ff018454e841900fe17f421f407f883206541b48e570192110203dc07f000a13ec03d84190bf62114656870b0c3611f427b92d50186479a03dc2a9000a13ec03d8e8b0a064a2c0a38ff880ff4f74002c07f07ea109c35e8b49054a353c002833b065e4e7c65e848919f500161fa82a909f601fc2138005179e0a946a78d8516921af410285250a4620d43ec880f09420b04ade83d909e604a424a847308fa54cc6c044f380fe0fd4291800516920aa45e782a51a9e361441a87d90ef20f2c0e98d81174e33ea250c2a91b0a20d43ee87850fb21de465e8ef52ad204c431581b300be360404d849388fa13d2244c2c11c31121628180aa884f00148828bce800b0fd44d3820501ba01fc27d81910926109c00295bd0e16121405f8488800b13ec102807f07ea037424989a70009124e846870b23d5001610d8191000a08142138f4f017e3892244c21b0b0e570a1fac07f09f60d841fa86bd087b1cd42fa86e687eb08141b0806100fe1494293852309f6362428180ab087a36041fa82a70646353c1db87d90ef20c8c01a958f23dd0fd6102806106c210f430984a107ea122424943f5840a01841b0843d0942184c1fa8493998e11921fac53b00c210f425091e907ea107c249819121b613cc01d81d489e745e472b44a18c2604fc0a287b71a9a570424483f5084e3d3a244d2d523d2107a21ec1910a2211f427984271e9e125203fc07f1b0613fc2de80aa87671434250894318d62e3c626866318660ecc21e848918c9198e1528a4108de0a9c63344a18942319c67791e1189917ce06192448b5f144c2d744a1894231322f4c4fd094d14362868c41189a021486e450d8552319c2348c4118ae) (ReplayFast.packedGroup 6 0xa9c07282a10c7609e42f382050dd60184110830508c2014c82583091c42024436484e7075e00147db4305aa0a06bc9938304873f354494583951d150e2658c833319410e1667483f513a65352018cc9b0e660e140189500870b018458b87c8867707d40f4820302420bd20d9c33b199e148c0d94349837e2522182c51b0d61014e122805315090b168c98204857b1cf488d4243a46e41f48f48243214903ee07d803b25b5074e13f95fa83832b4c6b68aca825f36cc2378aaa81b700d40118cd106c2100c93c805f0b1228dc06d8afd02a60ccc44f91c70b4204bc2378c8b02db1e443ca81ff0f760c1a097c035113e471c199815306c233440308a4b04261e443cd877d02f61a046ee40db80460d84668840324f20ab451b803523760bec8e392e506963e8c7ea83b914be036c54440498772012206dd151131e0f844ac8a68806319dc3524029825e0ecc01484cb15ed00a657b80db18d200a487788290ef200c409783b312522494a568c070ce230840958c13252e23540e94031805204bc1d980db18d230c457b924b202d00a657b8b8d02da04bc0188029073d00c609783b318620d2426582bc805304bc1d9816d18620d2426580db18d200c40a380291842242c63184fd038100a61a484cb127e13ec0148a3682db00c40b68c07028e2a0451b416d843a00c40b68c21111e28da0b6caf7025e0ecc06d8c690cba132c0188a3f042e1ad41c691a909fa312c2878c62825f036c634816d060a30c40978b8d0a2a143c0659583043a1e34839906d18c6301caed8c21093213f4609838d203904be1828c310e7605b406d8c69006201847948a390f42068c0978397180e0b841a994f30cfe133c220801d181615340e289ec825f00c451c816d060a30c479487a10346318c0c380db18d2140c0cf8a3f039e1f2c17d8c13025e0d4c57b8c07058a26ba097c305186200c479487a114721cec0b680db00c2133c22094f32ab2153420d85d3070a04ba182c16d01b631a40188f291472021486e81a3171a318c175c395040f251c0e7c7850fa61144729419b837e0baa0b6c031146d04be12f9282806300c410340d9825e430c8a5403181b22e3401880db18d20e5418240dba7ba312a06ccc4b00c2030428a80d90e1a30fa06cc21b03ea036406d8f4f039d00c60b684cb076605b41c480311f46131c62e867903350e261d6816d06464e6433d819ba54a066c6344207854a30c20cdcc3f0146066c2818c4b21ba2e320cdcc3f00c2066c2638c5d0146057497180c327b6069605a844883370eb47d18f4506764e641c48c07159e3082034c2070306132c29c4031987e00c462e8323233a1f74034871718aa028c1d68059073a05b403088a305d62e3463483952716066c631406980c23e54971403180620c8c8ce87d90ef20eb402c816d07a6131c1e58e950252579427d8ff9189500c6191919d0fb21de43ea816d02aa0eb402c8211073a03ac26383cb1d2a47bc094803109f601140348c4b0eae3fe43ff8b8d08e2069422a875287a70c8c0b6808307660d3c609919d098e3712041c2111e92020a1e8c895051108fe0078019047e22f2171c3d3154e0a941e98aa70552368c6c48d5b0692132c56883c309f6366c17189bb08fa0f421e9c3f908de368c6c483d305c62f621fcc2a708de368a1e9c2a9154e132c39483d31b3e236441488310ef21f7cab78d5b18860d2c03286051f4659b4664834d1a0d0f4e1548aa708d6364c30991db0832321422f83d91886019454188591b362e9c68343d18552211474542e39ab6132c1a48e95000a13ec171814700510b8e34484cb1ab60d2415e40bda46e02f20fbc0610d3a204a0dfc0a3010906ae9458cfd1aa23a2c1ca8f98820319a416540ff85a62fa2051c0a1014603fc15486c311d103fe154810101fe15dc8b8810101fe06ac03085690552230c33a867b0bda17141fa83671995040603082a90e0617042ba844122e103fe14f80ff0bda030c0d58001005e479ca6782a500c215a413c82a9230e2404344859b121a06fc26a83170c822ab44ef8faa81ff0aa4052856903ee59141b381ab00020a9403082790c0248a446285c30e7e03fc10d80bf1eca533c8f3810108ba03647a740ff855203fc87393271206332a0fbc1f70bda17141b381ab0552332c6f9852305c507de00080a50552152406191e7212a0a7c15281ab0ad209e424d898f0a6a47c41bd842307a506ae2b4800104f20aa40d585eb00c20fe417b82ef0232252c89c827b299e479c1fd83d0835709ec0fb85ed035615a417785358e9612442bc93e883ef000414f91e7299e15a413c82a92c0e48a45e38669120213520d5c061055215a4b2282a5000209e417781f7053e0d9c2039187120215e418a827b299e479c09e8317259a59040d58fa31f3225046a584c708d235a44ad8be68357000415481ab049e304227cc2a91c7112d639987370e061bfc4828e751f4621044f880c7096a132c7d144b58e6a2c64234957b16290dbe2bd82ad051a2baa19bc53524bd0b8633c873b06a61a920e9c33703a50b5e17082d686870d0c1d942bd86ba3e8a0e8c21d0322277404581d082cb00f456d402b8c46021451c81a3005611bc51e402b8c46059451c808521ba11bc5098945148600ac22184110836479440f87d30f0e1f3415e8a2d072e105c4fb42bd9486))) (q (ReplayFast.packedGroup 6 0x17fc0d740e5854e03942fa8b7e83bf024439c81f72235041e12a8ef6811f0a9c0478de303be041c17b8b4b1111077e0478de30b460a740df81df0e7643940f48655020e0b5c17a85a10a5a0184aac94f3093624c411a85d30dd210e413e4235a5d209dc11a41df83be0b1c17d92cc858f041c24b41df811e16842cd873b21ca07a408380611c920e048d08496811f0a94048808f03be09f211ac44314bd077e1a9842f020e168c1a886e303be2982107cc6f046632820efc42f0b46018411a890d0b92041c1a883530dc602442d083b9086a166c107861721e607d40fd82b50c36487437895cf0d82125c2398a5f15021f3c1ec8f39127a0b1c5318a65272e077a163c0651d7e11bc6554235820e0d441a9842f0b461b8c048808f053a0ee424d84350e761a24163823522c6032c06280db078e19049f1843b1bae3f14a868fe4846b4cdc06480b70872262c3d793e304690b1e2a6873b24e61eba047c10706a21b8c13b842f0b4601842e5890d020e0a7404884350b421a742c4835306a2024419183b90936073427d873b00c2125c3d793e3058e120c2398653011e0dfc286817f088615f4203805f21e6487412e879b0fa646bc670846f14c910be1a98351020e12ac1528353020e10bc16d86f30122078c21dcecf1d7e3b3475d81371d7110be15286f306a60244083827705b6078c75f8ecd1d9e3b0475882e71d690e164b6953712e21b54127cecf2a523eaa088c08b280d041e083835305de0464088827705f60d4c15382ef049e267439d90e503d20b44aac8380849f1cec87281e900c211042a6925705f60b42088c10706a6378c39d90e503d20bbc08c94f305f6147c92b8061085e2434aac845b054e1c4c6698381053a44ec03a891100c204441278ae912da54dc7a1897108ea0ccc36a8faa849f3ed408dc4e51875044603a8f2912da54dc4b88ecf0daa093c76d410782221cec296891121ca07b40f5898f054a041c153829d233647c426a843b070a501c25b811b09161244a7989811176423221dc1bf11110e16088873b054a0a9c083806104fa297c96f844111110446152810701220a9c08890dd14bd044604882a5020e10ec153829d022209f42e5869d0e76297c73e82750892464c247888900c2168432a929506f10446045940704ee046c2f78a8f1176375c0884107820e1cec030843b0a5a43944c781e903d6111c14e925723e2110426a8384888f47e446f887509a910ee08c843b280e0b760488175831a09f2083c06120d63234048869d1bca229c15282a7053a0ee42688435088e00fc083808b2086501c13b80b7046e04d432a898f0206046c5478e4d079e22ec22587e30fde20040ba82dd09ce191c3268f9689cf0b7433084791432131c1c68ae0888f13448358091086a16841dc829d054e0a9434e806104fa172c48684e71cfa278c72495d3088e19642478f1289cf01849ed8145027e213c9c88cd125b2123c4bc44d1927641ac14e913b054e0a9404886f31e520d8423a90dd20d602444a284d11ed238ec7a1806504662922268ceab101601941cb8aa6896f12dc0148ca114ce31bc58c838904661eca25bc96d08de28b225ac06500511296467857c88a306fc86e405780ae28e2209c3ed080d0e66135896e86df0064008806e863b02dc30e422b85524534ad580610c6e10fc2218109009a012c46b8277054e186c72882210d820674378420f8c2e423203fc50700fd065e846819682974b7c0d7412783d607ec0ad8a76824306bc7da4115854e0162080c9d11e6d015e503834b1571013e1078362801f003c08085691289003e0278121001d013e29f804f00ba045416790cd26ba015a08ac04f0a7e2fa42b4817d09e208ac09382a1053e045483e927914c10486146829f054212dc2b4827d00ba25148218b6280af104c090400f8a7e013c2b4817d09e208ac2bd805d23e244ec00d8057059e0c7400788ef0d7a2412007c56909e214fc02791f100360b3c29e801904ea09f4007817d0af61c5491b84650456017407e814b055a0b6c2cf85a8845715ec02e829d125a47c489d88ef0036015c1dc8f2682030404177822b053a09361a6913a8457040417785e305ea01742b486ef009e14f4115824d051a09f401f8305122909362288019049a48d2115c57b053e3a8425241158a7e14f4115831d022a25ec4868e748203013c9b5856909e24a9408082a7053a0e62080c04f26d614fc02e812102020b3ca8c836f094b0aa414f8399920216b21b7c04f0ad214f41cc836f04fa0a84a299310873315a4377817d00ba481c96b95a323e20a8426880db080e123cafe41218ad2004c010801b23e24c4414f80cd04f9013e25285691c0e15ec29f83990d7e334c2738277226e0df409085ad20de0174480829f096a032403b8ef3009e101a25ad4a725ae481c84d8e172a322d2c25a44e78b5a0dbc14f890087331afc1cc44d1806216b224cd00d05e911c61ae8e751549117e1548620877b01947eb41b7ac4602441de40d98d661c941088187072a1404105801f07f203640db436381a60d8a035c5030aae1b7c861865b00d5114615691f12a2217e2211d0f122e651b490543f9841652fc268922287c30c2478643d39e4a3cbc77243cba0e20d6a182c3b90441024638c80850d8630dc38c83610c72024438c807481231c641b085f50b26) (q (ReplayFast.packedGroup 6 0x47943039621103502d603c809104fa0004a6791e7027a018405a85cb121a069461b40b5855200a403c8091024202441528001299e479c09e8061016a495c6d740b581221e645bf4079812209f4000829f054a533c8f3813d05520d6c27a92e900f2041c01481ab035e02d422241ab812204867dc862d1f7501e614f827d25d20a9415480eb0b4e580c2ad8275298e01e40d78fad16363be2083c00123ce533c1ad84f5012204f4a828443035d02860538235020e151429d8091054a0004a6791e7027a0aa403081212a6224cca828937014206bc0558035079606c43cc8ec924623e1431682ed1e61028600089372a0a0aa405093dd073e0374ae68bd30eb20e544b84121812209f4000829f054a533c8f3813d0552018409081ab014253ea0d5c2a90052151429d809100c2037471a95cd066e4ba461d83cb03b21e64899412185524b8c61b80dd07cd041e053809104fa000414f82a5299e479c09e82a90af215d408392e903562be42cd959925ca04820d5c0910885041e2ba85790002533ca3285450a760a9403083cb04de0ad41ba8c0b05e9029e11a82a50002533c8f3813d00c2029c29d8545020e15ec2bc857507f619a412c80a304f244dcade82a90355096611a8107014e14ec2a280610002533c2bd83fb0cd215e4a3282f704fa09bc6054107814e096408382a900025454014853b0a8a0184a6783fb054a479c09e80a1228230dc83393dd2265041e0538001055203acadb857f020e102c1b841078002533c8f380a704b215fcadb95bd0b0604f4849840d054a0aa41cf8001020e0a94a678ce524860aa46a8928b29ba06c474a4259814e000415294cf23ce04f405182592b6e15fc05295bd00020aa407582fa84b3028c05385450a760a9400094cf23ce04f403083fb2a2a30dc2ff914122663e62053c23500020aa40308259014e028c00b95011f95029e05386a704fa029c000806104b20c5411a82a523ce19a4781925704de243417b800100c2302c16290f7000245047d18f99070a30ea12cc0a7046a000414f94cf05520184adb824721d2157c00c825904fa09d429e83eb0d4d0bee1b8839f2125096615480a3002e540417d8af8814f08d4000829f054a533c8f3813d01d6018405380a304f223b400b915704b230dc1d7909284b3455c1bd82b7048e21cc08f40a7846a000414f91e700c2096492b8559014e5a5412340a78ab60a9400094cf01d60b4c1b483e32a6e3bdc7cc8edd05ee4da47d587ed0fd21b543b0884b014e541c0d88fa1091e3e921f1c55b07a7000477b8ebd1ece3a3c7cd425980020a7c13e92e9054a533c8f3813d298e547412c423580020a7c15294cf23ce04f415485470a7e4fec1f184470576091c1e988730b4e5454014823504fa419c9748445035d08d600095151f3208d45bf43d38a8e000414f84470576091c1f191e727f614fc2a682a5299e04f4154806105de225c15793e9278a114c051950107a5114e14f82a504fa4ba422284b9181e3e92223c3e30002479c9fd853f0a9a151c14f82a5299e04f4030809104fa4ba413a89c7088a00648748ba31aa612e41fec1af1f6d0f8e00091e727f615342a3829f054a533c1f1809104fa09d400c90e91746151c000829f23ce4fec1f1809104fa533c974853f027a01846a98675012214fca63844687c700048f393fb0a8e0a7c15294cf027a0aa415d824707c609f405180a52a0254545bf8a5c87c7000414f82bb23ce4fec15294cf027a09e497494c7035e303c7cc438385523044402896506660ff2167c2a908d235ea093c3831e2d01b600c9192804719ec2929401000256dc09384d480031d7c01186a700021d7c0364001854a00049214167835e0b3a03ecc0d1a0a2d4a022c7411f6d00de3168fb8800f13ec01b8fb926c61fb47d7856f000e1a243f187430fe60f8c336849d008a38143b0855d081213cc860899708a611549248729288a16d403e8167274915f60b78f34878f039486e82a712fe536c2c78e7512fe163ca6d82a1055256ac7d1954d0afa57ec01e83c707ea3a322c7c0e50b463f422becfa316963a322bbc0e51ed915a6072911a8aaf1b5433345498daa177a211c4230a35139e99392170a350c6e072827c83830704768831a86f317341bc81a887a70ebc84783d28987412c95743d39706306c6218999184d03960df863b0c6a024403085e71da617dc2f880e5040a11940fd84c309cd03960df85e70be2024412182a91da60a9c31c827b00ea5454a7b8fa303960f4c73a85ab01c9021604283608a7329ac27e8a648a6b030c102450d943a2a2c553820b1541140693c805287330084008839889cf3b7c55244b7951628d41a28a02895711744c742cf9a9e0b3c10284d101ba12ac84642cf8552036ca678d4f006a08446c291cd0fba1e141678205000a134474f95c302de532c33c80ab135649ac6c142cf8552353c01a82111b0a47343ee87850fb21e5c3bc84b70552036ca678589006a0a7c63f92c90b5a267461b879104b633ec11882051d3e19ec190870f2b8659641678cbd01563c0c4758d88896f0aa406d84b689a300147a244b781d63bac7598eed1dd202044bb8b1a89574f4ca65448b93b206a2241ce7513c1116e8c58cb0888f335c286442f8d3e1a742e587f885f71c0c3519442858f37345b5425586120ee41dd8f0c846b) (ReplayFast.packedGroup 6 0x2be42ff924482970aa44ce80610e1622ac669414380020aa407594d52a2a0dc209ed13b20a9046e09d829f023644ec353411b800e0b5409a813d0002046c7d141079dee00040758de5020e0f4a09ec001299e55aa09dc13500020a7ca6782a90cf61354011813b2cc2003c4b9413babf20abc26a82a9001a04ec2af82d52ad604f45aa8cc917b2356c4b88d9b0e5a15c209ed56b05aa5184154800d0e4204f41db87dd105a0aa40a190d921de13444dd832f2515050e154800d08d2279c48b413d97822cec22d8759282d04ee1189461055200341d7813d1a9e2f046ad8d1f1aa20cbc396813b23763554412875911b104f611882a9001a1cbc1db87d50f8e04f41548d351d16434c6c4832f1b3d04f6154800d02762ed463a846912be34bc067842a82771f1c35a92a105162e4a09ac00712f504969ee81ae824720f476c4113808204360308134820f3dec73b8edc81df54dc12786d509c90366101811080eb000403a409f80c2049432b83a480e30ee4038409d851a0eac156834d07720eec14b944306f101ee1538abb01ca338c09d92430c6613ec03d807f9a9e532c74a407b8a2618ca034c339067a0eca023cda505c62d52006c09f17ae003469980471b460e3c04e404780fe0a949ee8360801b011c662809f17ae01fc006812b1a06241c6d1807b06a636840348b5080f701fc14e8c83054a2a8c0238cc50256340c00689071b46036403d809f2a9e439439d80291b420cd403a8ee116a103661d1807b1b3a027c5eb8187041a01fc10f8aa316a2034c0a987530f02041c48d4047813e2f5c03f800d008e03640f4809d072e368cb118279226d036603f8047013e2f5c00681b71b460e5c04ecb5100f6027caa7807f001a02741528aa2808f01ec04f8bd700fe3674699838b01b20abc1588d03127636841e6804716a1036603d809f17ae34cc1c58d9d21a61f2c3c2841716a1027e04f8d84816b0004451409f80fe0874006807b1b3a2a0493282a516a2051c6998aa3198a12b46d184fd071a02768db84b51dcd01fe03f836100f64f7404e809b01963c3a04ec07b1b3a4f746d184fd1aae0864006809d013e488c2ea8448813f0e4ca528cc4813b01ec6ce8da309fa355c10c800d17ae071c1059223082258ca03fcd851aae2d4403f80b527ba368a03fc00100c2228c04f400d80fe368c006800116a202746ab80b50a2a027e10d80bf17c90276152800d86c22a8c10b807f1b4613ec03d8d9d0a2a2f5c0068d571e1e071c105809d244621f42db856308d642dc3fd8414801b01fc6d18aa30a2a2f5c03d8d9d030e085c39184fb053a320c00683a301a6027c8f294bf01b2236c09186af03b6158c323810d094642dc403847881b301ec6ce8bd7030e01fc6d1872309f60e5c1c78cc51a6604ac6818b5102a61d4c8518781020d027e10b881f102e1e1c3c48825036a43bc0b48b50801b01fc6d18aa30a2a2f5c077809f013a11ac03d8d9d030e085c64183a3001a43bc06c87530f022d44083c07b1b3a4e3426382091b2e0b8466240d98a2a2f5c03f8da31546085c235809d013e03bc641800d21de05345a8815502a64e340b581691b2e340cb208351091e3cca006c3a300f6367428a8bd7030e01fc6d1872309f626c44da8825104e07fc40b875310be4794a5f810d001a05445a8400d878a0034b4887fd11021054304828880ff144c6c2407b80fe2a8c1528d5701b201ec6d140f98832044c2fd40d995462d4405a81910a16578203dc0610a121af408382a51aae03643f092430332001403d80f9198a0e445eb40d9854a355c08380611e8a134403d80f9198a03645eb410796a213e426388a51b2d03665a882130e620ed43ee87850fb21de435e8509000206cc312809b0926365a03fc0eb00fe3aa205ac2110e4a1b341d681c7076a1f743c2882d17ae018405a8f0f030643bc281929b1b42131c0dd81e11b2e05c40b785ef107608540b08aa300020bc205ac09b04221c9436683ad038e0ed43eb885f0fba20b45eb818321de36842638d97016a367441d810701b20d8400094ce820f27bca678a9c81b3036410887250d9a0eb40e383b50fba1e145eb8f0f0a0658dc28391d91a65036610887250d9a0eb40e383b50fae217c3ee882d17ae060c8778da1098e365c33c80b51b3a1064935847d1d2502d641690ef0fa61e14108839d030e55dc06c816901de079a053c00700f1028600380912a2a01e60df80e51e5101c61a6875a800f0004a6791e7027a0aa414f8235014e024413e80712b6e001c29d853d0e2a091c8748309003209d41bf870b08ca06842038af8800f0004adb8091064601846d5840704fa0aa414c95b7054a25cc0038af908864b7c224839f012e59da003c00105523ee475f8fbb1df253ac3168449000e3eb2038c0a7012208d400082a5014202d4038950504fa0004a6791e7027a01842b5855924ae052a038c079012209f4000829f054a533c8f3813d00c2172c486807125d2531c0b3407180c2024413e80790b96243434f869d0b1202d41a7825f0646000414f82a5299e479c09e826f1e06041c03890591d4e3a7c00294bd2009041e15484430892053c20884fb0832041c6aa919d0fb21e5c12b83011a01041e1548107233a1f643ee87970fa6095c0a1820b23c62e4c5eb8bad03c2437a083cbc1221631e41548d5b1aae))))) (q (q (q (ReplayFast.packedGroup 6 0x2e415a82a5040a168472486c112ba0ff205cc009056a146cb1c86c106ce168410240b58012024416086ef086a334cb1c83670409029600480910f3202b40048023069e001c05280b504ee0a7c06182a5000206bc055932712ae146c48c40238046002400380f7017603f411b82a506aa02bc03088930e3619ec061809106420ddc6699173093502d6000950520fa0292058c001080e014a056c0070012024415480ad01624b8c61b891d016a13ec62780ab09fe113c62486bd222e0ecc01a82a900520024614835d07860b04b1e8c46816b02c448e8c37015a002419182a5189e30a474a8349023502c60618006815b001c05680c3186d02b615280070d9a030c154800906464b8c48e815d11f9001e1528009015a00040308053004602d4a678091000e02c205ac009000202b4a678091000e0d741aa869d02ea0c82058c35d06aa1a74190827d0b96374a011c02300a502b6000840f00a5029600080a38812014e154800d00a611a410282a901463a2c29a800901224912051c2a900120a946a88765040a0c8c00080b517a24f2c49089170bde028ca6781610161028eb20883b08e623cc6c640538002014cae18009054a1cb4051932f015a0294658845b00120a9459d80012b862f046a791e7299e024419180b91aaa13fc20b93a50f021d6440b964108e6136c22140a58002014cae180a300124cbc04880a5015603049228bd881830004ae18009064646743ee87d323ce533c04886cd017226ec5ea8e9517a6590423984430822136205cc50701f1029600483230002014c8f395c301464cbc056829f299e02949e580b900120a941aa867b01ba0aa41908923246e11841818e9f265a287c00d84ab133a1dfa05cc009054a000402995c328c2028c99780ad014a533c05c844b055e03045a481070d9a0024191919d0fba1f4c3c282a501d62d3c404820b2aee1f141fc41078012024420c94c681830024191919d0fb21ee409882e88173002419193cb1622131c660883b2c82231c66140ad80120a9404882d51e06197a052c009064646743ee8785265e0a7c04880a5017202b46648f03194d02e6004809116aa3c0c59740ad8c4a105c056856d128a360a056cd351b12366c4c28d9e814b00048f380ad199202945aa40ad830a0024191919d0faa1f1c3ee87d3054a0d5417c80012b86479c0568cbd1622477c6618b9f09fe1adc26e90d3098e0aca056c009064646743ee87d30002479c04880a51692144c8ef8445169e104434940a580120c8c8ce87dd0f0a06141af82a506aa498c312841709f6001407c888d1b29028e02980068127248c6cc405380c2002415283230126030405c80ad000a1834a6580531d3d024e15280930186353a049c72d0136037400482a5064600040618035000a02ac30694e9037a532c74f8d2d197a17bcae693d7065243dc44e40538d5619e41f9869a802b0aa411d4009854a002405f80c3002a04d4029400980120294051827c804756dc3a54009853e005405280930046041c00091e7014603ac221914925d21d2c1f295b90012047c32a906b0905002605180011bca03ac1f295b926620f4c7d18ef7049e3b7458d874f0012002c3f18ebd1f42421c400864726f9041e04980a50146415a011ce75064a008c3a54093800208b48f394cf002a04d4029821b08ba3d9444c8f4e80a7024c2128f98802b001c13b82a9002a050ca28813b00a602940518001080e0aa405f9253000256dc9718edd1ef654dc7cc85b9072a1a42029c13b014a028c000829f081e24040834015827604d4052801500a61c5c06180a31f46150c3a5861d07d22632029c0a5026a04ec00a80530b765532029c0a500a60f94111963d0e220f949404053814a04d409d954d002b014c09e8717015e052ca798fa3003a0d9c00a889d181651b4547413d80a61a9c2d0859b0b1204f40a594610002533c8f3829f2b9e053401a80ab29e63e8caac83670a46535c64484c7224646746db8d0b07021f744e68d390f0a05bc8ba414d8002533cae788fc80a704f414f805300c205320a5c001017e570a09ec13d029d04ee09a80a5029604ea0a7c02329aa56f20a5c6a700020aa42cd814b0186533c14f814f027a13542af95f904621c54157909902d2059c014846918b2307c8c2815082d320140b48bc51ade23e46914169855211a41678bc911f2349a0b3c3450aaa054415491c90faa07fc23491b5160d054656c8b6713322cca0a7c14b053e166c154824700c205341c18c11068a0cb45928964829b000406194cf0146573c031861d1319052e1518c0f027b1eb409e85a1004636aa09ec29f057504ee0a1951c826b029409a813b027a050e0618006827b028c484951c827739d43998bbf064904d605280a30be602947d1813500c2046a09ac0a31291046e01a82a9250a057413340a58552003408d809b018602fc5e78d4f28c21cbc09a92c9076e1f743c280a5000a392c3068d2d1e06532a09ac11b018602fc6a789a7179e2d2405780bb013630dc1a290591b12532c74f801f112220ec6c1411b8002018408d821b016a2f9208dc135053e046c55282a90b5a00044dc86ec823704d408d800705aa3e6208dc11b02764f7461b413b8e66244400095b7055254549698c39258a15e40a5856d248a0064219955c823704ec14f82a902361ccc09e81430296) (ReplayFast.packedGroup 6 0x46404881bf00ea01e412181bf00f2039404885ad133a55646fc4243aa2a0c9c5768fa304963cca03cc1bf010a039404885fd00f225cc2d292af03e607ac0fd88ad12fa53cc232829880f302443538379010a17f42f680750122090c03c94591e410de6048807501ca4abca8a8c3b1be60de21d4c51509290dfe81e8298810b039404241b1886e06c2165d07d0a010af69fd92572425047608e81a88457073c43d420185920b2c00d93048397211c6fd41958746034c3c441658542384c20f863d0806167c31b84a109a200b40b28747078e1664072849b084608ac2e8843909a9059615095fb0e8e00b40b2836f080600f4153837f0752072c24785231f4905961508e13083d00b6072816505420804309863f0e3a154c15e85f90f3e007431184f5080a0f1c0378109209600b40ca899b062a0b1c9e888550326253424480d3231246442d9828903fe1f5486a91ed0381065607290811eda184c2fc8fa3032a3ed2100c16501ca0af4120416585be08040b2849a8403167c0b280e50f3e184c00e820106ce0dbc20183c7021218f4b4587af0efe13a4211963922c10806100841e832b21cc73a9441032913d6309801d083e0a843ed416585be184c0b2910e89d3134420d8442812b110c04a84e882030a4c11d409d90860402000c001013901e6000807889e7000442b44ef800214e2275c0010a1910be00088a0810b0004042406180c210ba23ac00108e9138e0008cea896f000425b4073800201ca02bc00100ad078e00081e281f7018407d412f800204ba182c0010609066e030819a89b7018434343a980020ea2015c0010055037e00080de89b300044d244d580022baa268c06115cd131603089ec897301842d744b58002278a255c00127b105de0308176894b01843da44a3800223921fbc06107ed128603089a0892701844d4448380c21dc21f8c00107e10cde030833688fb00044e444798002202a1ffc00107fd10a6000842888af000422b44618002131222ec0611ebd116e030855088ab01843b6445380021c4a074c00101d1113e000892e888f0004695442d800210b2222c00113e5110600084e2886701847a7442b800216fa212c00112cd10660308440882f01844a7441580022ff2205c0011af910260008a168803000444443fd80022ef21fdc00112290d86000836087f301846a643eb80c234fa1f3c0610f6d0f8e0008a5e87a7000450343cd80c22fda1e5c0011e510f160308c0a8787000482143b5800224f21d8c06127f90e960008c9c81a30184068423d800208f21cfc0010ea90e46000958e871b00048ae438b80022c321c2c00114510e0e000880c87030004668437f80c2276a1bdc00114c10de600090f286ef00049cb4371800237721b4c00114410d9e000914c867b0004913433b800247da19cc001146d0cbe0308f00864b0184752431580022642181c0611c910c060008e5485f700048a842f180c22432174c06111f50b8e00088ba85c300042a742cf80c24f7a00bc061002d0b1603086c085830004aaa42bf80c2230a15dc061116d0ace00094468563000496b42ad80024d82154c06111650a9600091a28547000455a429f80024c3214cc00115390a5e00091c68517000455c427580c21002133c061112509660308890819b0004066423b80020ab2110c001044108d60008a0c845b000453542238002296a10fc00114b1086e0008a62843300044fd4215800228aa108c001150d082e0008a6c841300044ff4203800229420f4c001142907860008a4683b7000452241d98002295a0e3c001149506f60008a748377000452641b580022ada0d9c001142106c60008a8a8357000455341a5800229c20ccc001153506460008a488307000455f417580022a7a0b5c001157905a60008a9482cf00045544161800229ca0aec001156105460008a66829f00044fb414d80022aaa0a5c00114f1050e0008a4e827b00044fc413b8002295209ac0011411047e00089fc823700045074107800229fa07ec00114dd03e60008a1a81ef000451340eb800227d206ec00114f9030e0008ac68183000453d40bf80022b2205dc00114a502e60008aae816b000450040b180022a42057c001152d02b60008a22814b000454640a380022b02041c0011531014e0008ab2808b000456140238002299200ac001141500260008a92800f142c0e84001800e02fc00380c3008a008c15485ad053e2404003806100120a94011835d008a02ec0578f010e360cec44e82a90b5a0d6c191800128ae018c25083d928a24cfca33808300290116003806100120a94011835b06ba02b400080c3017602bc13b8f01008a541427b81ae808b0a7c00092370145008e00380c3015e008c0528009069e02c483e80bb054a0004154806101721c2c0298205016a011406081af09421c1c36d40b5800e030c1548053267e494c1529451015e00240528023017202d404d8323000213ec06e81af1d7e3ed40b7912707610376385870709cd030600380c30552081405780b1094a02d402281af0e0e0c4c15f91d71949014e00380c3015e029401180b1055202e4252870b00c202d402983e9113a439c54740b980c202940048007016215e434e869f015e02ec06182b501720d9c27789a911061684275911f01fa22b205cc007018602bc0528009004602c42bc80b500c2)) (q (ReplayFast.packedGroup 6 0x18544d6818b1272424c39e84e3072611f204bc0550022273c002801f01ca54544d686130ad224e439e8331103a049a03dc0550022273c2d482cb00ea545460140558022273c98783f50b520b2c22f40198daa3bf2008c2990c6e00442b08019083d004600882b5000a007c07281a10886025c03d40198e720a8421b40118e7200142b480e5003e110c00883250a9601ea008c739000a15a42ce891102ee106c1954005802201540028019003e039405394cb25ca0a9c150856b00b20d6c34291bb12460b3c176827d04e6044a053c73900324f4c0c54055854e015203fc0350996593c032815c80ab00441ae873900324eac1aa40218a6e0d22002c2a7004202ac01a801900220c8c00280a500aa0e440168e95055a13ec03280a723d610f4212405580aa0042010c02100220a9c02ac0591d8d0086010873900320fbc1c840218022008415380a500b2015401a8323003e3b1c150807f04be0fc203fc44b00fe05740b387a50bc101fe03283b317f217843d280d480ab0e4403a8ec680430a84153801100b200841c88ec680430064016840d2172311200cc0190022001402a802109b2081447895c10a2207ec07083c50eea023c05940558022001419582df0409006600c86370022001400f80410042136410280552b8211540fa84a509020a9c1ad8fbf06b9008616f801080330454008c2a7002200b400c80210e8e0cec7d14021803200d401083c728c2017c052807f06e215040a6407f803200d401083c728c2017c0528011005a467423587d91b4e1de426391ee8043443c00840198db20046153807525920042002c01903ee0a8405e800503ee00b422f401983ee15a400281f7005a01d439c873d248600461c88ebc800b07dc309801104f607dc19182a7005a001403f4011854e07dc31e82a1017a00641ae801103be152a00cc1f7003e039413e854b25b2077c485835a802307dc309802d06ba0d540d785970d3a167487e84930022006401092c507f107de00f9091063507ae11083de82ff03943118f9b25263ea203dc31b003f007c03a8365005a01ec072817f03d6059415381231f460b1c7cc8fab0daa3ea20f5c01f0393569c084417f822a007e00f82df0471011e28f834d0a39007e15082a7008e08e4191801f017a072404d820508fa032c39290d5060a10bc3ee85c7072a1e140bf929a839301ec271401f854e007a0d7c35d06aa16740fb940d0c1d007e11c8047035e0c9411c8047035e1a742cb859d0e7201ec31b8459058a07241aa81eb0b960f6c87e801f007e089e0458caf057d007e023807b0136557c02a82a5040a138c23e85a9003e2a2416d8bd3105e0ea20f5c2c51b224f2419081f303d607ec45680d908ca14642d441c9808e06bc2cb859d04721a7422c82c50c6e1ce403d82270576194c3d8803f011603444d989c105c60722113c047047206bc1a7869d0a9a0f6c113820501a20cac0458498844f08e4023869d07b6165c2ce8459058a18dc03d81c98136032c06484a5054a138c229847c835f08e41ae835b035e521415b82f5007e09dc1978084835f011c11c835d06b601ec0d79597061a0ae417684591b222e9c87f41af86ba0d6c9ea82f51b32022c1d78fb481a306bc1a440b38c6e1a741aa8321267a239a023c227054e08e4023847f06120d74059808b05e902ce0538239008e09dc23f8309081e0df403d83af0542024c7da404780f6103c11c80e508fe0a9c053857706ba502402384952a0a24dcb4f83af1b323fd40e182e903920314059965907ee034224ad4f709663ed223fc2ff0471116e73f8e8888ab0f9cae04453803e10ba21bcbbf2275048e1c5846b0245035e11080d682cf071c99c8166886b0234066442384760a34065827c88170b4c4c743cd8daa0b1a1e1c2d3280d0e9e2e388bc86f31d9c3b187bf03fe0c1a052cd4f014a37dc016840a844732c4111846b08de32d40168cb6859b03e4235846f17822f140168bc8857f39f422e4031857e1e2c166803086930e4475f42bf812225141a48cd30d761ae422d836084e314c40f883a704e20afa0efc61303bd0cae0168852864f06fc21a42cd837e242214cc0e5262909ee07295b4803714f400d427981160f0a121c1eb0b99080600b91168317039431f40a781ca4202050c4c92569027e1698f5a810b157c27b40539386014a00dc54d0989005e00d80a7010a09e413d81bf0bda17f403a83cd062e027c00b847f27f2090c9f6409f837e01d413d801b013e02840428317014e09e407285852b32090c14c409f810a006c0df8075062e17f42f6827b04f2029c07282cd031615e422a809f0531062e0df801709aa4fe4121818a814f006c0df80750402021404885ed0bfa261c4be8d991e42029a100c0e5040208ea18bc1491e5908060df80e5053249e48f48200814f09ec05342cd81220bbc00d424b9bc2128a121c1f323ba0962100c27901cd01e623781aa803706fc00d80e5012241ac200401b848601e400d82cd049606fc100424b8a8e2652100c07900360244166853f01ca090c4b986a70402090c03c801b059a194429f85470592075c42384bf1cd207cc1468316848701e400d82cd0a8e0394048824308a61a9a121c07900360b342a38091037e01d48ab89e906563e8a100cca31549006e0df8243003601e4122820101ca09a41bf424384f2) (q (ReplayFast.packedGroup 6 0x5c436a84511e8a0da411181cf107e077614e81da83af11bc00b802706ca0cac0d18023045a1acc277821b0cda1a2422381d703ba189c36a845106d20834736868283bb005c2378689088e41720ebd05d02e31c9c316862705b24d5443681dd105a129a087c1fb0e2a0c7a081c1e3072e11e2066c08f056101ee19f8388807301bc0df86a709da00e416982d700f6092431680cd092e37ec0eb953f051500e620283d9037e13b4353806f018e0bcc01c8fc51e6e33340b882668073040c01c8f411e7e18b4299920e8073040ca89803907ae1fa440a810f1fca3fbc0b8862d099a0fdc066410f80720f5c3f287450fd220544258e850cca0fcc32186451ad618b4314862f130605c47138837020a12c42664103aa263f847e38f3d1fda1e4c4c194ef02e2043c0818641093a0a0414b42499e7a0b947f6406f9f3601bc7998039037e3ea42b283d70fc61d0c1248ef7021238dc0288f671f3a3e649a8844b0b0e0bdc1954249837e01bc7d48f9b1e663eac1738f9880df3e6c0df84090aca0f3c3f487e7109642bc0378fab09ae3e62037c03d00de01441b788331f460b4c1df844f0b7a41ac124849103ae211c56282c6881306fc7d4440183be11bc08f43fb823a0ccc13343f982360ccc06e43f7893a37ea015c02b00510fce17293070d1a56ba1f7c5cb061d086610c846f047109b6136861887d709fc11d41ab83560f8e237800c87a7476c11d43cb9d9618b47664005800a108a125c005049504060028100836300140d8437f800a0dfa1e3c00509e500060028000801b001400643a9800a11d2039c00500e5083e002820e80af001402b4389800a0e22097c005025d036e00280da8053001401440df800a037a1c1c0050a4d014e002805287030014214437d800a115a1bdc00524e50dc60028b0486d700142154369800a10221b2c00508010d8600283d286bf00141e5435d800a2bfa1aac0050b150cee0028382867300144ce4331800a0e02195c00506f50c96002935886430014925431b800a0da218cc00512950c46002833882af00140ab430f800a580a182c00506d50bfe002955085d300149d042df800a352a162c005271d0a8e00282a2852f001414b428b800a0a2a15fc00522d10aee002912c856300142d6423b800a08ea11ac00504690ab60028ba4854f00146504211800a0842152c00516690a860028d4885330014637427b800a2c1a13ac0051a2509ce0028c90836b00140da4267800a2dca123c005192509160028dc282d700140b54169800a05a20a8c00502a103de00280f68473001458c4237800a336a102c0051af107de0028b6883bf001459341af800a2b720cec0051ae9065e0028c968187001406140c1800a030205fc005017d02ee00280ba8173001405c418b800a34320bfc00519cd05f60028dc882ef00145cc416f800a2ec20b3c00516d9059600288dc82bb00146394127800a238208ec0051a3104560028b42822700146b840e9800a2fb2072c00517e503860028bf081ab001464540cd800a36f2064c00516e902f60028d7a816700146e540a7800a36fa04fc0051b8d025e0028d1a8113001464c4087800a3742022c005008901de0028ce080db00146dc405582de2b52023c35f259900b6002808f0475007e00f80c9002e00ec01685090ddd00ee0028360805b007c064803f005a0bdc5a58026805b001400f80c9007e004c018802d0a7e125c246803b06b654fc1c0403b802e05f400f803f002600c439b8e07053a011c2c082f506b100b6002801f007600c44714027800a0f8a00fc005005a009c28b8513013e0f8c002801702fa00b401385170a2603340438277056201dc14f8435003e0bdc177848f00aa065c1b04055800a38a485284570e6e147a016c005004e145c28980cd0112021c1588017005a09e4278848f02fa0c141fd80550a4212ec1b0800507ca0e0202ac005069a0c3c22b402d804e145c2898277005a0bd401385170a2609dc0168005004e144c16d83e2805b03340448087056201dc00b8031060a0fec2b3830b023a0d6c0be87370f61009e00b86ee803f005c4a285bd056201ba008c221046d0016153800501ca004400f802d11a6009c091840f082a01641b7919315ae16c40bf4027854e004416f82a1000a0394008801f088645240138221221e0014008801f01ca49140b285a30b32009c016836f06ce47cc31e919301d225a43158497007a09d4382826706320672013c005003e03949ed40118022009c150805508bd004603680270022025c552406d854e01b204bc1630d0a130401384c280db0044921405ba8b239c200cc0192a61009e013801105fd0156002801f01ca091c12282cb0a8a01b2013c055004e0adc002801f01ca26242214027812e01541a683230022001400f80e5004e46ec2248443248a452428a84111c3e13ac03280f31011009e02a801108b6009c9ea8d991faa007c0728623005e3ed47f28fc50a923f8a013c0551faa001400f831111e247a402d841d004e0f140208ef2812f01547ea8ec700aa3f540088005003e0394a2c8d990d0a009c22180971cf6184c20e83f307d60f14020409780aa3f541a68005003e039415b89451d7e52941d7407b95e63fba02ac05520960044153807506ba107a02ac01100aa0a9c8dd847080ab01d403d80550022273c00280970596) (ReplayFast.packedGroup 6 0x57a0c7c169031e11bc09f81b1031e1c9c2c880150696227c44581e12a7e050a0d8c18f033b11a423781ba83370d2c19a8400831f02ec13d800d08d609cc0c78589249e091c6f68a82831f1ca405d846b04e6227c9a6815d2a7e091a0b4c3e30321058e0898065295a04ea0afc0bb00ca09ea0a8c1d900ca2c2a0a3c1e900ca2b3209fc2170426005206ac1c708de0352089c151042903e61a68fa2803b06fc00d801d027e004c18c83f520d609f42ca8d151f1903ae06d839f0bad00760a2801b027a0c649ae917701f2063c737821d0e0209a413783a68037006c00e840681af256c41140958476075c0fa926c803b04f400e808f04765564a6194f300ee06fc08c80d7022603ac164867b012903aea6d801c81af0bf44c9401d80ee04f4a799559011e08ec00d81bf003a263c06b899320fa213401f822f11ea4334ad195fc81af08ec01881bf022623d401f813309ca012e0158310803b01dc09e811929e6023c11d81bf02920a0c00e8ef3078a0a6c1be83e920ae012a00ec077029204f4a799559011e08ec2cd85a1037e09ac089827d003a0ca42ee82ce812b0464a6d84330a4a0b22025c0310096006c14e94f300ee06fc4c98113012a0f141f48330812b04cc27283108097006c203401d8036101c11d94f30b3643ec66f908d053640f400e80d68037100c06d801b0096072c075404b837e43741df401b85ee00f42d0840301b6006ca7981bf10660bec026804b1136023c11d822103d60df413680948037006c93c8987047504565a28adf16ee266459b4113873208ea07ec02907f60d2c19a81de81eb3b047678eb10aae3b3200cc0192a0902f62c8838c81630e341d940af85820802052c00900d2004c0a3832300ed020e00a84c702d5002604180a5022a002404184c708de044a052c0af06d605c40d84083801202bc0d8836b02e202c42638014801302bc00481b103360292004c30501ea51840af864f0a56209440b836b059a02f4237808301fa002205ec36b01ea0b34182946102be193c2958825102e02f40ce80fda3ca104407e411588de04520afc36b07a602920adc017229104e60ad815f09062dc2007c00f057d03f6231823a81f309a411d40af815e08140528169042e0dac0d88017036603e408a84cb00ca04e41ad953f03464f740898355133d03e6057832081eb029422881b0815f06c423780af01fa02941b580170346114400480f909fe03d44a2808281fb076c0d9846f015e1644052836b0362004c00a889b27ba0e943f8866b0cda19bc05880fd02c6444a0edc46f0715075eb1f823a839f0a7c009940703f20b6a0e2c5a105e2069c90a41b3985200ac61341958cfe004a0bfc89b002505462378028829f264c11d40498776012209ec2ef20d6004a09ac1470025047e1e2801281d70bcc16b801281c70bd400940c780260f241a140b5811e1a9a03bcb4b05ee004a00ac03501c602d4063801500ee03ac9ee81b3002e0baa08dc0170891038e07180c7002a01dc27f80ea81c7038c08f811b0365047e35f924c823701dc1da82350e5a038c14e813d0c0e0e8c00b80c7002a03ac35983a906c203c408d80f5002604ac08f866f0d0620e418a881912c6575a07ac6b3072e08ac83a40f1811e1cec207817127a610541b387af0501038e104807701d64f740d9838f046a1c8400b80c7002a0a7409e814f01c608acb4840e380ee03ac1c782350e42031c00a86b7002e0d841d4862d039e3ee43d587c3107e023c08d8cf70cda047ca9f8134818f005c1b081a3006901de03b803480f711cc1f2940b097a1c441ee407788a20ea2013c0e3090622fa009c013018e0a9c1d0807b0e521a241958365004e054410b801704722b9426581530346114403b82ad11b250dc41480f12195031e03d87290d120cac1b2802702a2085c00b81a308a254fc03b82ad046e0dc40c388d9105220c4407823902a20554257819507b249e414c407b818e05fc111873b011e585c063817f044608e40a8802900ca023c1958365004e085c153807b0596054c14e8299041e034c1bc80f5013611440b88415055a0c94308417f818e00c40bf8365004e075c1ca81c483af031c018817f06560d94013801723921f740d18451055a073c03b41c588a20ab20cfc6bd0a12080209cc06f1d79033e75e802380de01d2009c46f0272031c1b281bf004e0cac0cd81a3045a008c009873b044611441b4823d040d004e09c8365033e031c013832b02e2086c0df81a30046066c116821906ee05540098323099e10642a6841b066e118c21f80cf03b614541d1891b06d1004e0638027065605c410d81bf03460ddc10c819b045a13bc10984a71052203c3bc91991f4647bc094805f0f5e103c203859b0b420ad4178892707b20cdc1d885cf038a37ec00983ff0e2a136a0cfc0c706564f4c30f802c82e355f4abd8f8f055104e62378365065604e41f2953f080a101c10f858900be227c10c4139802e009c4a2846f043619b43448447002e009c1b2832b0346008c11684ef0d66075c0b881dd0c06181c00e81db24f2118c1ec8411083a12a423b813906d2438c8774139833e145421981391ec1077600b80270656068c277802303ba145482f41dd845a1acc1b4820d0d0640041d181dd047905c62378017004e0d9419581a3004608b435984ef043619b434484470e4e)))) (q (q (ReplayFast.packedGroup 6 0x13c011804504ce08ec012801306a602d2012c0450476008c133803101921cec014807b00560094067852d035e00341cb801b2ca244bc841952e804b00c40648723002a034c0fb812706a2077c11981590ce6009415587bd0f821be4305885f0f520a14006804b035e0e5c035404b88a200d2022c23b0052008c03d813f0056012c061808302d600c402780bf1f4603541a9835101ee004c06080250f86001c41685e90089012e11d802900f600ac032804b0062013c067835306a2004c162846b001a01441de87770ef207fc3dd8829060e025c0c580a323590146263812f01e20912027c3230169012e03d823b0052008c015817d02aa00340288323018e03f409582a10096038444d82968097034c1d1813f030a1d4c3b1804f0136012a028c23b00520ba4011802b001a05f40aa807b01a6019400b813f02f61ddc3bd877903fe1da4414804f052e026c051827d0a56097c37a8288805300a4011807b0056014414580c300e60194a9f924f01fa04742c4815302d9014600680510cf2006c354873b0475014633c802d04760eec35040298046099c1d48361005a493a011c051006a0d841d480530d1201ec01183230052027c0508451035e1a549ee80c88143004c1a6823a813f00ac0ef82cb00db08cc7b740298646005c03d802b05d20f94a9f95d7249e11440d1840703be11cc2c481af02ce017c11993dd04b60324401879a8047014401a83610752014c3448451035e00a47d180232b520ba2014c05106c20ea400a80530d120c8407e80292a7e04ac08782a480a301b4029809f001a16242658053002e00ac050805f080a0f6402890c5021205ac13e83e520ae02e2050d0b1126d01b6029802b013e00341a58065019e01ec2c484cb047602bc0698017027e028400b84fb014601b474380ad090a029a057c6030df600ac1a58065019e216423584cb0e52005c09f806d294605e4414882b0ef221a43b4817b23de013c04d80af0166004c1a682c5249e09d2059c1312712114492280e4815f0cc40c5953f025d01b600b84fb014602b4055850309fe029c036923b125902b627d81d10b7a0aea051c451002e028c0568503033e068c19d40ad802e068c18d40a3802e25140ab409f899600ac1a580530e5201ec11d80a300ca4d3404f8859001a1bec3f8869909f621b43be876b121e013c094809b035a075418d80e92a7e05ba051c053014602e405680bf09fa140c022850f01ed02b605c8017095a02bc07b40a3899600ac1a5805300f604fca5187f110522094337866d10d207fc060816b0d2e028cb0c8231236a0034a9f81b48147005c009865d017e067c70385bd008a084474080f6813f132c015807b002e04fc069809f0143528c412882b03fe1da4050409f80a600ac032800d00f62164394934d0996005c27d80a30dde027c7f140a381a60d2c34b886d10ce1dac0ff80a187a2013a04fc46b0da6027c04b953f0165014e03d83a3027e00ac30380f908de005465d823b069611bc2c88729022602b4083833b00a606ac66c953f014619b405087f1025213ec437824a815b044c265834b08de1644096813b015a528c318882910d2221c36a8fb4815b13ec28180ad01e62614125413b833204ec0b040ad825e03cc0564113802e381a07cc23b08de0054265807b005632ec234813f0c0e0e8c00b80f9034a082c0b081bd034625140a5810709fa062434194a30cd61114a05882508e62c3a07cc02b08de00541a58113099603e2096c4cb0e5219b446493770d9e1fc2089c46f002a132c015834b0d12044c009846f002a132c015834b0b2201ec3038729074604fc0a1866d0142560446493770fe204c4096886d0d9e204494c84d30c96141423d4143802611bc00a84cb005604fc00b8143294620a443488870cba051c09d91fb128a0c020a3c017007625140d54143a3f613ec00b82a3025e05d40d184510892007c125413b829a54fc198411386b23e8a079c21d24c900ae188802b06bd0356191835303ca004a05dc29d00f5021e1a68012809703540258ebd01e63bda025c0d50052012c05d812b00ae11bc043834b054a54fc087c03508de059409382d3002e0ba433889450191021e05d812b002e0a5c13382a100ca3afc1c78945010d035600b806f06de02d402b80bb01aa00a600980c700520d04237826681ab0a7413e812b096a4ba4a2d8545211a07b4331810e817711bc07e40af89f613fc057402980520226237801480f7044c05d807b00620354237808881ab02ec06a846f04f5035605d823b00f6019409d80cf02861cecabf83530026035400b846f21ba05dc7198246827702ec199813b08de057209dc23b00f6050cb28407b817601ec09d4143817601ec016813b88de065a05dc07b047604ec01881d901aa050c04780ba8287140c27e81e90a1e080a05dc01500f604ec09f814701761cb40ce819102be14ac4148779249e050c0a891ee82bf02ec0c8819d098e05c40a1415186461a9a0a3c191047601ec09d808f090d01ee0c781b1031e01ec0a8868902d2005c06a815f0b22017c00a834b08d206ec22881a3063a051c25181630fe2004c335866d062e04340a1407b831e05a406a815f0e4e16442568147036600541a584cb08d206ec25c820309fe23640c387f1104a1bdc336881721c2050c26e841100f506ce0c781b188de) (q (ReplayFast.packedGroup 6 0xc16d802d00a700e42d093e3022a03e41818110808b0f04001c003002b039c01c80e300d616842cd869d037e125c00580d327d20c0c1ed811c80070d6c01c80c9005651840df8de500120e741918589093613ec8ce87d90fba1e5c12e8003024a10b2001c7851e6a011c7d68045002a000c0c08105037203b40f340459e6a0f547d64039837e011401c8053081e00f404a806f017639bc015883306de1c0409e80f7117a03740bf40538072103c06f8039081e06fc02988330056423c244951309da094436a852f10c21fac1e781928073025401c840e813f4cc4993871e8097012c0154095837e014a022c045037e00043534045837e0112008c2d300210216169809e80f709fc04a401380f60214009400b8016004a053c27f014e004a051c0a300f504760e2807a803b0b4c00e404f84fe013a08dc2d3039d009613f8024805309fc014402384fe008a028c2d300a1009e009802700f5045e1698226822b0b4ca3e402185a60082016c27f0059044e4c9807a82230b4c138410f86fe01ea06cc2d301b1042e1698110820f01ec1698132820709fc255410184fe0b0a07ec2d304f103e60d3807a81ef09fc0f740f384fe0732078c27f06ad03a6b4a801281cf09fc1c0801281cb09fc1bd40e184fe240206fc2d3077d03761698d3a81af0b4c08b40d581ce01ea069ccd7002503269e68012818f09fc49140c38216004a060c28300f502fe13f953481730b4c65740b3a45601ea058c2d326b902be93c807a815b0ae40094093851e01ea046c14100250226176801280d70d3c009406984d601ea02ac14900250126134807a808b0004004823b0056103c03780a5038201141468269211e0e1c1b6404586ce00ac11d83f10bca38dc0848295008900de0468088803301a4004400180a6275401b85bd00d6014c0d58037000200ac1dc83bb06a20a7433e80188003014c0d5806b053a00041698359005601ac02980190092024c4534037806e01540188053001a35ac28994ca80ab01ac01b80310772014c00082d3222e06dc35e802b06b20a742c08d991fc23b1c7ef82ff016100de03583bb00a6000416981ab015a0d440158037131e0064951878e806f014c0d5800d00020b4c02a803702060f2a056c06b00a606ac1dd83b900020b4c0158359015a0a7449183e1003102b600681ab015a3ed42378460815b0e5c1e340559d9a3f8c7dd8f3f072e0152035c00100a601ac2de81ab00120e4c86e834880d702b4018806a815b0f04000406b80a6003400082d305aa0482029c40f00020b4c120806b06ce02b40888052815b0ee405686f10386126a056c87116e214a41dd83b9053a09f4a3d851880d7103c00082d3077e103c0e4840f04820eec1dc800104fa0b4c16d86e3061a51f4185806a813f122c45a4095804626fa024c25505220a4c02440899f763df43ce8fb0810b0adc134808503e62212000c0010055011e04f8fb48003000402391b7053a0eec04a841500263f548db836706de0bd42b592e701120dd43688404812b000402391b7039209f2023c0590001002e8cf82f48003004c00582ed008e09dc00095311266383c00c8efd0c92199ca844071870a0ebc16f846d00c6035a023c01300160bb402395312a0a1d7470781371df9011e0098047053a0d340389237288607d423280de808f002c009827d01160bb411d80470d1200c49518877012a02a67d68ebf09c23ef2023c00b002609f401f808b05da0d6c05682f9084e02a400f8046815302a47d68fbd0ae63e2a005c013001609dc000953120c2006477e9509013b25ac3a64095885a0f2c16f4047885a0d74765400b808e002c75f40478026027417a827d008e08ec057830902022f7c9518094815f5424a8d8019291e1d72023c01305ea0a741a9834d00f60954057400b80260bd47668ecb1d8e3ad47678eb90d161b542dc85db0a5e163442d886110c61fdc21087730fa23b14005827f04760eb41a680470735002e2dc807b04ca098c845829d001637a400440af926e006477e801f015e3dcc7988233165502be129868b16ed01e611d80e700f102b6a91823a814f093411d40a3a3b60682050c383076d027e2be8ebe812f0d141a38114812b0a74176933d092e4f8c966922d24da025424681f321f255aa044c6fd057a4b9a041c31900360ce203cc00900e70e1416f846d01ad01ae03a837506e607c40d481fd051e0acc1ef405380ea06fc1b38975082a4f6c06d405180ea016400983670806023c18c82db108e0a02027c02301b9012e07e819b08de0fe2022c323001208ec1be8347068a0cb438894f3047e2ca2012c0250476008c00b811b08de01141188051009618b47dd862d0b1200aca988f07199a113c6a18e608097008c11d802b00f60094237804500a208cc025804f082a3ee4428801280a30d4c1a68440809f023c1458441069a004ca9f8315114e0b74544404b80e60d440d24045808a046c27d804b005604fc03d802508de00a4191823b0c0e1cb4011825f050e1e9c3d58797105a096c295805f098e013c066802d080e0a2c1f28182809f017c012823b0046005c7dc840f00e60d4c01890dd020601e2025c13f00f6009423780290c0e1cb400b85890c5a011412f82870f5620b429584c71eea48dc12183ab080a13040ba4045802e09f2014c089004b008c11d804504ce) (ReplayFast.packedGroup 5 0x4e01c800701b6014400380030072021c01580e30b120c8c02f825d0f2a1eec0098109013602ec014879b0ed6036c2018a81093637ec1da80fb08720d8c3888467009e0a2c119928e8027000c00380390176009406d4007800600e40478003077202ec0df8de5000e004c00a8277007e022c06c810b01ae02e40818a8f1c76323400f844b05c6219403d8260802b000c00a80250175005600380130072000c05d81bf01fa09f40c68e3b114e00ac4eb8035018e019419e4013837e00e400180070112005413b8013087602dc045803f0176029c0158087003e047c014802300ca4e2c12c83ed2b5a128c02782331ee1008e01180651d8e3b3476783cd1d7d008e18a806d009d004e01c80030176029c01580870025005600180390176029c0158087004a004e00982330046343a009ceb700fe3dba003c007000600e416d8319061e0ee41dd80bb13ae0c2c186801304ee127c00f8115004e4c9c79680c50029009e24b810d013d005624d94bd0235004e01c81bf04fa0104042810101e20f9c1ba80e503e1001e01c80030176021c18c830f0772004c02e895101e6458c06180cb010e001c24d800b032a139c384810c8027038c00980151e5a02dc99e8dfb08263a7200ac01304ee00e400180e3010e0c640df829f05a2244c7038820802700e400180bb002606fc13e8041014e038c04384971bf6499c87b9056802706fc00180390176029c01580870016381c05580350132011c1198d4302c2344403286d51d9d000e02c8039037e000c1f580130116019c0a7818d00d2005434e81351d5a051422e401580261b8400140138072000c009869d002a009c016803f022e3ab2016c027002a00e400983270d1200241f58003064606fc13e802f020e06340498ebf1f763ef47d68f6905c23be47c58061056a4ebc11280430fba19247d986ad0fc61f4c923822921561b4c218808109bd009e00a80390026166c00181bf029e1c5401f8010802b00e400983270d1200241f5800301120054013827701aa0c4c03980a8804f004c0158039064e1a241f581bf04fa01241f782f10c82009c21680f4804f3afc4578fbc802b01ac74b401387820fac00a800306b6004c04481bf011a0154060802704ee007c03c80b31d7e3eb41978033006d009e001803907d600541ad8013037e09f4034808906b64f5400481290b12015408f832f08ba018c278905700e200d475f8f5d07f9005601c800906461624118800f28c200ac0508eaf04ad000e01c83eb00060b6c1e0869f00a5000e00a80390006038c1f5895106b60c640568139061a009c0df849b232a235c086806904f9000e01c80450d3e))) (q (ReplayFast.packedGroup 4 0x56c365400b8122000400182b1006203340038059001206ac1c980470751001e0488001000603341f58339056200c4003800b011609f4049806900920ad436580a30075002e048800100060ac403580cd07d6002c048800100060ac401880cd00b20fac19c827d0126012415a86cb02b6012400180d0801709dc08740078122000400182b100d603341f5800b0092043a001c0390006006c007800700de02ec025836701b601dc01e82fb009a02fc20b8056800f0054003800300720074041800f003606fc05d906b1be60fd407f802b0232074c70383c308160b1c13e931101dd001e015800f0176001c00180150072006c0df840701c2093c4b680570d1e0fa414b831d023d001e00181bf000d003e001800f00de00e400d840307d602bc091400f801e004c00a400f801e00e4001801b037e001c004802b014a21cc0e0834509ca0d1c0749158801f005401c8003003606fc007800900560fac09e8113055e3454003887301d2025a003cf9b213a001a00ac00300ed004e0018039027a006c0df80090032020c1f58fa91f323e6c0588393213a01247e190b2800f3e647d48fab0daa0272001c0390006023c01c80070006036c02f83230b1206fc0098129017603ac01580df04ba021c3cd80290efa1dac1da817302a6013c1b1809b0049) (q (ReplayFast.packedGroup 2 0x34158802b019e02f47d34005800202d400180310356002401580750002005c00380cf1f523e6436a83950722093c0028478800f000c006846f096d0006048800100060ac434e80cd000e3ab4005800f011600fc08b962f0021003e048800100060ac401880cd000e01641f5833904fa024c0248021056a) (ReplayFast.packedGroup 0 0x2b000601d4000800505625454003844d00fa02ecb23805a800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36714 : (runProg 6 (evenMask 217) (s36714,get4 s36714 0) p36714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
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
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h18 h36 h38 h40 h48 h76 h82 h84 h86 h88 h94 h98 h104 h106 h108 h112 h122
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36714 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3697,(R Z7345 u94 94),(R u1 Z4 1)⟩,⟨(R u79 Z755 79),(R Z4740 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,(R Z5224 u84 84),Z1817,Z1817⟩,⟨Z2800,(R (R Z6186 u18 18) u82 82),Z2800,Z2800⟩⟩,⟨⟨(R u1 Z201 1),Z3881,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1141,Z4838,Z1141,Z1141⟩,⟨(R u106 Z2113 106),(R Z5468 u36 36),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3061 127),(R (R Z6552 u98 98) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4166,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1362,(R (R Z4957 u38 38) u76 76),Z1362,Z1362⟩,⟨Z2358,(R Z5612 u36 36),Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R (R Z6911 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4502,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1497 u94 94),(R Z5062 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2634 113),(R (R Z5755 u36 36) u38 38),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3451,(R (R Z7194 u18 18) u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3745,(R (R Z7633 u94 94) u98 98),(R u65 Z28 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z4760,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1906,(R Z5255 u84 84),Z1906,Z1906⟩,⟨Z2855,(R (R Z6220 u18 18) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R Z268 u22 22),Z4002,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4863 u36 36),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2192,Z5518,Z2192,Z2192⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z6676 u108 108),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4230 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,(R (R Z4981 u36 36) u76 76),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5654 u38 38),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3266 63),(R Z6981 u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z676,Z4548,Z676,Z676⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5106 u38 38),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2687,(R Z5786 u36 36),Z2687,Z2687⟩,⟨Z3522,(R (R Z7232 u18 18) u82 82),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3811,(R Z7687 u122 122),(R (R Z87 u82 82) u98 98)⟩,⟨Z961,(R Z4782 u84 84),Z961,Z961⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5275 u36 36) u84 84),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2912,(R Z6292 u122 122),Z2912,Z2912⟩⟩,⟨⟨Z288,(R Z4064 u76 76),Z288,Z288⟩,⟨Z1271,Z4893,Z1271,Z1271⟩,⟨(R Z2240 u108 108),(R Z5545 u36 36),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3162 127),(R (R (R Z6754 u18 18) u82 82) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4350,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1409,(R Z5006 u76 76),Z1409,Z1409⟩,⟨(R u113 Z2528 113),Z5686,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3317,(R (R (R Z7052 u18 18) u82 82) u122 122),Z3317,Z3317⟩⟩,⟨⟨Z704,(R Z4600 u38 38),Z704,Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5138 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2727 113),(R Z5816 u38 38),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3577,(R (R (R Z7249 u18 18) u82 82) u98 98),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z147,Z3848,Z147,Z147⟩,⟨Z1037,Z4818,Z1037,Z1037⟩,⟨(R Z2025 u104 104),(R Z5302 u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2986 u42 42),(R Z6448 u122 122),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4111 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1300,(R Z4920 u76 76),Z1300,Z1300⟩,⟨Z2326,Z5578,Z2326,Z2326⟩,⟨Z3201,Z6825,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z556 79),Z4426,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1452,(R (R Z5028 u38 38) u76 76),Z1452,Z1452⟩,⟨(R u49 Z2544 49),(R Z5720 u38 38),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3380,Z7168,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z732 15),Z4692,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1788 u36 36),(R Z5162 u38 38),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6080,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3620,(R (R (R Z7284 u18 18) u82 82) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3706,(R Z7423 u94 94),(R u1 Z8 1)⟩,⟨(R u15 Z760 15),(R Z4745 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5234 u84 84),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u63 Z2821 63),(R (R (R Z6192 u18 18) u82 82) u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3885,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1153 u24 24),Z4848,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2121,(R Z5475 u38 38),Z2121,Z2121⟩,⟨Z3071,Z6580,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),Z4182,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1369,(R Z4964 u76 76),Z1369,Z1369⟩,⟨(R u106 Z2380 106),(R Z5617 u38 38),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3253 127),(R (R (R Z6916 u18 18) u82 82) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4516 u36 36),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1504,(R Z5067 u84 84),Z1504,Z1504⟩,⟨Z2647,(R (R Z5760 u36 36) u38 38),Z2647,Z2647⟩,⟨Z3460,(R (R Z7215 u18 18) u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R Z7641 u94 94),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4767,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1913,(R (R Z5259 u38 38) u84 84),Z1913,Z1913⟩,⟨(R u40 Z2865 40),(R (R Z6226 u18 18) u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4014 u38 38),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4868 u38 38),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2210 u47 47),(R Z5523 u38 38),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3122 u108 108),(R (R Z6688 u108 108) u122 122),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z459,(R Z4243 u84 84),Z459,Z459⟩,⟨Z1397,(R Z4989 u76 76),Z1397,Z1397⟩,⟨(R u48 (R u40 Z2471 40) 48),Z5661,(R u48 (R u40 Z2471 40) 48),(R u48 (R u40 Z2471 40) 48)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6992 u98 98),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z682,(R Z4558 u36 36),Z682,Z682⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5114,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2696 u84 84),(R Z5791 u38 38),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3540,(R (R Z7236 u18 18) u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3817,(R Z7699 u94 94),(R u1 Z104 1)⟩,⟨(R Z966 u84 84),(R Z4803 u36 36),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z5280 u38 38) u84 84),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u49 Z2921 49),(R Z6308 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u86 Z292 86),(R Z4074 u76 76),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1282,Z4902,Z1282,Z1282⟩,⟨Z2252,(R Z5550 u36 36),Z2252,Z2252⟩,⟨(R u127 Z3166 127),(R (R Z6760 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4366,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1413,(R (R (R Z5012 u36 36) u38 38) u76 76),Z1413,Z1413⟩,⟨(R u113 Z2532 113),Z5705,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3322,(R Z7072 u98 98),Z3322,Z3322⟩⟩,⟨⟨Z712,(R Z4616 u38 38),Z712,Z712⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5145,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2738 113),Z5860,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3591,(R (R (R Z7255 u18 18) u82 82) u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3860,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u86 Z1051 86),Z4824,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5311 u84 84),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R Z2991 u42 42),Z6482,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z349,(R Z4118 u76 76),Z349,Z349⟩,⟨(R Z1309 u18 18),(R (R Z4925 u76 76) u84 84),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2330,Z5586,Z2330,Z2330⟩,⟨(R (R Z3225 u94 94) u122 122),(R (R Z6843 u98 98) u108 108),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨Z569,Z4458,Z569,Z569⟩,⟨Z1464,(R Z5044 u76 76),Z1464,Z1464⟩,⟨(R u113 Z2568 113),Z5726,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3395,(R (R (R Z7177 u18 18) u82 82) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z742 79),Z4722,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1798,Z5169,Z1798,Z1798⟩,⟨Z2787,Z6112,Z2787,Z2787⟩,⟨Z3637,(R (R (R Z7289 u18 18) u82 82) u122 122),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,Z7432,(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R Z4750 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1871,(R Z5239 u84 84),Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R (R Z6200 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3939 u38 38),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1161 88),Z4853,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),Z5485,(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u108 108) u122 122)⟩,⟨Z3091,Z6608,Z3091,Z3091⟩⟩,⟨⟨(R u1 Z426 1),(R Z4202 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1376,(R (R Z4969 u36 36) u76 76),Z1376,Z1376⟩,⟨Z2384,(R Z5624 u38 38),Z2384,Z2384⟩,⟨(R u127 Z3257 127),Z6934,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4524,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1512,(R Z5072 u84 84),Z1512,Z1512⟩,⟨Z2665,(R Z5766 u36 36),Z2665,Z2665⟩,⟨Z3467,(R (R (R Z7222 u18 18) u82 82) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3764,(R Z7650 u98 98),(R u1 Z37 1)⟩,⟨Z917,(R Z4772 u84 84),Z917,Z917⟩,⟨Z1920,(R Z5265 u84 84),Z1920,Z1920⟩,⟨(R Z2881 u24 24),Z6236,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z277,Z4030,Z277,Z277⟩,⟨Z1236,(R Z4874 u38 38),Z1236,Z1236⟩,⟨(R Z2215 u47 47),(R Z5532 u36 36),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u63 Z3126 63),(R (R Z6714 u18 18) u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z471,Z4318,Z471,Z471⟩,⟨Z1401,(R (R Z4993 u38 38) u76 76),Z1401,Z1401⟩,⟨(R u49 Z2514 49),(R Z5666 u36 36),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7040 u18 18) u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z691,(R Z4577 u36 36),Z691,Z691⟩,⟨(R Z1628 u24 24),Z5124,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2700,(R Z5802 u38 38),Z2700,Z2700⟩,⟨Z3557,(R (R (R Z7240 u18 18) u82 82) u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3828,(R (R Z7707 u94 94) u108 108),(R u65 Z118 65)⟩,⟨Z979,Z4808,Z979,Z979⟩,⟨(R u40 Z1981 40),(R Z5286 u84 84),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u113 Z2953 113),Z6336,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4086 u38 38) u76 76),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1287,(R Z4909 u76 76),Z1287,Z1287⟩,⟨Z2300,(R Z5556 u38 38),Z2300,Z2300⟩,⟨Z3188,Z6764,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z517 15),(R Z4384 u36 36),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1427,(R (R Z5018 u36 36) u76 76),Z1427,Z1427⟩,⟨(R u113 Z2536 113),(R Z5709 u36 36),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3326,(R Z7108 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R Z720 u94 94),Z4644,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5149 u36 36),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2745 113),Z5872,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3604,(R (R (R Z7260 u18 18) u82 82) u108 108),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3866,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u86 Z1058 86),(R Z4828 u36 36),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5433 u36 36),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u63 Z3036 63),(R Z6497 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u40 Z360 40),Z4134,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z4929 u76 76) u84 84),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2342,(R Z5599 u38 38),Z2342,Z2342⟩,⟨(R (R Z3229 u94 94) u122 122),(R (R Z6901 u18 18) u82 82),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨Z581,Z4470,Z581,Z581⟩,⟨Z1471,(R Z5050 u76 76),Z1471,Z1471⟩,⟨(R u49 Z2598 49),Z5740,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,(R (R Z7184 u18 18) u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z746 79),Z4731,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1808,Z5190,Z1808,Z1808⟩,⟨(R u86 Z2792 86),Z6148,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3644,Z7294,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,(R Z7568 u98 98),(R u65 Z24 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4756,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1899,(R Z5247 u84 84),Z1899,Z1899⟩,⟨(R u127 Z2847 127),(R (R Z6212 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z244,(R Z3982 u84 84),Z244,Z244⟩,⟨Z1168,Z4858,Z1168,Z1168⟩,⟨(R (R u106 (R Z2187 u98 98) 106) u122 122),Z5507,(R (R u106 (R Z2187 u98 98) 106) u122 122),(R (R u106 (R Z2187 u98 98) 106) u122 122)⟩,⟨Z3096,Z6660,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z440 65),(R Z4211 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,(R Z4976 u76 76),Z1388,Z1388⟩,⟨Z2394,Z5650,Z2394,Z2394⟩,⟨(R u127 Z3261 127),(R Z6972 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4536,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1521 u22 22),Z5099,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2679,(R Z5777 u36 36),Z2679,Z2679⟩,⟨Z3512,(R (R (R Z7227 u18 18) u82 82) u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R Z7680 u108 108),(R u1 Z44 1)⟩,⟨Z925,(R Z4776 u84 84),Z925,Z925⟩,⟨Z1959,(R (R Z5269 u36 36) u84 84),Z1959,Z1959⟩,⟨(R u88 Z2898 88),Z6264,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z284,(R Z4050 u76 76),Z284,Z284⟩,⟨Z1264,Z4881,Z1264,Z1264⟩,⟨Z2235,Z5540,Z2235,Z2235⟩,⟨(R u127 Z3151 127),(R (R Z6749 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4330 u36 36),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1405,(R Z5001 u76 76),Z1405,Z1405⟩,⟨(R u49 Z2524 49),(R Z5674 u38 38),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),(R (R Z7044 u18 18) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z695,(R Z4586 u36 36),Z695,Z695⟩,⟨(R u88 Z1649 88),Z5130,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2707 49),(R Z5808 u38 38),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3566,(R (R (R Z7245 u18 18) u82 82) u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3832,(R (R (R Z7726 u94 94) u108 108) u122 122),(R u65 Z129 65)⟩,⟨(R (R Z993 u18 18) u24 24),Z4813,(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨Z2015,(R Z5291 u84 84),Z2015,Z2015⟩,⟨(R Z2961 u122 122),Z6416,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4100 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1292,(R Z4913 u76 76),Z1292,Z1292⟩,⟨(R Z2316 u47 47),Z5564,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3197,Z6815,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z531 15),Z4414,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5023 u38 38) u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2540 113),(R Z5715 u36 36),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,(R (R Z7118 u94 94) u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z726 15),Z4684,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,(R Z5156 u36 36),Z1765,Z1765⟩,⟨Z2764,(R (R Z6034 u18 18) u82 82),Z2764,Z2764⟩,⟨Z3616,(R (R (R Z7271 u18 18) u82 82) u122 122),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z194,Z3875,Z194,Z194⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4833,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2107 u42 42),(R Z5454 u36 36),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3050 127),(R (R Z6532 u94 94) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4148,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1341,(R (R Z4935 u76 76) u84 84),Z1341,Z1341⟩,⟨Z2347,Z5607,Z2347,Z2347⟩,⟨(R u63 Z3238 63),(R (R (R Z6906 u18 18) u82 82) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z589,(R Z4478 u38 38),Z589,Z589⟩,⟨Z1493,(R Z5058 u84 84),Z1493,Z1493⟩,⟨(R u113 Z2623 113),Z5750,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3434,(R (R Z7189 u18 18) u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z750 79),(R Z4736 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1812,(R (R Z5213 u38 38) u84 84),Z1812,Z1812⟩,⟨Z2796,(R (R Z6174 u18 18) u82 82),Z2796,Z2796⟩,⟨Z3665,Z7330,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3701,(R (R Z7348 u94 94) u108 108),(R u1 Z5 1)⟩,⟨(R u79 Z757 79),(R (R Z4741 u36 36) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1854,(R (R Z5225 u36 36) u84 84),Z1854,Z1854⟩,⟨Z2806,(R (R Z6188 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z206 1),Z3882,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1142,(R Z4839 u36 36),Z1142,Z1142⟩,⟨(R u106 Z2115 106),(R Z5470 u36 36),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3062 127),(R Z6556 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,Z4168,Z406,Z406⟩,⟨Z1363,(R Z4958 u76 76),Z1363,Z1363⟩,⟨(R u48 Z2364 48),(R Z5614 u36 36),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3250 127),(R (R (R Z6912 u18 18) u82 82) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4506,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1499,(R (R Z5063 u36 36) u84 84),Z1499,Z1499⟩,⟨(R u113 Z2635 113),(R (R Z5756 u36 36) u38 38),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3452,(R (R (R Z7197 u18 18) u82 82) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,(R (R Z7638 u94 94) u108 108),(R u65 Z29 65)⟩,⟨Z811,Z4762,Z811,Z811⟩,⟨Z1907,(R Z5256 u84 84),Z1907,Z1907⟩,⟨Z2859,(R (R Z6222 u18 18) u82 82),Z2859,Z2859⟩⟩,⟨⟨(R Z269 u38 38),Z4006,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u88 Z1216 88),(R Z4865 u36 36),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2193,Z5519,Z2193,Z2193⟩,⟨(R Z3119 u122 122),(R Z6678 u108 108),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4234 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,(R (R Z4982 u38 38) u76 76),Z1394,Z1394⟩,⟨(R u48 (R u40 Z2465 40) 48),Z5655,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z6982 u94 94) u98 98),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z677,Z4550,Z677,Z677⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5110,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2690,(R Z5787 u36 36),Z2690,Z2690⟩,⟨Z3524,(R (R (R Z7233 u18 18) u82 82) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,(R (R Z7688 u94 94) u98 98),(R u1 Z91 1)⟩,⟨Z962,(R Z4783 u84 84),Z962,Z962⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5276 u36 36) u84 84),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u49 Z2914 49),Z6300,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u86 Z289 86),(R Z4066 u76 76),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1273,Z4895,Z1273,Z1273⟩,⟨Z2241,(R Z5546 u36 36),Z2241,Z2241⟩,⟨(R u127 Z3163 127),(R (R Z6756 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z502,Z4358,Z502,Z502⟩,⟨Z1410,(R Z5009 u76 76),Z1410,Z1410⟩,⟨(R u113 Z2529 113),Z5697,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3318,(R Z7058 u98 98),Z3318,Z3318⟩⟩,⟨⟨Z706,(R Z4602 u38 38),Z706,Z706⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5139 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2731 113),Z5825,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3578,(R (R (R Z7251 u18 18) u82 82) u98 98),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z153,Z3849,Z153,Z153⟩,⟨(R Z1045 u22 22),Z4820,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2027 u104 104),(R Z5304 u84 84),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2988 u42 42),(R Z6450 u94 94),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4112 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1301,(R (R Z4922 u76 76) u84 84),Z1301,Z1301⟩,⟨Z2327,Z5579,Z2327,Z2327⟩,⟨Z3211,(R (R Z6829 u94 94) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z557 79),Z4428,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1454,(R Z5033 u76 76),Z1454,Z1454⟩,⟨(R u49 Z2546 49),(R Z5722 u38 38),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,(R (R Z7173 u18 18) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z735 15),Z4698,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1789 u36 36),(R Z5163 u38 38),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6102 u18 18) u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3632,(R (R (R Z7285 u18 18) u82 82) u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R Z7424 u98 98),(R u1 Z12 1)⟩,⟨(R u15 Z761 15),(R Z4746 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5236 u84 84),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u63 Z2824 63),(R (R (R Z6194 u18 18) u82 82) u98 98),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3886,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1154 u24 24),(R Z4849 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2125,(R Z5478 u38 38),Z2125,Z2125⟩,⟨Z3085,(R Z6584 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z420 1),Z4184,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1370,(R Z4965 u76 76),Z1370,Z1370⟩,⟨(R u106 Z2381 106),(R Z5619 u38 38),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3254 127),Z6920,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4518 u38 38),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1506,(R Z5068 u84 84),Z1506,Z1506⟩,⟨Z2652,(R Z5762 u36 36),Z2652,Z2652⟩,⟨Z3462,(R (R (R Z7216 u18 18) u82 82) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R (R Z7642 u94 94) u122 122),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4769 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1917,(R Z5260 u84 84),Z1917,Z1917⟩,⟨Z2870,(R (R Z6228 u18 18) u82 82),Z2870,Z2870⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4018,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u88 Z1228 88),(R Z4870 u38 38),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2211 u47 47),Z5529,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z6700 u122 122),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z460,(R Z4246 u84 84),Z460,Z460⟩,⟨Z1398,(R Z4990 u76 76),Z1398,Z1398⟩,⟨(R u48 (R Z2477 u47 47) 48),Z5662,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 Z3271 63),(R Z6993 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z688,(R Z4560 u36 36),Z688,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5116,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2697 u84 84),(R Z5793 u38 38),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3542,(R (R (R Z7237 u18 18) u82 82) u122 122),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3823,(R Z7701 u94 94),(R u65 Z115 65)⟩,⟨(R Z967 u84 84),(R Z4804 u38 38),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,(R (R Z5282 u38 38) u84 84),Z1977,Z1977⟩,⟨(R u49 Z2929 49),(R Z6312 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4078 u76 76),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1283,(R (R Z4904 u76 76) u84 84),Z1283,Z1283⟩,⟨(R u48 Z2261 48),(R Z5551 u38 38),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3175,(R (R Z6761 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R Z506 u76 76),Z4370,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1414,(R (R Z5013 u36 36) u76 76),Z1414,Z1414⟩,⟨(R u113 Z2533 113),Z5706,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3323,Z7095,Z3323,Z3323⟩⟩,⟨⟨Z715,(R Z4618 u38 38),Z715,Z715⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5146,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2739 113),Z5861,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3595,(R (R (R (R Z7256 u18 18) u82 82) u98 98) u122 122),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z174,Z3861,Z174,Z174⟩,⟨(R u86 Z1052 86),Z4825,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5312 u84 84),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z3018,(R Z6490 u122 122),Z3018,Z3018⟩⟩,⟨⟨Z353,(R Z4120 u76 76),Z353,Z353⟩,⟨(R Z1314 u18 18),(R (R Z4926 u76 76) u84 84),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2338,Z5587,Z2338,Z2338⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z6858 u108 108),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨Z575,Z4462,Z575,Z575⟩,⟨Z1465,(R Z5046 u76 76),Z1465,Z1465⟩,⟨(R (R (R Z2593 u82 82) u98 98) u122 122),Z5729,(R (R (R Z2593 u82 82) u98 98) u122 122),(R (R (R Z2593 u82 82) u98 98) u122 122)⟩,⟨Z3397,(R (R (R Z7178 u18 18) u82 82) u98 98),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z743 79),Z4724,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1799,Z5171,Z1799,Z1799⟩,⟨(R u86 Z2788 86),Z6120,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3639,(R (R Z7290 u18 18) u82 82),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R Z7436 u94 94),(R u65 Z21 65)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z4751 u84 84),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1893 u38 38),(R Z5244 u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2840 127),(R (R Z6202 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3974 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1162 88),Z4854,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z5496,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z3092,Z6624,Z3092,Z3092⟩⟩,⟨⟨Z429,(R Z4206 u84 84),Z429,Z429⟩,⟨Z1377,(R (R Z4970 u38 38) u76 76),Z1377,Z1377⟩,⟨(R u106 Z2391 106),Z5629,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3258 127),(R Z6936 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4530,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1513,(R Z5092 u36 36),Z1513,Z1513⟩,⟨(R Z2668 u36 36),(R Z5767 u36 36),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3500,(R (R Z7223 u18 18) u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R (R Z7651 u98 98) u122 122),(R u1 Z39 1)⟩,⟨Z922,(R Z4773 u84 84),Z922,Z922⟩,⟨Z1922,(R Z5266 u84 84),Z1922,Z1922⟩,⟨Z2886,Z6244,Z2886,Z2886⟩⟩,⟨⟨(R u86 Z281 86),Z4038,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1259,(R Z4875 u38 38),Z1259,Z1259⟩,⟨Z2229,(R Z5533 u38 38),Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R Z6726 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z476,Z4322,Z476,Z476⟩,⟨Z1402,(R Z4994 u76 76),Z1402,Z1402⟩,⟨(R u49 Z2515 49),(R Z5669 u36 36),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),(R (R Z7041 u18 18) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z692,(R Z4578 u36 36),Z692,Z692⟩,⟨Z1629,Z5127,Z1629,Z1629⟩,⟨(R u49 Z2701 49),(R Z5804 u38 38),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3559,(R (R (R Z7242 u18 18) u82 82) u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R Z7708 u94 94),(R u65 Z126 65)⟩,⟨Z980,Z4810,Z980,Z980⟩,⟨(R u40 Z1983 40),(R Z5287 u84 84),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2955 113),(R Z6348 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4088 u38 38) u76 76),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1288,(R Z4910 u76 76),Z1288,Z1288⟩,⟨Z2301,(R Z5557 u38 38),Z2301,Z2301⟩,⟨Z3194,Z6767,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z518 15),(R Z4386 u38 38),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1433,(R (R Z5019 u36 36) u76 76),Z1433,Z1433⟩,⟨(R u113 Z2537 113),(R Z5711 u36 36),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3327,Z7115,Z3327,Z3327⟩⟩,⟨⟨(R Z721 u94 94),Z4646,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5151 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2750,(R (R Z5886 u18 18) u82 82),Z2750,Z2750⟩,⟨Z3613,(R (R (R Z7264 u18 18) u82 82) u122 122),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3868,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u86 Z1059 86),(R Z4829 u38 38),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2083,Z5440,Z2083,Z2083⟩,⟨(R u63 Z3037 63),(R Z6500 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u40 Z366 40),Z4138,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R (R Z1338 u82 82) u122 122),(R (R Z4931 u76 76) u84 84),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨Z2343,Z5600,Z2343,Z2343⟩,⟨(R u63 Z3233 63),(R (R Z6902 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z586,Z4472,Z586,Z586⟩,⟨Z1490,(R Z5054 u76 76),Z1490,Z1490⟩,⟨(R u49 Z2610 49),Z5741,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3418,(R (R Z7185 u18 18) u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z747 79),Z4732,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1809,Z5191,Z1809,Z1809⟩,⟨Z2793,(R Z6168 u122 122),Z2793,Z2793⟩,⟨Z3647,Z7295,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R Z7577 u122 122),(R u65 Z25 65)⟩,⟨(R u79 Z786 79),Z4757,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1900,(R (R Z5248 u36 36) u84 84),Z1900,Z1900⟩,⟨(R u127 Z2849 127),(R (R (R Z6214 u18 18) u82 82) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z247,Z3990,Z247,Z247⟩,⟨Z1181,(R (R Z4859 u36 36) u38 38),Z1181,Z1181⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),Z5510,(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u108 108) u122 122)⟩,⟨Z3097,Z6668,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4216 u36 36) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1389,(R Z4977 u76 76),Z1389,Z1389⟩,⟨(R Z2398 u112 112),Z5651,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3263 127),(R Z6977 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4542,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1522 u22 22),Z5103,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2681,(R Z5778 u36 36),Z2681,Z2681⟩,⟨Z3514,(R (R (R Z7228 u18 18) u82 82) u98 98),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,Z7683,(R u65 Z62 65)⟩,⟨Z926,(R Z4778 u84 84),Z926,Z926⟩,⟨Z1960,(R (R Z5271 u36 36) u84 84),Z1960,Z1960⟩,⟨(R u88 Z2900 88),Z6272,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4052 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1265,Z4882,Z1265,Z1265⟩,⟨(R Z2236 u108 108),Z5541,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3152 127),(R (R Z6751 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4334 u38 38),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1406,(R (R Z5002 u36 36) u76 76),Z1406,Z1406⟩,⟨(R u113 Z2525 113),(R Z5677 u38 38),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z696,(R Z4590 u38 38),Z696,Z696⟩,⟨(R u88 Z1650 88),Z5135,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2712 49),(R Z5810 u38 38),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3572,(R (R (R Z7246 u18 18) u82 82) u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3842,(R (R Z7731 u94 94) u122 122),(R u65 Z130 65)⟩,⟨(R Z995 u24 24),Z4815,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2019,(R Z5298 u84 84),Z2019,Z2019⟩,⟨Z2972,Z6420,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z331 79),(R Z4104 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1294,(R Z4916 u76 76),Z1294,Z1294⟩,⟨(R Z2317 u47 47),Z5574,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3198,(R Z6818 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z550 79),Z4416,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5024 u38 38) u76 76),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2541,(R Z5716 u36 36),Z2541,Z2541⟩,⟨Z3359,(R (R Z7127 u94 94) u122 122),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z727 15),Z4686,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1782,(R Z5157 u38 38),Z1782,Z1782⟩,⟨(R Z2775 u22 22),(R (R Z6036 u18 18) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3617,(R (R (R Z7278 u18 18) u82 82) u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3878,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4835,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2108 u42 42),(R Z5455 u38 38),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3051 127),(R Z6536 u98 98),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4150 u36 36),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1343,(R (R Z4936 u76 76) u84 84),Z1343,Z1343⟩,⟨Z2348,(R (R Z5608 u36 36) u38 38),Z2348,Z2348⟩,⟨(R u63 Z3241 63),(R (R (R Z6907 u18 18) u82 82) u98 98),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z590,Z4482,Z590,Z590⟩,⟨(R Z1494 u94 94),(R Z5059 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2624 113),Z5751,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3436,(R (R Z7190 u18 18) u82 82),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z751 79),(R Z4737 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1813,(R Z5219 u84 84),Z1813,Z1813⟩,⟨(R u86 Z2797 86),(R (R Z6176 u18 18) u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3668,(R Z7332 u94 94),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3703,(R Z7349 u94 94),(R u1 Z6 1)⟩,⟨Z758,(R (R Z4742 u38 38) u76 76),Z758,Z758⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z5226 u38 38) u84 84),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u63 Z2814 63),(R (R (R Z6189 u18 18) u82 82) u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3883,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1150 u24 24),(R Z4840 u38 38),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u106 Z2116 106),(R Z5472 u36 36),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3063 127),(R Z6564 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4170,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1364,(R Z4960 u76 76),Z1364,Z1364⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z5615 u36 36),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3251 127),(R (R Z6914 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4510,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1501,(R (R Z5064 u38 38) u84 84),Z1501,Z1501⟩,⟨(R u113 Z2636 113),(R (R Z5758 u36 36) u38 38),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,(R (R Z7199 u18 18) u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R Z7639 u94 94),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4763,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,(R Z5257 u84 84),Z1911,Z1911⟩,⟨Z2860,(R (R Z6224 u18 18) u82 82),Z2860,Z2860⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4008,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4866 u36 36),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2198,Z5521,Z2198,Z2198⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z6684 u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4241 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,(R Z4983 u76 76),Z1395,Z1395⟩,⟨(R u48 (R u40 Z2468 40) 48),Z5658,(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨(R u63 Z3268 63),(R (R Z6987 u94 94) u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z678,Z4552,Z678,Z678⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5112,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2694,(R Z5788 u36 36),Z2694,Z2694⟩,⟨Z3536,(R (R Z7234 u18 18) u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3814,(R (R Z7691 u94 94) u98 98),(R u1 Z92 1)⟩,⟨(R Z964 u84 84),Z4799,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1974 u104 104),(R (R Z5277 u38 38) u84 84),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2917 49),Z6301,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4070 u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1274,Z4897,Z1274,Z1274⟩,⟨(R u48 Z2248 48),(R Z5548 u36 36),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3164 127),(R (R Z6758 u18 18) u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4362,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1411,(R Z5010 u76 76),Z1411,Z1411⟩,⟨(R u113 Z2530 113),Z5699,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,(R Z7063 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z708,(R Z4610 u38 38),Z708,Z708⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5140,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2732 113),Z5835,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3579,(R (R (R (R Z7252 u18 18) u82 82) u98 98) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z158,Z3854,Z158,Z158⟩,⟨(R Z1046 u22 22),Z4821,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2028 u104 104),(R Z5305 u84 84),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2989 u42 42),Z6462,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4114 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1304,(R (R Z4923 u76 76) u84 84),Z1304,Z1304⟩,⟨Z2328,Z5584,Z2328,Z2328⟩,⟨Z3217,(R (R Z6834 u94 94) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R Z562 u76 76),(R Z4434 u38 38),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1455,(R Z5034 u76 76),Z1455,Z1455⟩,⟨(R u49 Z2547 49),(R Z5723 u38 38),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3393,(R (R Z7175 u18 18) u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z738 15),Z4704,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1796,(R Z5164 u38 38),Z1796,Z1796⟩,⟨Z2781,(R (R Z6104 u18 18) u82 82),Z2781,Z2781⟩,⟨Z3633,(R (R (R (R Z7286 u18 18) u82 82) u108 108) u122 122),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,Z7426,(R u1 Z18 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4748 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5237 u36 36) u84 84),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u63 Z2826 63),(R (R (R Z6196 u18 18) u82 82) u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3927,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1156 88),(R Z4850 u38 38),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2135,(R Z5480 u38 38),Z2135,Z2135⟩,⟨Z3086,Z6588,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z421 1),Z4186,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1371,(R Z4966 u76 76),Z1371,Z1371⟩,⟨Z2382,(R Z5622 u38 38),Z2382,Z2382⟩,⟨(R u127 Z3255 127),(R Z6922 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4520 u38 38),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1507,(R Z5070 u84 84),Z1507,Z1507⟩,⟨Z2654,(R Z5763 u36 36),Z2654,Z2654⟩,⟨Z3463,(R (R (R Z7217 u18 18) u82 82) u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3762,(R (R Z7647 u98 98) u108 108),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4770 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1918,(R Z5262 u84 84),Z1918,Z1918⟩,⟨(R u40 Z2871 40),(R (R (R Z6230 u18 18) u82 82) u122 122),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z275,Z4026,Z275,Z275⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4871 u38 38),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2212 u47 47),Z5530,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3124,(R Z6706 u122 122),Z3124,Z3124⟩⟩,⟨⟨Z462,(R Z4250 u84 84),Z462,Z462⟩,⟨Z1399,(R Z4991 u76 76),Z1399,Z1399⟩,⟨(R u49 Z2510 49),(R (R Z5663 u36 36) u38 38),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7027 u108 108),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z689,(R Z4568 u36 36),Z689,Z689⟩,⟨Z1606,(R Z5117 u36 36),Z1606,Z1606⟩,⟨(R Z2698 u84 84),(R Z5794 u38 38),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3543,(R (R (R (R Z7238 u18 18) u82 82) u94 94) u98 98),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3826,(R (R Z7704 u94 94) u122 122),(R u65 Z116 65)⟩,⟨Z969,Z4805,Z969,Z969⟩,⟨(R u40 Z1978 40),(R (R Z5283 u38 38) u84 84),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2932 49),Z6328,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z295,(R Z4080 u76 76),Z295,Z295⟩,⟨Z1285,(R Z4906 u76 76),Z1285,Z1285⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5553 u38 38),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3177,(R (R Z6762 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨Z512,Z4374,Z512,Z512⟩,⟨Z1421,(R (R Z5015 u36 36) u76 76),Z1421,Z1421⟩,⟨(R u113 Z2534 113),Z5707,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R Z7096 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R Z718 u94 94),Z4628,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5147,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2743 113),Z5862,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3596,(R (R Z7257 u18 18) u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z180,Z3863,Z180,Z180⟩,⟨(R u86 Z1053 86),Z4826,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u40 Z2040 40),(R Z5422 u38 38),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3024 63),(R (R Z6493 u94 94) u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z354,(R Z4122 u84 84),Z354,Z354⟩,⟨Z1317,(R (R (R Z4927 u36 36) u76 76) u84 84),Z1317,Z1317⟩,⟨Z2339,(R Z5589 u38 38),Z2339,Z2339⟩,⟨(R Z3227 u94 94),(R (R Z6877 u108 108) u122 122),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z576,Z4464,Z576,Z576⟩,⟨Z1469,(R Z5048 u76 76),Z1469,Z1469⟩,⟨(R u49 Z2596 49),Z5730,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3403,(R (R Z7180 u18 18) u82 82),Z3403,Z3403⟩⟩,⟨⟨(R u79 Z744 79),Z4726,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1800,Z5180,Z1800,Z1800⟩,⟨(R u86 Z2789 86),(R Z6132 u98 98),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3641,(R (R (R Z7291 u18 18) u82 82) u122 122),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R Z7440 u94 94),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),Z4753,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1894 u38 38),(R Z5245 u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2841 127),(R (R Z6204 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3976 u76 76),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1165 88),Z4856,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z5497,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨Z3094,(R Z6628 u122 122),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z434 65),(R Z4209 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1381,(R Z4971 u76 76),Z1381,Z1381⟩,⟨(R u106 Z2392 106),Z5630,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3259 127),Z6965,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4532,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1516,(R Z5093 u38 38),Z1516,Z1516⟩,⟨(R Z2670 u36 36),(R Z5774 u36 36),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3508,(R (R Z7224 u18 18) u82 82),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,(R Z7662 u108 108),(R u1 Z40 1)⟩,⟨Z923,(R (R Z4774 u36 36) u84 84),Z923,Z923⟩,⟨Z1923,(R Z5267 u84 84),Z1923,Z1923⟩,⟨(R u88 Z2889 88),(R Z6252 u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z282,Z4042,Z282,Z282⟩,⟨Z1260,Z4877,Z1260,Z1260⟩,⟨Z2230,Z5534,Z2230,Z2230⟩,⟨(R u63 Z3128 63),(R (R Z6731 u18 18) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z482 u42 42),Z4326,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1403,(R Z4999 u76 76),Z1403,Z1403⟩,⟨(R u49 Z2518 49),(R Z5671 u36 36),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3292 127),(R (R (R Z7042 u18 18) u82 82) u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z693,(R Z4579 u36 36),Z693,Z693⟩,⟨(R Z1630 u24 24),(R Z5128 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2705 49),(R Z5805 u38 38),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3560,(R (R (R (R Z7243 u18 18) u82 82) u94 94) u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3830,(R (R Z7724 u94 94) u108 108),(R u65 Z127 65)⟩,⟨Z990,Z4811,Z990,Z990⟩,⟨(R u40 Z1984 40),(R Z5289 u84 84),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2956 113),(R Z6408 u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4092 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1289,(R (R Z4911 u36 36) u76 76),Z1289,Z1289⟩,⟨Z2312,(R Z5558 u38 38),Z2312,Z2312⟩,⟨Z3195,Z6790,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z519 15),Z4400,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5020 u36 36) u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2538 113),(R Z5712 u36 36),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3352,Z7116,Z3352,Z3352⟩⟩,⟨⟨(R Z722 u94 94),Z4676,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5152 u36 36),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2753,(R (R Z5962 u18 18) u82 82),Z2753,Z2753⟩,⟨Z3614,(R (R Z7266 u18 18) u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3873,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1075,Z4830,Z1075,Z1075⟩,⟨Z2095,(R Z5444 u36 36),Z2095,Z2095⟩,⟨(R u127 Z3045 127),(R Z6512 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4142,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R Z4932 u76 76) u84 84),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2344,Z5605,Z2344,Z2344⟩,⟨(R u63 Z3234 63),(R (R Z6904 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z587,(R Z4474 u36 36),Z587,Z587⟩,⟨Z1491,(R Z5055 u76 76),Z1491,Z1491⟩,⟨(R u113 Z2621 113),Z5744,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3420,(R (R Z7186 u18 18) u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z748 79),(R Z4733 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1810,Z5192,Z1810,Z1810⟩,⟨(R u86 Z2794 86),(R (R Z6170 u18 18) u82 82),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3661,Z7299,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3739,(R Z7584 u94 94),(R u65 Z26 65)⟩,⟨(R u79 Z787 79),(R Z4758 u36 36),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1901,(R (R Z5249 u38 38) u84 84),Z1901,Z1901⟩,⟨(R u127 Z2850 127),(R (R (R Z6216 u18 18) u82 82) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z249,Z3994,Z249,Z249⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4860 u36 36),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2189,(R Z5511 u36 36),Z2189,Z2189⟩,⟨Z3106,(R Z6669 u122 122),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4218 u38 38) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R Z4979 u76 76),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5652,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3264,Z6979,Z3264,Z3264⟩⟩,⟨⟨Z669,Z4544,Z669,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5104,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2684,(R Z5780 u36 36),Z2684,Z2684⟩,⟨Z3517,(R (R Z7229 u18 18) u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R Z7684 u122 122),(R u65 Z63 65)⟩,⟨Z941,(R Z4779 u84 84),Z941,Z941⟩,⟨Z1970,(R (R Z5272 u36 36) u84 84),Z1970,Z1970⟩,⟨(R u88 Z2903 88),(R Z6276 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z286,(R (R Z4054 u76 76) u84 84),Z286,Z286⟩,⟨Z1267,Z4891,Z1267,Z1267⟩,⟨(R Z2237 u108 108),(R (R Z5542 u36 36) u38 38),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3153 127),(R (R Z6752 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z491,Z4338,Z491,Z491⟩,⟨Z1407,(R (R Z5003 u38 38) u76 76),Z1407,Z1407⟩,⟨(R u113 Z2526 113),(R Z5678 u38 38),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3299 127),(R (R Z7050 u18 18) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z697,(R Z4592 u38 38),Z697,Z697⟩,⟨(R Z1655 u94 94),Z5136,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2717 49),(R Z5814 u38 38),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3574,(R (R (R (R Z7247 u18 18) u82 82) u94 94) u122 122),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z139,Z3845,(R (R Z7761 u98 98) u108 108),Z139⟩,⟨(R (R Z996 u18 18) u24 24),(R Z4816 u36 36),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2022,(R Z5300 u84 84),Z2022,Z2022⟩,⟨Z2978,Z6428,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z335 79),(R Z4109 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1295,(R Z4918 u76 76),Z1295,Z1295⟩,⟨(R Z2318 u47 47),Z5575,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3199,(R Z6819 u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z551 79),Z4418,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5026 u38 38) u76 76),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u49 Z2542 49),(R Z5717 u38 38),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3372,(R Z7128 u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z729 15),Z4688,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1783,(R Z5159 u38 38),Z1783,Z1783⟩,⟨(R (R Z2776 u22 22) u38 38),Z6052,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3618,(R (R (R Z7282 u18 18) u82 82) u122 122),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3879,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4836,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u106 Z2110 106),Z5462,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3056 127),(R Z6540 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4154 u38 38),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1355,(R Z4955 u76 76),Z1355,Z1355⟩,⟨(R u48 Z2351 48),(R Z5609 u36 36),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z6908 u18 18) u82 82),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z591,Z4492,Z591,Z591⟩,⟨(R Z1495 u94 94),(R Z5060 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2632 113),Z5752,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3437,(R (R (R Z7191 u18 18) u82 82) u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z752 79),(R Z4738 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1814,(R Z5220 u84 84),Z1814,Z1814⟩,⟨(R u86 Z2798 86),(R (R Z6182 u18 18) u82 82),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3670,(R Z7333 u98 98),Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3704,(R Z7394 u122 122),(R u1 Z7 1)⟩,⟨(R u15 Z759 15),(R Z4743 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z5232 u84 84),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u63 Z2815 63),(R (R (R Z6190 u18 18) u82 82) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1151 u24 24),Z4846,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2119 106),(R Z5473 u38 38),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z3068,(R (R Z6568 u98 98) u122 122),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z414 1),Z4178,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1366,(R Z4963 u76 76),Z1366,Z1366⟩,⟨(R u106 Z2379 106),(R Z5616 u36 36),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3252 127),(R (R Z6915 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4514 u36 36),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1503,(R Z5065 u84 84),Z1503,Z1503⟩,⟨Z2645,(R (R Z5759 u36 36) u38 38),Z2645,Z2645⟩,⟨Z3458,(R (R (R Z7201 u18 18) u82 82) u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R Z7640 u94 94),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4765,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,(R (R Z5258 u36 36) u84 84),Z1912,Z1912⟩,⟨(R u40 Z2862 40),(R (R Z6225 u18 18) u82 82),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z4012 u36 36),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4867 u36 36),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2199,(R Z5522 u36 36),Z2199,Z2199⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z6686 u108 108) u122 122),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z455,(R Z4242 u84 84),Z455,Z455⟩,⟨Z1396,(R Z4988 u76 76),Z1396,Z1396⟩,⟨(R u48 (R u40 Z2469 40) 48),Z5660,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨(R u63 Z3269 63),(R Z6988 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z679,(R (R Z4554 u36 36) u38 38),Z679,Z679⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5113,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2695 u84 84),(R Z5790 u38 38),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3539,(R (R Z7235 u18 18) u82 82),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3816,(R Z7697 u94 94),(R u1 Z100 1)⟩,⟨(R Z965 u84 84),Z4800,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1975 u98 98),(R (R Z5279 u38 38) u84 84),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u49 Z2920 49),Z6302,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z291,(R Z4072 u76 76),Z291,Z291⟩,⟨Z1280,Z4901,Z1280,Z1280⟩,⟨(R u48 Z2249 48),(R Z5549 u36 36),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3165 127),(R (R (R Z6759 u18 18) u82 82) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4364,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1412,(R Z5011 u76 76),Z1412,Z1412⟩,⟨(R u113 Z2531 113),Z5700,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3321,Z7070,Z3321,Z3321⟩⟩,⟨⟨Z710,(R Z4614 u38 38),Z710,Z710⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5143,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2733 113),Z5836,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3589,(R (R (R Z7254 u18 18) u82 82) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3858,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1048 u22 22),Z4823,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2029,(R Z5310 u84 84),Z2029,Z2029⟩,⟨(R Z2990 u42 42),(R Z6474 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4116 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1307,(R (R Z4924 u76 76) u84 84),Z1307,Z1307⟩,⟨Z2329,Z5585,Z2329,Z2329⟩,⟨(R Z3224 u122 122),(R Z6835 u94 94),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z567,Z4450,Z567,Z567⟩,⟨Z1456,(R Z5035 u76 76),Z1456,Z1456⟩,⟨(R u49 Z2549 49),(R Z5724 u38 38),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3394,(R (R Z7176 u18 18) u82 82),Z3394,Z3394⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4706,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1797,Z5166,Z1797,Z1797⟩,⟨(R u86 Z2783 86),Z6108,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3635,(R (R Z7287 u18 18) u82 82),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,Z7431,(R u65 Z19 65)⟩,⟨(R u15 Z763 15),(R Z4749 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R Z5238 u38 38) u84 84),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u127 Z2834 127),(R (R Z6198 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3931,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1159 88),Z4851,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2169 106),Z5482,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3087,(R Z6600 u122 122),Z3087,Z3087⟩⟩,⟨⟨(R u1 Z424 1),(R Z4194 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1375,(R Z4968 u76 76),Z1375,Z1375⟩,⟨Z2383,(R Z5623 u38 38),Z2383,Z2383⟩,⟨(R u127 Z3256 127),(R Z6927 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4522,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1510,(R Z5071 u84 84),Z1510,Z1510⟩,⟨Z2660,(R Z5765 u36 36),Z2660,Z2660⟩,⟨Z3465,(R (R Z7221 u18 18) u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3763,(R Z7649 u98 98),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4771 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1919,(R Z5263 u84 84),Z1919,Z1919⟩,⟨(R u40 Z2876 40),(R (R (R Z6232 u18 18) u82 82) u122 122),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u86 Z276 86),Z4028,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1235,(R Z4873 u38 38),Z1235,Z1235⟩,⟨(R Z2214 u47 47),Z5531,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3125 63),(R Z6712 u122 122),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z470,Z4314,Z470,Z470⟩,⟨Z1400,(R (R Z4992 u36 36) u76 76),Z1400,Z1400⟩,⟨(R u49 Z2511 49),(R Z5664 u36 36),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),(R (R Z7037 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z690,(R Z4572 u36 36),Z690,Z690⟩,⟨(R Z1627 u24 24),(R Z5118 u38 38),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R Z2699 u84 84),(R Z5795 u38 38),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3553,(R (R (R Z7239 u18 18) u82 82) u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3827,(R Z7706 u94 94),(R u65 Z117 65)⟩,⟨Z978,Z4807,Z978,Z978⟩,⟨(R u40 Z1980 40),(R (R Z5284 u38 38) u84 84),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u113 Z2952 113),(R Z6332 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,(R (R Z4084 u36 36) u76 76),Z300,Z300⟩,⟨Z1286,(R Z4908 u76 76),Z1286,Z1286⟩,⟨Z2295,(R Z5554 u38 38),Z2295,Z2295⟩,⟨Z3185,(R (R (R Z6763 u18 18) u82 82) u122 122),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z513 15),Z4378,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1424,(R (R Z5016 u36 36) u76 76),Z1424,Z1424⟩,⟨(R u113 Z2535 113),(R (R Z5708 u36 36) u38 38),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3325,(R Z7107 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z719,Z4638,Z719,Z719⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5148 u36 36) u38 38),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2744 113),Z5867,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3603,(R (R Z7259 u18 18) u82 82),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3864,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u86 Z1057 86),Z4827,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u48 (R u40 Z2050 40) 48),Z5428,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u63 Z3025 63),(R (R Z6496 u94 94) u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u40 Z357 40),Z4130,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z4928 u38 38) u76 76) u84 84),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨Z2341,(R Z5598 u36 36),Z2341,Z2341⟩,⟨(R (R Z3228 u94 94) u122 122),(R (R Z6884 u18 18) u82 82),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨Z580,Z4466,Z580,Z580⟩,⟨Z1470,(R Z5049 u76 76),Z1470,Z1470⟩,⟨(R u49 Z2597 49),Z5731,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,(R (R (R Z7183 u18 18) u82 82) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z745 79),Z4730,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1801,Z5184,Z1801,Z1801⟩,⟨Z2790,Z6136,Z2790,Z2790⟩,⟨Z3642,(R (R (R Z7292 u18 18) u82 82) u122 122),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,(R Z7567 u94 94),(R u65 Z23 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4754,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R Z1896 u38 38),(R Z5246 u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2846 127),(R (R Z6210 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3978,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,Z4857,Z1167,Z1167⟩,⟨(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),Z5506,(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122),(R (R (R u106 (R Z2186 u98 98) 106) u108 108) u122 122)⟩,⟨Z3095,(R Z6656 u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u65 Z437 65),(R Z4210 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1382,(R Z4973 u76 76),Z1382,Z1382⟩,⟨(R u106 Z2393 106),Z5640,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3260 127),(R Z6971 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4534,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1519,Z5094,Z1519,Z1519⟩,⟨Z2678,(R Z5776 u36 36),Z2678,Z2678⟩,⟨Z3510,(R (R (R Z7226 u18 18) u82 82) u122 122),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,(R Z7679 u108 108),(R u1 Z42 1)⟩,⟨Z924,(R (R Z4775 u38 38) u84 84),Z924,Z924⟩,⟨Z1958,(R (R (R Z5268 u36 36) u38 38) u84 84),Z1958,Z1958⟩,⟨(R u88 Z2892 88),(R Z6256 u98 98),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u86 Z283 86),Z4046,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1262,Z4880,Z1262,Z1262⟩,⟨Z2231,Z5539,Z2231,Z2231⟩,⟨(R u63 Z3140 63),(R (R Z6748 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z483 u42 42),Z4328,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1404,(R Z5000 u76 76),Z1404,Z1404⟩,⟨(R u49 Z2520 49),(R Z5672 u38 38),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3294 127),(R (R (R Z7043 u18 18) u82 82) u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z694,(R Z4584 u36 36),Z694,Z694⟩,⟨(R Z1631 u24 24),(R Z5129 u38 38),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2706 49),(R Z5806 u38 38),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3561,(R (R (R Z7244 u18 18) u82 82) u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3831,(R (R Z7725 u94 94) u108 108),(R u65 Z128 65)⟩,⟨(R (R Z992 u18 18) u24 24),Z4812,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z1990,(R Z5290 u84 84),Z1990,Z1990⟩,⟨(R u113 Z2958 113),(R Z6412 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4098 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1291,(R (R Z4912 u38 38) u76 76),Z1291,Z1291⟩,⟨Z2313,Z5563,Z2313,Z2313⟩,⟨Z3196,(R Z6807 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z530 15),Z4410,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R Z1442 u84 84),(R (R Z5021 u38 38) u76 76),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2539 113),(R Z5714 u36 36),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3353,(R Z7117 u122 122),Z3353,Z3353⟩⟩,⟨⟨(R Z723 u94 94),Z4682,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5154 u36 36),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2755,(R (R Z5964 u18 18) u82 82),Z2755,Z2755⟩,⟨Z3615,(R (R (R Z7267 u18 18) u82 82) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3874,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4832,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2096,(R Z5445 u38 38),Z2096,Z2096⟩,⟨(R u127 Z3049 127),(R Z6528 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4146,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R Z4934 u76 76) u84 84),(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨Z2345,Z5606,Z2345,Z2345⟩,⟨(R u63 Z3237 63),(R (R Z6905 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z588,(R Z4476 u36 36),Z588,Z588⟩,⟨Z1492,(R Z5056 u76 76),Z1492,Z1492⟩,⟨(R u113 Z2622 113),Z5746,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3432,(R (R (R Z7187 u18 18) u82 82) u122 122),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4734 u76 76) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1811,(R Z5211 u84 84),Z1811,Z1811⟩,⟨(R u86 Z2795 86),(R (R Z6172 u18 18) u82 82),(R u86 Z2795 86),(R u86 Z2795 86)⟩,⟨Z3663,(R Z7321 u94 94),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3741,(R (R Z7587 u94 94) u122 122),(R u65 Z27 65)⟩,⟨(R u79 Z792 79),(R Z4759 u38 38),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1905,(R Z5250 u84 84),Z1905,Z1905⟩,⟨(R u127 Z2852 127),(R (R Z6218 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z258,Z3998,Z258,Z258⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4862 u36 36),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2191,(R Z5512 u38 38),Z2191,Z2191⟩,⟨Z3115,(R Z6672 u122 122),Z3115,Z3115⟩⟩,⟨⟨(R u65 Z447 65),(R Z4222 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,(R Z4980 u76 76),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5653 u36 36),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3265 63),Z6980,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z671,Z4546,Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5105 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2685,(R Z5782 u36 36),Z2685,Z2685⟩,⟨Z3521,(R (R Z7230 u18 18) u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,Z7685,(R u65 Z66 65)⟩,⟨Z960,(R Z4781 u84 84),Z960,Z960⟩,⟨(R (R Z1971 u98 98) u104 104),(R (R Z5274 u36 36) u84 84),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R Z2906 u104 104),Z6280,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4062 u76 76),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1268,Z4892,Z1268,Z1268⟩,⟨(R Z2238 u108 108),(R Z5543 u36 36),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3154 127),(R (R (R Z6753 u18 18) u82 82) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4346,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1408,(R Z5004 u76 76),Z1408,Z1408⟩,⟨(R u113 Z2527 113),(R Z5679 u38 38),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R Z3316 u112 112),(R (R Z7051 u18 18) u82 82),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z702,(R Z4598 u38 38),Z702,Z702⟩,⟨Z1659,Z5137,Z1659,Z1659⟩,⟨(R u49 Z2719 49),(R Z5815 u38 38),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3575,(R (R (R Z7248 u18 18) u82 82) u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3847,(R Z7844 u108 108),Z141⟩,⟨Z1023,(R Z4817 u38 38),Z1023,Z1023⟩,⟨(R Z2024 u104 104),(R Z5301 u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2983,Z6444,Z2983,Z2983⟩⟩,⟨⟨(R u79 Z340 79),(R Z4110 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1298,(R Z4919 u76 76),Z1298,Z1298⟩,⟨(R Z2319 u47 47),Z5576,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3200,(R Z6824 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z555 79),Z4422,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,(R (R Z5027 u38 38) u76 76),Z1447,Z1447⟩,⟨(R u49 Z2543 49),(R Z5719 u38 38),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3378,(R Z7129 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z731 15),Z4690,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1786 u36 36),(R Z5160 u38 38),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6054,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3619,(R (R (R Z7283 u18 18) u82 82) u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3880,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,Z4837,Z1129,Z1129⟩,⟨(R u106 Z2112 106),(R (R Z5464 u36 36) u38 38),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3057 127),(R Z6548 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4158,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1356,(R (R Z4956 u36 36) u76 76),Z1356,Z1356⟩,⟨(R u48 Z2352 48),(R Z5611 u36 36),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3248 127),(R (R Z6909 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,Z4494,Z618,Z618⟩,⟨(R Z1496 u94 94),(R Z5061 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2633 113),(R (R Z5753 u36 36) u38 38),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3439,(R (R (R Z7192 u18 18) u82 82) u98 98),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z754 79),(R Z4739 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1815,(R Z5222 u84 84),Z1815,Z1815⟩,⟨(R u86 Z2799 86),(R (R Z6184 u18 18) u82 82),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3691,(R Z7338 u108 108),Z3691,Z3691⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36714 ok36714)
