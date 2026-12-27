import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s19155 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8265105201110486532124) (lf 90117) (lf 90117)) (node (lf 33538661834773) (lf 1004413780866187334) (lf 33538661834773) (lf 33538661834773)) (node (lf 1827035) (lf 118760812396580) (lf 1827035) (lf 1827035)) (lf 3178821)) (node (node (lf 2885787659) (lf 1008908579166224442) (lf 2885787659) (lf 2885787659)) (node (lf 68723570860061) (lf 828737101985251336) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315742763) (lf 1098979471933440056) (lf 7315742763) (lf 7315742763)) (lf 3285391)) (node (node (lf 1237015) (lf 122609103093823) (lf 1237015) (lf 1237015)) (node (lf 118760746287240) (lf 666609716033650700) (lf 118760746287240) (lf 118760746287240)) (lf 1135041812513980596) (lf 85763786211344)) (node (node (lf 2214830097) (lf 107758515421220) (lf 2214830097) (lf 2214830097)) (node (lf 51132995624981) (lf 1098959680723976212) (lf 51132995624981) (lf 51132995624981)) (lf 8658034785) (lf 138546787516432))) (node (node (node (lf 1335443) (lf 113257751363630) (lf 1335443) (lf 1335443)) (node (lf 134702591025331) (lf 122610043666506) (lf 134702591025331) (lf 134702591025331)) (node (lf 876647) (lf 7231889380094826070054) (lf 876647) (lf 876647)) (lf 3293515)) (node (node (lf 10537246859) (lf 1008916275747618888) (lf 10537246859) (lf 10537246859)) (node (lf 1614019) (lf 747672311108517896) (lf 1614019) (lf 1614019)) (node (lf 1639378441600868452) (lf 134148203970620) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3506557)) (node (node (lf 10330428900450345582600) (lf 1004418174752014344) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 15839346884) (lf 76971183144972) (lf 15839346884) (lf 15839346884)) (lf 8389615723) (lf 85767544340496)) (node (node (lf 10773348927598900822020) (lf 134155384815652) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12618104422856248573974) (lf 91264834125860) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3260685) (lf 981894675969933336))) (node (node (node (lf 13221601413) (lf 8265042163909842763828) (lf 13221601413) (lf 13221601413)) (node (lf 1107986675685277846) (lf 122609640112210) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 827461) (lf 972885282792177702) (lf 827461) (lf 827461)) (lf 3408215)) (node (node (lf 10035389081661512728584) (lf 113257751642190) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 98530627489893313900199942) (lf 7748461248061741924360) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13577380161132323242064) (lf 134154915053648) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 119857706909720)) (node (node (lf 51129237020685) (lf 76972189941772) (lf 51129237020685) (lf 51129237020685)) (node (lf 1071978770998051014) (lf 1062930883167944724) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 68727329235005) (lf 963870381587218448)) (node (node (lf 1333096278577676296) (lf 122610043469874) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 51133398278171) (lf 97861903990820) (lf 51133398278171) (lf 51133398278171)) (lf 3391773) (lf 810733698323693596))) (node (node (node (lf 1122313) (lf 837769593765707830) (lf 1122313) (lf 1122313)) (node (lf 33539064487979) (lf 630578718649188360) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911015) (lf 97862709379122) (lf 16040911015) (lf 16040911015)) (lf 3473761)) (node (node (lf 14161436819) (lf 981902374564741206) (lf 14161436819) (lf 14161436819)) (node (lf 44535120453701) (lf 972885280778911752) (lf 44535120453701) (lf 44535120453701)) (lf 66528306159701) (lf 1008906383028650038)) (node (node (lf 221207) (lf 1004411578487455764) (lf 221207) (lf 221207)) (node (lf 12396716465226540187664) (lf 801722102901522452) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 974943) (lf 117653516222480)) (node (node (lf 92487031319405306755432466) (lf 14496292924) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 68725718605909) (lf 5369200676) (lf 68725718605909) (lf 68725718605909)) (lf 3440943) (lf 8043681221830785957916)))) (node (node (node (node (lf 155659) (lf 1008892085954936860) (lf 155659) (lf 155659)) (node (lf 64324987412501) (lf 1004418178912763974) (lf 64324987412501) (lf 64324987412501)) (node (lf 70925010313297) (lf 6174670884) (lf 70925010313297) (lf 70925010313297)) (lf 3293509)) (node (node (lf 13624254603) (lf 927851481917931592) (lf 13624254603) (lf 13624254603)) (node (lf 11658900734477227950108) (lf 74772159692808) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16040960235) (lf 107757508788284) (lf 16040960235) (lf 16040960235)) (lf 3178869)) (node (node (lf 5838659603) (lf 74773166325768) (lf 5838659603) (lf 5838659603)) (node (lf 12175256455500754599946) (lf 882782497342259212) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 8121147447) (lf 109955994812432)) (node (node (lf 6509830161) (lf 122609103093796) (lf 6509830161) (lf 6509830161)) (node (lf 64327672045637) (lf 945837291111841812) (lf 64327672045637) (lf 64327672045637)) (lf 2105569) (lf 98959536537624))) (node (node (node (lf 2483101701) (lf 117655261069358) (lf 2483101701) (lf 2483101701)) (node (lf 134152768102578) (lf 1098989367538212938) (lf 134152768102578) (lf 134152768102578)) (node (lf 1925349) (lf 7231952430489609371686) (lf 1925349) (lf 1925349)) (lf 3211601)) (node (node (lf 1286285) (lf 1135017065582624840) (lf 1286285) (lf 1286285)) (node (lf 1613893) (lf 765686707470549000) (lf 1613893) (lf 1613893)) (node (lf 1941733) (lf 107758314192964) (lf 1941733) (lf 1941733)) (lf 3506559)) (node (node (lf 6107389979) (lf 122604674056200) (lf 6107389979) (lf 6107389979)) (node (lf 129755929673868) (lf 972892977628856332) (lf 129755929673868) (lf 129755929673868)) (lf 16980599027) (lf 85769960259600)) (node (node (lf 100066766635142) (lf 122610043371558) (lf 100066766635142) (lf 100066766635142)) (node (lf 8191327264458147414166) (lf 1098969576328445988) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3440913) (lf 1008919572671741976))) (node (node (node (lf 4764803079) (lf 1008905279020630068) (lf 4764803079) (lf 4764803079)) (node (lf 31339772813337) (lf 129756868477023) (lf 31339772813337) (lf 31339772813337)) (node (lf 7315693605) (lf 972888581327110182) (lf 7315693605) (lf 7315693605)) (lf 3391835)) (node (node (lf 1812111379) (lf 117655261069396) (lf 1812111379) (lf 1812111379)) (node (lf 127007486189767) (lf 9002839845076273135624) (lf 127007486189767) (lf 127007486189767)) (node (lf 7718199347) (lf 134154915053660) (lf 7718199347) (lf 7718199347)) (lf 7516741656)) (node (node (lf 85837127663781805736280076) (lf 76972190040076) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 53331750412361) (lf 747678906030800916) (lf 53331750412361) (lf 53331750412361)) (lf 139105067245805) (lf 109956800512016)) (node (node (lf 1053944578863022218) (lf 101161445752888) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 104576584825608357357895706) (lf 1098976173398310948) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3473695) (lf 810733700471226396))) (node (node (node (lf 1677795333) (lf 963870381587464246) (lf 1677795333) (lf 1677795333)) (node (lf 94905178124558541550600218) (lf 6124985639985762959368) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1108016365720617126) (lf 1098976173398556722) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3162467)) (node (node (lf 46731190542357) (lf 9298167937122211463254) (lf 46731190542357) (lf 46731190542357)) (node (lf 5436416069) (lf 118756383260680) (lf 5436416069) (lf 5436416069)) (lf 66528305913909) (lf 981894680869027912)) (node (node (lf 778263) (lf 122605479264276) (lf 778263) (lf 778263)) (node (lf 102158438002440724053245970) (lf 828743699323617300) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 2105583) (lf 8053751824)) (node (node (lf 133602810945683) (lf 891820484734795844) (lf 133602810945683) (lf 133602810945683)) (node (lf 53332555767837) (lf 129749620326436) (lf 53332555767837) (lf 53332555767837)) (lf 3227955) (lf 927827290783072284)))) (node (node (node (node (lf 1138821) (lf 1134992876326748188) (lf 1138821) (lf 1138821)) (node (lf 31339638464533) (lf 122608834805830) (lf 31339638464533) (lf 31339638464533)) (node (lf 12987084341976450695200) (lf 115454895603748) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3227975)) (node (node (lf 13624369291) (lf 109958679658568) (lf 13624369291) (lf 13624369291)) (node (lf 516143) (lf 1062924286098178056) (lf 516143) (lf 516143)) (node (lf 16846250155) (lf 1098986069003108412) (lf 16846250155) (lf 16846250155)) (lf 3375481)) (node (node (lf 12282159239) (lf 74773166522376) (lf 12282159239) (lf 12282159239)) (node (lf 14698537163) (lf 6789149493632830849036) (lf 14698537163) (lf 14698537163)) (lf 16577880247) (lf 119852807421968)) (node (node (lf 303139) (lf 122609640030244) (lf 303139) (lf 303139)) (node (lf 12544308438262509879364) (lf 972892978165727252) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3252619) (lf 900818886352863256))) (node (node (node (lf 4630618117) (lf 123153356161070) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 14967046224) (lf 1499191) (lf 1499191)) (node (lf 1990887) (lf 882796790993616934) (lf 1990887) (lf 1990887)) (lf 3342673)) (node (node (lf 3154239499) (lf 113257214541902) (lf 3154239499) (lf 3154239499)) (node (lf 97926681115941660810297348) (lf 801715505831755784) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584210991) (lf 1062968272469459012) (lf 7584210991) (lf 7584210991)) (lf 102265520603152)) (node (node (lf 14698127515) (lf 1004384090159480844) (lf 14698127515) (lf 14698127515)) (node (lf 61028331806791) (lf 801722100888141844) (lf 61028331806791) (lf 61028331806791)) (lf 16846315739) (lf 819754091852234768)) (node (node (lf 1035927981061849222) (lf 1004410480452206634) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123709622509769) (lf 909820588183601188) (lf 123709622509769) (lf 123709622509769)) (lf 3277077) (lf 981902372551442456))) (node (node (node (lf 10134560903) (lf 981883682867068980) (lf 10134560903) (lf 10134560903)) (node (lf 66524279136281) (lf 129749620613212) (lf 66524279136281) (lf 66524279136281)) (node (lf 16443613413) (lf 972878685990748202) (lf 16443613413) (lf 16443613413)) (lf 3244381)) (node (node (lf 10134659219) (lf 1135026961187029076) (lf 10134659219) (lf 10134659219)) (node (lf 127008023109831) (lf 74772159889416) (lf 127008023109831) (lf 127008023109831)) (lf 16443662515) (lf 89620667564060)) (node (node (lf 720662262378037388) (lf 122605478903828) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 53331750412305) (lf 972868788909555732) (lf 53331750412305) (lf 53331750412305)) (lf 140754468946156) (lf 109959216431120)) (node (node (lf 1941645) (lf 122608700391484) (lf 1941645) (lf 1941645)) (node (lf 1126021967331868874) (lf 101160438923300) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3227941) (lf 9297969746852769595420))) (node (node (node (lf 4899151881) (lf 8043744286519220420662) (lf 4899151881) (lf 4899151881)) (node (lf 138001260044443) (lf 7231790284410349322248) (lf 138001260044443) (lf 138001260044443)) (node (lf 8121098313) (lf 101161244262456) (lf 8121098313) (lf 8121098313)) (lf 3211625)) (node (node (lf 99516339626131) (lf 9298167939321234718810) (lf 99516339626131) (lf 99516339626131)) (node (lf 119310502125765) (lf 9002956938666584981512) (lf 119310502125765) (lf 119310502125765)) (lf 112434676557187077582258228) (lf 7516880931)) (node (node (lf 1319055) (lf 81370236551188) (lf 1319055) (lf 1319055)) (node (lf 133605092909203) (lf 972878684514353172) (lf 133605092909203) (lf 133605092909203)) (lf 2056415) (lf 1008926169741606928)) (node (node (lf 8929061900174174208146) (lf 945863680263340100) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12839366271999406669852) (lf 107757508788260) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3506487) (lf 927827293198991388)))) (node (node (node (node (lf 1204359) (lf 100063074762798) (lf 1204359) (lf 1204359)) (node (lf 64325524299813) (lf 122609103142986) (lf 64325524299813) (lf 64325524299813)) (node (lf 140752589668512) (lf 134154915053604) (lf 140752589668512) (lf 140752589668512)) (lf 3162443)) (node (node (lf 1206973497100812292) (lf 981894677446475848) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 565315) (lf 747672308961034248) (lf 565315) (lf 565315)) (node (lf 13429788193594314408036) (lf 134148203872316) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3187075)) (node (node (lf 10330320810210796666888) (lf 1004413776705437704) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 15906463941) (lf 972875385442549772) (lf 15906463941) (lf 15906463941)) (lf 8121147509) (lf 138546786795536)) (node (node (lf 1400995) (lf 14966030372) (lf 1400995) (lf 1400995)) (node (lf 65426781003847) (lf 801731996492808228) (lf 65426781003847) (lf 65426781003847)) (lf 3326211) (lf 1008906378532012056))) (node (node (node (lf 9463472261) (lf 8264961099116549947444) (lf 9463472261) (lf 9463472261)) (node (lf 101717107957911) (lf 134148203995216) (lf 101717107957911) (lf 101717107957911)) (node (lf 8929278100447367282850) (lf 1098969576328626214) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277139)) (node (node (lf 113259295359110) (lf 981897975981359182) (lf 113259295359110) (lf 113259295359110)) (node (lf 15369543813) (lf 7231952413996934955016) (lf 15369543813) (lf 15369543813)) (node (lf 16040943823) (lf 1098997069891141706) (lf 16040943823) (lf 16040943823)) (lf 7516741648)) (node (node (lf 14698373275) (lf 76972189777932) (lf 14698373275) (lf 14698373275)) (node (lf 131405532717255) (lf 81369229459476) (lf 131405532717255) (lf 131405532717255)) (lf 9298289549712696230074) (lf 1008905279020367888)) (node (node (lf 319497) (lf 1062942977796333610) (lf 319497) (lf 319497)) (node (lf 15034163400) (lf 1062942977795899428) (lf 15034163400) (lf 15034163400)) (lf 3424537) (lf 123152819290136))) (node (node (node (lf 13355835527) (lf 98964100481076) (lf 13355835527) (lf 13355835527)) (node (lf 8120639513) (lf 5460866824533992112136) (lf 8120639513) (lf 8120639513)) (node (lf 843847) (lf 9002839868166017318962) (lf 843847) (lf 843847)) (lf 3318163)) (node (node (lf 12013723795) (lf 8053981268) (lf 12013723795) (lf 12013723795)) (node (lf 8486430125394151096454) (lf 1062924286098374664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16846315699) (lf 1008905283517022260)) (node (node (lf 87971467526284) (lf 122605479100436) (lf 87971467526284) (lf 87971467526284)) (node (lf 62127843385361) (lf 765693304540315668) (lf 62127843385361) (lf 62127843385361)) (lf 1056863) (lf 1008919572671741968)) (node (node (lf 11142328850567594819598) (lf 6375997500) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956382669815962) (lf 1098979471933243428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375401) (lf 837755300114546716))) (node (node (node (lf 109960357789828) (lf 1008906380142968886) (lf 109960357789828) (lf 109960357789828)) (node (lf 137451504222362) (lf 9002677715489687502856) (lf 137451504222362) (lf 137451504222362)) (node (lf 13282196226605658701896) (lf 972885284000137272) (lf 13282196226605658701896) (lf 13282196226605658701896)) (lf 3244397)) (node (node (lf 98966516703378) (lf 1135030259722092640) (lf 98966516703378) (lf 98966516703378)) (node (lf 118760746303684) (lf 6567707499954620760076) (lf 118760746303684) (lf 118760746303684)) (lf 138554908754148) (lf 123156241973344)) (node (node (lf 1826971) (lf 1098959680724262932) (lf 1826971) (lf 1826971)) (node (lf 1089990970752647314) (lf 882786895388966932) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 8658067577) (lf 123152819290128)) (node (node (lf 31339638579237) (lf 122608700588100) (lf 31339638579237) (lf 31339638579237)) (node (lf 778331) (lf 1062957271447273508) (lf 778331) (lf 778331)) (lf 3277117) (lf 85769423847452))))) (node (node (node (node (node (lf 155653) (lf 8265123215508996046876) (lf 155653) (lf 155653)) (node (lf 64325524299827) (lf 108858027147334) (lf 64325524299827) (lf 64325524299827)) (node (lf 1827031) (lf 1062960569982205988) (lf 1827031) (lf 1827031)) (lf 3195205)) (node (node (lf 5033271307) (lf 102262635364410) (lf 5033271307) (lf 5033271307)) (node (lf 68723570810909) (lf 74770817515528) (lf 68723570810909) (lf 68723570810909)) (node (lf 7449960523) (lf 972892980581646392) (lf 7449960523) (lf 7449960523)) (lf 3482023)) (node (node (lf 3691192343) (lf 630578720997998600) (lf 3691192343) (lf 3691192343)) (node (lf 1663051) (lf 747674506507878412) (lf 1663051) (lf 1663051)) (lf 138554908639412) (lf 98959536357392)) (node (node (lf 6509830173) (lf 122608700391460) (lf 6509830173) (lf 6509830173)) (node (lf 64327135158341) (lf 972885281584218132) (lf 64327135158341) (lf 64327135158341)) (lf 8657969249) (lf 85764994203672))) (node (node (node (lf 7158066364012550996100) (lf 123151745450030) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702322573461) (lf 111057050501194) (lf 134702322573461) (lf 134702322573461)) (node (lf 942187) (lf 7231925408891845099558) (lf 942187) (lf 942187)) (lf 3359055)) (node (node (lf 1155211) (lf 9298167929425630068808) (lf 1155211) (lf 1155211)) (node (lf 1630403) (lf 8707610875103090622472) (lf 1630403) (lf 1630403)) (node (lf 16980484331) (lf 972886384317087812) (lf 16980484331) (lf 16980484331)) (lf 3539325)) (node (node (lf 1269787) (lf 118756383383560) (lf 1269787) (lf 1269787)) (node (lf 13557596300) (lf 882782498953134092) (lf 13557596300) (lf 13557596300)) (lf 8389615707) (lf 981870486713761808)) (node (node (lf 1368103) (lf 801731999512805414) (lf 1368103) (lf 1368103)) (node (lf 119311441748167) (lf 118758396182564) (lf 119311441748167) (lf 119311441748167)) (lf 3293453) (lf 1008916274136809496))) (node (node (node (lf 13221666949) (lf 900818889037381684) (lf 13221666949) (lf 13221666949)) (node (lf 1107986675685179542) (lf 1062964968028889170) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 827429) (lf 882796792604295206) (lf 827429) (lf 827429)) (lf 3424599)) (node (node (lf 10035389081661512712200) (lf 1135020364117442638) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 98531217785703672605851654) (lf 972878683709046792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990771) (lf 134148203970640) (lf 1990771) (lf 1990771)) (lf 123156241842200)) (node (node (lf 51131384569877) (lf 945832893937762316) (lf 51131384569877) (lf 51131384569877)) (node (lf 999912930287337614) (lf 1098959680723779604) (lf 999912930287337614) (lf 999912930287337614)) (lf 68726792364093) (lf 100063074762768)) (node (node (lf 1400875) (lf 122607492628530) (lf 1400875) (lf 1400875)) (node (lf 67626206978123) (lf 118759201587236) (lf 67626206978123) (lf 67626206978123)) (lf 3522845) (lf 85767544487964))) (node (node (node (lf 1140924423) (lf 8043681236124437119030) (lf 1140924423) (lf 1140924423)) (node (lf 33539064422427) (lf 630578719991365640) (lf 33539064422427) (lf 33539064422427)) (node (lf 16577781959) (lf 1098976173398392882) (lf 16577781959) (lf 16577781959)) (lf 3490145)) (node (node (lf 1220629) (lf 9298140915524447191126) (lf 1220629) (lf 1220629)) (node (lf 4899528773) (lf 9002893888271801679880) (lf 4899528773) (lf 4899528773)) (lf 66528306159669) (lf 100066497790006)) (node (node (lf 221199) (lf 909808494965243924) (lf 221199) (lf 221199)) (node (lf 1728595) (lf 972875385979420692) (lf 1728595) (lf 1728595)) (lf 115457138689183988937637950) (lf 119852807913488)) (node (node (lf 102816619602099) (lf 14967046204) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133398294557) (lf 115454224334884) (lf 51133398294557) (lf 51133398294557)) (lf 3457327) (lf 8265042150715703230492)))) (node (node (node (node (lf 286739) (lf 1008892086491807772) (lf 286739) (lf 286739)) (node (lf 33538930286629) (lf 118760544133190) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332555735073) (lf 129749620490276) (lf 53332555735073) (lf 53332555735073)) (lf 3342661)) (node (node (lf 11476787339) (lf 963880277192114248) (lf 11476787339) (lf 11476787339)) (node (lf 1423205656064065564) (lf 945830694041714696) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 16846266603) (lf 945863679390810172) (lf 16846266603) (lf 16846266603)) (lf 3277173)) (node (node (lf 5838921751) (lf 122604673597448) (lf 5838921751) (lf 5838921751)) (node (lf 12175328513094792527882) (lf 76971182948364) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7986798647) (lf 113254932348944)) (node (node (lf 1319069) (lf 6375997476) (lf 1319069) (lf 1319069)) (node (lf 51132995510293) (lf 118757188567060) (lf 51132995510293) (lf 51132995510293)) (lf 3187075) (lf 100059182383128))) (node (node (node (lf 4630585349) (lf 1008926169741606958) (lf 4630585349) (lf 4630585349)) (node (lf 1098979476296319124) (lf 115455096930384) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1990885) (lf 828753596270444582) (lf 1990885) (lf 1990885)) (lf 3244369)) (node (node (lf 1140973575) (lf 963883575726997582) (lf 1140973575) (lf 1140973575)) (node (lf 11953940565910847266882) (lf 765686708812726280) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 2072813) (lf 972892981386952772) (lf 2072813) (lf 2072813)) (lf 89620666875920)) (node (node (lf 10537361555) (lf 1062924286098661384) (lf 10537361555) (lf 10537361555)) (node (lf 15839297676) (lf 118756651794444) (lf 15839297676) (lf 15839297676)) (lf 16980599019) (lf 1134992876326060048)) (node (node (lf 126456052375714) (lf 122606687322150) (lf 126456052375714) (lf 126456052375714)) (node (lf 9076798002144061571222) (lf 801734195516096548) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3457297) (lf 113257214492696))) (node (node (node (lf 4764917767) (lf 98963563380788) (lf 4764917767) (lf 4764917767)) (node (lf 66524279136309) (lf 129757339123820) (lf 66524279136309) (lf 66524279136309)) (node (lf 7852564549) (lf 118758396526630) (lf 7852564549) (lf 7852564549)) (lf 3490139)) (node (node (lf 3422724115) (lf 1008926169741606996) (lf 3422724115) (lf 3422724115)) (node (lf 113812943986823) (lf 882780298319200264) (lf 113812943986823) (lf 113812943986823)) (lf 16577896691) (lf 89620667334684)) (node (node (lf 86322065875085) (lf 1062926485121916940) (lf 86322065875085) (lf 86322065875085)) (node (lf 62127843434569) (lf 7231871355800711905300) (lf 62127843434569) (lf 62127843434569)) (lf 141304224719085) (lf 981894675969933328)) (node (node (lf 1400973) (lf 122610043519032) (lf 1400973) (lf 1400973)) (node (lf 138003407855819) (lf 101159096746020) (lf 138003407855819) (lf 138003407855819)) (lf 3490079) (lf 8264952078723155656732))) (node (node (node (lf 1677860873) (lf 1008906378532257846) (lf 1677860873) (lf 1677860873)) (node (lf 102816351084699) (lf 6567707497755597504520) (lf 102816351084699) (lf 102816351084699)) (node (lf 991335) (lf 1098997068280528946) (lf 991335) (lf 991335)) (lf 3228003)) (node (node (lf 46732801155093) (lf 117655798153302) (lf 46732801155093) (lf 46732801155093)) (node (lf 44535120437257) (lf 74772965359624) (lf 44535120437257) (lf 44535120437257)) (lf 68727329169461) (lf 1008916278633300040)) (node (node (lf 86441664369572614215221262) (lf 1004418175557320724) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 102158438020455122562727954) (lf 7231952420594004721684) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2105567) (lf 138546787287056)) (node (node (lf 133603213631667) (lf 909834883244310596) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057693) (lf 134148203708452) (lf 68725987057693) (lf 68725987057693)) (lf 3326259) (lf 7896134290838605381660)))) (node (node (node (node (lf 1204357) (lf 98961684070446) (lf 1204357) (lf 1204357)) (node (lf 64325255864357) (lf 1062958370959122502) (lf 64325255864357) (lf 64325255864357)) (node (lf 106390194929471084095471648) (lf 1098993765584617508) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3260743)) (node (node (lf 13624500363) (lf 109959216529480) (lf 13624500363) (lf 13624500363)) (node (lf 1515681) (lf 1098953083654012936) (lf 1515681) (lf 1515681)) (node (lf 15772246187) (lf 108857020432444) (lf 15772246187) (lf 15772246187)) (lf 3424633)) (node (node (lf 14429642887) (lf 882780300131205128) (lf 14429642887) (lf 14429642887)) (node (lf 15772278987) (lf 7231871351402665394188) (lf 15772278987) (lf 15772278987)) (lf 16577781975) (lf 123151744958480)) (node (node (lf 352291) (lf 14496292900) (lf 352291) (lf 352291)) (node (lf 12544308438262509879316) (lf 118757188665364) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3285391) (lf 98961684070424))) (node (node (node (lf 2483200005) (lf 8053981230) (lf 2483200005) (lf 2483200005)) (node (lf 93696104730989123407855638) (lf 6376095824) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1990891) (lf 91264834306086) (lf 1990891) (lf 1990891)) (lf 3162451)) (node (node (lf 5301985295) (lf 113257751412814) (lf 5301985295) (lf 5301985295)) (node (lf 11953940565910645915652) (lf 972875385174114312) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960495) (lf 1098997069488488516) (lf 7449960495) (lf 7449960495)) (lf 123156241842192)) (node (node (lf 12550627475) (lf 76972189581324) (lf 12550627475) (lf 12550627475)) (node (lf 44535523106831) (lf 828743699055018004) (lf 44535523106831) (lf 44535523106831)) (lf 16846315707) (lf 900818886352863248)) (node (node (lf 2617548809) (lf 93464864358442) (lf 2617548809) (lf 2617548809)) (node (lf 123159866687688) (lf 93463857414180) (lf 123159866687688) (lf 123159866687688)) (lf 3293461) (lf 117655261069336))) (node (node (node (lf 11208302727) (lf 1008905280094470196) (lf 11208302727) (lf 11208302727)) (node (lf 3825639449) (lf 134148203995228) (lf 3825639449) (lf 3825639449)) (node (lf 15906676933) (lf 118758664962090) (lf 15906676933) (lf 15906676933)) (lf 3277149)) (node (node (lf 10403094675) (lf 123152819290196) (lf 10403094675) (lf 10403094675)) (node (lf 118211393151111) (lf 945830694041911304) (lf 118211393151111) (lf 118211393151111)) (lf 16577880275) (lf 89620667629596)) (node (node (lf 87971467575444) (lf 1004393986301149204) (lf 87971467575444) (lf 87971467575444)) (node (lf 62127843434513) (lf 9002758786880050085908) (lf 62127843434513) (lf 62127843434513)) (lf 139105000128748) (lf 113255335444496)) (node (node (lf 15839084684) (lf 108858027065404) (lf 15839084684) (lf 15839084684)) (node (lf 999919527894007962) (lf 118759604289572) (lf 999919527894007962) (lf 999919527894007962)) (lf 3260709) (lf 819740899725983772))) (node (node (node (lf 9195012228) (lf 963870383332311094) (lf 9195012228) (lf 9195012228)) (node (lf 102816283967642) (lf 7748299118475156291592) (lf 102816283967642) (lf 102816283967642)) (node (lf 991345) (lf 1098979471933276216) (lf 991345) (lf 991345)) (lf 3309929)) (node (node (lf 99516339626117) (lf 119854821408858) (lf 99516339626117) (lf 99516339626117)) (node (lf 110514274869385) (lf 1098997065461956616) (lf 110514274869385) (lf 110514274869385)) (lf 112434528969722038816768052) (lf 7516880963)) (node (node (lf 1826977) (lf 122605479362580) (lf 1826977) (lf 1826977)) (node (lf 1089990970954113218) (lf 828743701471100948) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2023663) (lf 119854284357648)) (node (node (lf 8929061901273685835922) (lf 118760409915460) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12839492374438441861148) (lf 945863679390810148) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3522871) (lf 963856087936303132)))) (node (node (node (node (lf 1335431) (lf 102262098051118) (lf 1335431) (lf 1335431)) (node (lf 64325524299797) (lf 945866978798223434) (lf 64325524299797) (lf 64325524299797)) (node (lf 1153045214564909216) (lf 129749620588580) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3195211)) (node (node (lf 1206980094371930122) (lf 981894677983346760) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 581699) (lf 7231871349203642138632) (lf 581699) (lf 581699)) (node (lf 1639371844329750628) (lf 118761349333052) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3219847)) (node (node (lf 10330428900450345598996) (lf 74773166686216) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 13624713357) (lf 828739301277106188) (lf 13624713357) (lf 13624713357)) (lf 8658034805) (lf 810733698323546128)) (node (node (lf 1466531) (lf 129749620613156) (lf 1466531) (lf 1466531)) (node (lf 47834326425623) (lf 828753594659684388) (lf 47834326425623) (lf 47834326425623)) (lf 3178765) (lf 100063074762776))) (node (node (node (lf 10000343173) (lf 819754095744565300) (lf 10000343173) (lf 10000343173)) (node (lf 135802102669491) (lf 118761349439570) (lf 135802102669491) (lf 135802102669491)) (node (lf 1876069) (lf 7453367402570055188518) (lf 1876069) (lf 1876069)) (lf 3391829)) (node (node (lf 44531361882121) (lf 1008919573745631310) (lf 44531361882121) (lf 44531361882121)) (node (lf 1026930679425286276) (lf 7305739390291907379208) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911055) (lf 118761349333072) (lf 16040911055) (lf 16040911055)) (lf 10939727888)) (node (node (lf 8043618171440365453450) (lf 882782499154460684) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 113813078204559) (lf 945837291111481364) (lf 113813078204559) (lf 113813078204559)) (lf 2072701) (lf 98963563118608)) (node (node (lf 466981) (lf 1004413779524010034) (lf 466981) (lf 466981)) (node (lf 1794139) (lf 828760191729549348) (lf 1794139) (lf 1794139)) (lf 3473689) (lf 123153356161048))) (node (node (node (lf 11208417415) (lf 1135006070466281524) (lf 11208417415) (lf 11208417415)) (node (lf 12416639157) (lf 630578717038575624) (lf 12416639157) (lf 12416639157)) (node (lf 843815) (lf 882803388063383602) (lf 843815) (lf 843815)) (lf 3375457)) (node (node (lf 14161207443) (lf 138546787516500) (lf 14161207443) (lf 14161207443)) (node (lf 8486466154191170060422) (lf 1098953083654209544) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16309182643) (lf 98963563118627)) (node (node (lf 270363) (lf 882786897200971796) (lf 270363) (lf 270363)) (node (lf 62128917192721) (lf 6789203541226405904404) (lf 62128917192721) (lf 62128917192721)) (lf 1007735) (lf 113257214492688)) (node (node (lf 1466419) (lf 14965932092) (lf 1466419) (lf 1466419)) (node (lf 53332555817045) (lf 107756703416356) (lf 53332555817045) (lf 53332555817045)) (lf 3162411) (lf 837755300651417628))) (node (node (node (lf 13422895238) (lf 100063612108854) (lf 13422895238) (lf 13422895238)) (node (lf 1126002723126591642) (lf 747672307484622856) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925227) (lf 972888582535069752) (lf 1925227) (lf 1925227)) (lf 3260781)) (node (node (lf 98966046916740) (lf 1135030259722158176) (lf 98966046916740) (lf 98966046916740)) (node (lf 110514207752328) (lf 6789068428839538032652) (lf 110514207752328) (lf 110514207752328)) (lf 1135041812513980596) (lf 123156242038880)) (node (node (lf 1237135) (lf 1099000914557960212) (lf 1237135) (lf 1237135)) (node (lf 8929206034056095482002) (lf 81369229656084) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8658067569) (lf 123153356161040)) (node (node (lf 31339638579221) (lf 1062957271447494724) (lf 31339638579221) (lf 31339638579221)) (node (lf 778327) (lf 1098986069003108388) (lf 778327) (lf 778327)) (lf 3309885) (lf 85769960718364))))) (node (node (node (node (node (lf 548869) (lf 981870488190664732) (lf 548869) (lf 548869)) (node (lf 29140480991253) (lf 122608834707526) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827023) (lf 115454224498724) (lf 1827023) (lf 1827023)) (lf 3227973)) (node (node (lf 5033517067) (lf 8043708267617806041160) (lf 5033517067) (lf 5033517067)) (node (lf 1423171021246464028) (lf 882780298319003656) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 7449960491) (lf 118759604584504) (lf 7449960491) (lf 7449960491)) (lf 3506545)) (node (node (lf 5838675991) (lf 666607518017028104) (lf 5838675991) (lf 5838675991)) (node (lf 58829979639883) (lf 828739301008506892) (lf 58829979639883) (lf 58829979639883)) (lf 2023543) (lf 100059182202896)) (node (node (lf 2214797329) (lf 108858027065380) (lf 2214797329) (lf 2214797329)) (node (lf 46734814781461) (lf 882786896999645204) (lf 46734814781461) (lf 46734814781461)) (lf 17249050849) (lf 810733698323546136))) (node (node (node (lf 872488965) (lf 7516880942) (lf 872488965) (lf 872488965)) (node (lf 134702591025301) (lf 122609103241290) (lf 134702591025301) (lf 134702591025301)) (node (lf 106994141370981130044981282) (lf 9002812839971183280166) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490127)) (node (node (lf 10537246853) (lf 109959216758856) (lf 10537246853) (lf 10537246853)) (node (lf 1663171) (lf 9002758780282980319240) (lf 1663171) (lf 1663171)) (node (lf 1941739) (lf 9002902928456405270596) (lf 1941739) (lf 1941739)) (lf 3359103)) (node (node (lf 3959660571) (lf 122610043125768) (lf 3959660571) (lf 3959660571)) (node (lf 129755929673868) (lf 972888579582279692) (lf 129755929673868) (lf 129755929673868)) (lf 8389615675) (lf 1008892084880637968)) (node (node (lf 3691372583) (lf 1004403883113906214) (lf 3691372583) (lf 3691372583)) (node (lf 118211661586583) (lf 91265639432228) (lf 118211661586583) (lf 118211661586583)) (lf 3326221) (lf 109958679560216))) (node (node (node (lf 882786900221427845) (lf 8265069185507607035956) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1107986125593821334) (lf 14496292956) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7852630117) (lf 9002893904764476096550) (lf 7852630117) (lf 7852630117)) (lf 3490135)) (node (node (lf 1204243) (lf 981902372551442516) (lf 1204243) (lf 1204243)) (node (lf 98531217821732469624815622) (lf 828737104401334280) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852679251) (lf 118761349414994) (lf 7852679251) (lf 7852679251)) (lf 7516479512)) (node (node (lf 51131384569869) (lf 118756651819020) (lf 51131384569869) (lf 51131384569869)) (node (lf 1071978770998050958) (lf 6567788569145960087572) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 114852675792889672658288700) (lf 100063611633680)) (node (node (lf 10994736874783047434250) (lf 1062947375842844722) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 104576584825608357357961290) (lf 97862709297188) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3359007) (lf 85769423536156))) (node (node (node (lf 1677795335) (lf 900819988549009462) (lf 1677795335) (lf 1677795335)) (node (lf 67624059232299) (lf 630578720796672008) (lf 67624059232299) (lf 67624059232299)) (node (lf 16577781927) (lf 9002893911361545863218) (lf 16577781927) (lf 16577781927)) (lf 3514795)) (node (node (lf 15944596496389) (lf 1008923971792142422) (lf 15944596496389) (lf 15944596496389)) (node (lf 5436416071) (lf 972886380290555912) (lf 5436416071) (lf 5436416071)) (lf 68727597867093) (lf 1008908582051905594)) (node (node (lf 778267) (lf 1004413777510744084) (lf 778267) (lf 778267)) (node (lf 50033618231379) (lf 8707664924895688933396) (lf 50033618231379) (lf 50033618231379)) (lf 2105595) (lf 123151745450000)) (node (node (lf 133602945179827) (lf 14966030396) (lf 133602945179827) (lf 133602945179827)) (node (lf 68725718605853) (lf 14496006180) (lf 68725718605853) (lf 68725718605853)) (lf 3506479) (lf 900805694897848348)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9298167905236374257692) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538930286613) (lf 122610043633734) (lf 33538930286613) (lf 33538930286613)) (node (lf 12987084341976450695248) (lf 134148203872292) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3162439)) (node (node (lf 13624270987) (lf 981894675970031688) (lf 13624270987) (lf 13624270987)) (node (lf 516155) (lf 118756382900232) (lf 516155) (lf 516155)) (node (lf 15906726091) (lf 118760409694268) (lf 15906726091) (lf 15906726091)) (lf 3342709)) (node (node (lf 12282159251) (lf 1004393985495842824) (lf 12282159251) (lf 12282159251)) (node (lf 12175328519691862294538) (lf 118756651335692) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 7986667575) (lf 5637341200)) (node (node (lf 15100813469) (lf 14965932068) (lf 15100813469) (lf 15100813469)) (node (lf 64327672045589) (lf 81370035126292) (lf 64327672045589) (lf 64327672045589)) (lf 3195139) (lf 7516569624))) (node (node (node (lf 1409392645) (lf 119854821228590) (lf 1409392645) (lf 1409392645)) (node (lf 134152566751380) (lf 122609640030288) (lf 134152566751380) (lf 134152566751380)) (node (lf 1876131) (lf 972878685722312742) (lf 1876131) (lf 1876131)) (lf 3260753)) (node (node (lf 3154255887) (lf 981897974504915022) (lf 3154255887) (lf 3154255887)) (node (lf 11953868501719538221060) (lf 6789203534629336137736) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1957999) (lf 8707809066472044118084) (lf 1957999) (lf 1957999)) (lf 98966985670672)) (node (node (lf 10537361547) (lf 1098953083654496264) (lf 10537361547) (lf 10537361547)) (node (lf 1695823) (lf 747678904554389524) (lf 1695823) (lf 1695823)) (lf 16980599003) (lf 7516569616)) (node (node (lf 126455045701766) (lf 1062940778773078054) (lf 126455045701766) (lf 126455045701766)) (node (lf 9076798002144061472918) (lf 93462515236900) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3490065) (lf 7516880920))) (node (node (node (lf 4765048839) (lf 1135006070466052148) (lf 4765048839) (lf 4765048839)) (node (lf 3825655833) (lf 134154915053663) (lf 3825655833) (lf 3825655833)) (node (lf 7852564517) (lf 9002956955159259398182) (lf 7852564517) (lf 7852564517)) (lf 3539291)) (node (node (lf 5570207763) (lf 119854284357716) (lf 5570207763) (lf 5570207763)) (node (lf 127008023060679) (lf 891787497708158984) (lf 127008023060679) (lf 127008023060679)) (lf 16846332147) (lf 981874339434151964)) (node (node (lf 88521223348365) (lf 1098955282677751820) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535523123217) (lf 747678907372978196) (lf 44535523123217) (lf 44535523123217)) (lf 1153060609606975724) (lf 1008916274136809488)) (node (node (lf 1941675) (lf 1062950674377728056) (lf 1941675) (lf 1941675)) (node (lf 120410684874907) (lf 882806686598234148) (lf 120410684874907) (lf 120410684874907)) (lf 3522847) (lf 810733702350274588))) (node (node (node (lf 40133852274697) (lf 100063075008566) (lf 40133852274697) (lf 40133852274697)) (node (lf 138001260109995) (lf 6789068426640514777096) (lf 138001260109995) (lf 138001260109995)) (node (lf 843849) (lf 1098976173398655026) (lf 843849) (lf 843849)) (lf 3309923)) (node (node (lf 46732801187861) (lf 1008926170815397978) (lf 46732801187861) (lf 46732801187861)) (node (lf 4899512329) (lf 1062924286098538504) (lf 4899512329) (lf 4899512329)) (lf 112434676557187077582389332) (lf 119857706909780)) (node (node (lf 1319067) (lf 118757188689940) (lf 1319067) (lf 1319067)) (node (lf 102158438020456222074355730) (lf 7453313349478921994260) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 2056439) (lf 1008923970718318608)) (node (node (lf 6863008549520194945170) (lf 107758515519556) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 68725718556701) (lf 891820483057057828) (lf 68725718556701) (lf 68725718556701)) (lf 3359031) (lf 8265069172313467502620)))) (node (node (node (node (lf 1335429) (lf 98963563118638) (lf 1335429) (lf 1335429)) (node (lf 64325255864341) (lf 1098987168514957382) (lf 64325255864341) (lf 64325255864341)) (node (lf 12987084341976450596896) (lf 14496268324) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3293511)) (node (node (lf 7453250302387237781643) (lf 1135017065582329928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2105529) (lf 6272640657369000624136) (lf 2105529) (lf 2105529)) (node (lf 1941613) (lf 14496170044) (lf 1941613) (lf 1941613)) (lf 3449251)) (node (node (lf 14429905047) (lf 891787499385962504) (lf 14429905047) (lf 14429905047)) (node (lf 13893197963) (lf 972868788372684812) (lf 13893197963) (lf 13893197963)) (lf 16577781943) (lf 7516389392)) (node (node (lf 417827) (lf 14967046180) (lf 417827) (lf 417827)) (node (lf 12544308438262509764628) (lf 1098997066267262996) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3293443) (lf 1008905279020367896))) (node (node (node (lf 4630683653) (lf 138546787516462) (lf 4630683653) (lf 4630683653)) (node (lf 93696104730989123407757334) (lf 14966030416) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990851) (lf 118758396362790) (lf 1990851) (lf 1990851)) (lf 3195219)) (node (node (lf 13892706443) (lf 8265105228598277226574) (lf 13892706443) (lf 13892706443)) (node (lf 15369576645) (lf 9002812823478508863496) (lf 15369576645) (lf 15369576645)) (node (lf 7449927727) (lf 9003074065242245660740) (lf 7449927727) (lf 7449927727)) (lf 7516479504)) (node (node (lf 14698111123) (lf 122604942032908) (lf 14698111123) (lf 14698111123)) (node (lf 100949364644900102929432590) (lf 81367887282196) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16846250203) (lf 927840484519739408)) (node (node (lf 319525) (lf 118758665084970) (lf 319525) (lf 319525)) (node (lf 15034163414) (lf 118758664650788) (lf 15034163414) (lf 15034163414)) (lf 3326229) (lf 1008926169741606936))) (node (node (node (lf 13355786375) (lf 1008905280631341108) (lf 13355786375) (lf 13355786375)) (node (lf 8120639541) (lf 134155384815708) (lf 8120639541) (lf 8120639541)) (node (lf 16443547845) (lf 1098997067743658026) (lf 16443547845) (lf 16443547845)) (lf 3293533)) (node (node (lf 12013707411) (lf 123153356161108) (lf 12013707411) (lf 12013707411)) (node (lf 8486466157489772093634) (lf 118756383096840) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16577880243) (lf 10939662382)) (node (node (lf 87971467575436) (lf 1004396185324437524) (lf 87971467575436) (lf 87971467575436)) (node (lf 62128917192777) (lf 6567806583544469602324) (lf 62128917192777) (lf 62128917192777)) (lf 140754468897004) (lf 963883575726948368)) (node (node (lf 11142112669538808283150) (lf 111057050353724) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1126021967331868826) (lf 101161244229668) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3309861) (lf 819740901605031964))) (node (node (node (lf 109960357789828) (lf 8265123229802647207990) (lf 109960357789828) (lf 109960357789828)) (node (lf 137451504287914) (lf 972858892499451912) (lf 137451504287914) (lf 137451504287914)) (node (lf 925769) (lf 7305793459875714990136) (lf 925769) (lf 925769)) (lf 3178861)) (node (node (lf 810733704834072708) (lf 1135026961187209306) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 119310502125705) (lf 1098953083654471688) (lf 119310502125705) (lf 119310502125705)) (lf 112434676543674628493180980) (lf 1008926174237950042)) (node (node (lf 1269911) (lf 1062930883168428052) (lf 1269911) (lf 1269911)) (node (lf 981902380672499858) (lf 8707691946493453205524) (lf 981902380672499858) (lf 981902380672499858)) (lf 1958111) (lf 119854821228560)) (node (node (lf 1482805) (lf 122610043617348) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 118760409694244) (lf 1826911) (lf 1826911)) (lf 3359035) (lf 981870486714220572)))) (node (node (node (node (lf 1204363) (lf 109958679560238) (lf 1204363) (lf 1204363)) (node (lf 64324987297813) (lf 1004418179181199434) (lf 64324987297813) (lf 64324987297813)) (node (lf 876645) (lf 134148203970596) (lf 876645) (lf 876645)) (lf 3244363)) (node (node (lf 1206980094170578948) (lf 9298140907827865796680) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 614467) (lf 747672310303211528) (lf 614467) (lf 614467)) (node (lf 1639378441600868458) (lf 14496268348) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3391869)) (node (node (lf 10330428896601853558792) (lf 122604673957896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 15906463885) (lf 972878683977482252) (lf 15906463885) (lf 15906463885)) (lf 8121131065) (lf 837755296490422288)) (node (node (lf 3557072901) (lf 129757338239012) (lf 3557072901) (lf 3557072901)) (node (lf 12618104422856248672326) (lf 91263491948580) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3195149) (lf 102262098051096))) (node (node (node (lf 13221568645) (lf 837768494254080052) (lf 13221568645) (lf 13221568645)) (node (lf 101717107859607) (lf 122610043732050) (lf 101717107859607) (lf 101717107859607)) (node (lf 893029) (lf 882796791798988838) (lf 893029) (lf 893029)) (lf 3424597)) (node (node (lf 10035172900632860393480) (lf 1008919574282502222) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1630279) (lf 7453313342881852227592) (lf 1630279) (lf 1630279)) (node (lf 131407344877774) (lf 1098993765584617552) (lf 131407344877774) (lf 131407344877774)) (lf 138549404860432)) (node (node (lf 1286173) (lf 891789698409218060) (lf 1286173) (lf 1286173)) (node (lf 131405532717199) (lf 118757188206612) (lf 131405532717199) (lf 131405532717199)) (lf 68727329366109) (lf 98964099989520)) (node (node (lf 303113) (lf 1004418177570586674) (lf 303113) (lf 303113)) (node (lf 51133398278219) (lf 97860561813540) (lf 51133398278219) (lf 51133398278219)) (lf 3490073) (lf 8053981208))) (node (node (node (lf 13356032135) (lf 1135006070466347060) (lf 13356032135) (lf 13356032135)) (node (lf 12416630964) (lf 6124949611188743929864) (lf 12416630964) (lf 12416630964)) (node (lf 6912794663) (lf 97861904072754) (lf 6912794663) (lf 6912794663)) (lf 3408225)) (node (node (lf 12013756563) (lf 138546787582036) (lf 12013756563) (lf 12013756563)) (node (lf 8486466157489704943750) (lf 882780299124572168) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2007157) (lf 98966986162228)) (node (node (lf 270359) (lf 1004410478975811604) (lf 270359) (lf 270359)) (node (lf 12396716473473078771784) (lf 801722101559345172) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 1007711) (lf 113257751363600)) (node (node (lf 32439284441139) (lf 115455096930364) (lf 32439284441139) (lf 32439284441139)) (node (lf 68725987057755) (lf 108856349261860) (lf 68725987057755) (lf 68725987057755)) (lf 3244331) (lf 7600959364060951412764))) (node (node (node (lf 13422895236) (lf 102262098264122) (lf 13422895236) (lf 13422895236)) (node (lf 33539064504349) (lf 765686706262540296) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449976939) (lf 118759604486200) (lf 7449976939) (lf 7449976939)) (lf 3309933)) (node (node (lf 810733704834072708) (lf 138546787582064) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 972888033719779464) (lf 666609714691473420) (lf 972888033719779464) (lf 972888033719779464)) (lf 138554908754100) (lf 10939727984)) (node (node (lf 999887088542466190) (lf 122606955348004) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 51132995625029) (lf 118757188403220) (lf 51132995625029) (lf 51132995625029)) (lf 8658067553) (lf 1135030259721961488)) (node (node (lf 64325255864371) (lf 1098986069003329604) (lf 64325255864371) (lf 64325255864371)) (node (lf 778319) (lf 108857020432420) (lf 778319) (lf 778319)) (lf 3350935) (lf 1134992876326518812))))) (node (node (node (node (node (lf 90119) (lf 9298140883638609985564) (lf 90119) (lf 90119)) (node (lf 64324987412517) (lf 945864779774967878) (lf 64324987412517) (lf 64324987412517)) (node (lf 1843297) (lf 14496170020) (lf 1843297) (lf 1843297)) (lf 3260741)) (node (node (lf 9597722763) (lf 8265069196502723313736) (lf 9597722763) (lf 9597722763)) (node (lf 1423205656064114740) (lf 891787497707962376) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 7181262891) (lf 1098997068683182136) (lf 7181262891) (lf 7181262891)) (lf 3539313)) (node (node (lf 3691175955) (lf 1004384089891045384) (lf 3691175955) (lf 3691175955)) (node (lf 12175328519692063694914) (lf 76969840771084) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 8121147479) (lf 102258473893904)) (node (node (lf 6509830169) (lf 111057050353700) (lf 6509830169) (lf 6509830169)) (node (lf 64327135158293) (lf 9002893894868871446548) (lf 64327135158293) (lf 64327135158293)) (lf 2105597) (lf 85769423388696))) (node (node (node (lf 1409359877) (lf 8053751854) (lf 1409359877) (lf 1409359877)) (node (lf 101167217918100) (lf 1062960569982378058) (lf 101167217918100) (lf 101167217918100)) (node (lf 1892581) (lf 828753594928267302) (lf 1892581) (lf 1892581)) (lf 3178833)) (node (node (lf 1155205) (lf 1135017065582559304) (lf 1155205) (lf 1155205)) (node (lf 1728707) (lf 6789167505832317108232) (lf 1728707) (lf 1728707)) (node (lf 16980484325) (lf 118760409792580) (lf 16980484325) (lf 16980484325)) (lf 3383707)) (node (node (lf 6107144219) (lf 74773166784520) (lf 6107144219) (lf 6107144219)) (node (lf 15839346828) (lf 76971988615180) (lf 15839346828) (lf 15839346828)) (lf 8255135803) (lf 85769423388688)) (node (node (lf 127005875298439) (lf 1004413778718703654) (lf 127005875298439) (lf 127005875298439)) (node (lf 9076798002144061571270) (lf 1062940778772611108) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3375377) (lf 109959216431128))) (node (node (node (lf 1105927) (lf 927840486801653812) (lf 1105927) (lf 1105927)) (node (lf 1515577) (lf 14967046236) (lf 1515577) (lf 1515577)) (node (lf 7315693637) (lf 972886382303821862) (lf 7315693637) (lf 7315693637)) (lf 3359067)) (node (node (lf 1543675923) (lf 1008923970718318676) (lf 1543675923) (lf 1543675923)) (node (lf 118211393167559) (lf 8707691939896383438856) (lf 118211393167559) (lf 118211393167559)) (node (lf 7852679219) (lf 1098997070428012626) (lf 7852679219) (lf 7852679219)) (lf 10939662360)) (node (node (lf 85837127663781805736280084) (lf 122610043158540) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1071978770998018190) (lf 6789149498030877360148) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 114852675792889672121417788) (lf 927851479636181008)) (node (node (lf 10994736881380117200906) (lf 1004413779926663224) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 104576584825608357357961242) (lf 1062947375842476068) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3440927) (lf 85769960407068))) (node (node (node (lf 1140924421) (lf 927841586313281590) (lf 1140924421) (lf 1140924421)) (node (lf 94905178124558541550665754) (lf 666607514057605128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15503777959) (lf 118759201833010) (lf 15503777959) (lf 15503777959)) (lf 3539297)) (node (node (lf 29139004497941) (lf 1008923972329013334) (lf 29139004497941) (lf 29139004497941)) (node (lf 4899528713) (lf 9002902895471056437256) (lf 4899528713) (lf 4899528713)) (lf 68727597867061) (lf 102265521045562)) (node (node (lf 188431) (lf 81370236452884) (lf 188431) (lf 188431)) (node (lf 102158438020456222141603906) (lf 9002812830075578630164) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 2105591) (lf 7516880912)) (node (node (lf 133603213615283) (lf 134148203995196) (lf 133603213615283) (lf 133603213615283)) (node (lf 68725987057749) (lf 6174507044) (lf 68725987057749) (lf 68725987057749)) (lf 3162419) (lf 9298059818845317169180)))) (node (node (node (node (lf 1106053) (lf 85769960947740) (lf 1106053) (lf 1106053)) (node (lf 64325524332597) (lf 108858027245638) (lf 64325524332597) (lf 64325524332597)) (node (lf 12986944728738600452128) (lf 118761349333028) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3211591)) (node (node (lf 11476885643) (lf 1008916274136907848) (lf 11476885643) (lf 11476885643)) (node (lf 516151) (lf 74772964999176) (lf 516151) (lf 516151)) (node (lf 16040943787) (lf 107758314094652) (lf 16040943787) (lf 16040943787)) (lf 3252619)) (node (node (lf 14429642899) (lf 1004403881100640264) (lf 14429642899) (lf 14429642899)) (node (lf 99740291233317385788735498) (lf 76971988254732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577880279) (lf 117653515730960)) (node (node (lf 1843361) (lf 115455096930340) (lf 1843361) (lf 1843361)) (node (lf 64327135043605) (lf 1098959680724140052) (lf 64327135043605) (lf 64327135043605)) (lf 3219847) (lf 8053440536))) (node (node (node (lf 2483134469) (lf 123152819290158) (lf 2483134469) (lf 2483134469)) (node (lf 134152768102548) (lf 14496292944) (lf 134152768102548) (lf 134152768102548)) (node (lf 1925351) (lf 828753597075750950) (lf 1925351) (lf 1925351)) (lf 3293521)) (node (node (lf 5301739535) (lf 1008919572671791182) (lf 5301739535) (lf 5301739535)) (node (lf 11953940559313576148996) (lf 801715504489578504) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584211023) (lf 118760409890884) (lf 7584211023) (lf 7584211023)) (lf 100066497314832)) (node (node (lf 12550643867) (lf 666609717040283660) (lf 12550643867) (lf 12550643867)) (node (lf 44535523139655) (lf 765693303332306964) (lf 44535523139655) (lf 44535523139655)) (lf 16980598971) (lf 8053440528)) (node (node (lf 1035927981061849222) (lf 122606955495466) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9076798001593970114710) (lf 882798990016725028) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522833) (lf 8053751832))) (node (node (node (lf 9597689991) (lf 963869283820683316) (lf 9597689991) (lf 9597689991)) (node (lf 8120639543) (lf 134155385634932) (lf 8120639543) (lf 8120639543)) (node (lf 6778560549) (lf 1062968270456193062) (lf 6778560549) (lf 6778560549)) (lf 3178845)) (node (node (lf 5570453523) (lf 119854821228628) (lf 5570453523) (lf 5570453523)) (node (lf 118210990497927) (lf 909801896486076424) (lf 118210990497927) (lf 118210990497927)) (lf 16443662547) (lf 1008895937198424092)) (node (node (lf 720662262378037388) (lf 81370236092436) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 62128917192783) (lf 7748380189865518874644) (lf 62128917192783) (lf 62128917192783)) (lf 140754468946164) (lf 109958679560208)) (node (node (lf 15906201741) (lf 107758515421244) (lf 15906201741) (lf 15906201741)) (node (lf 138003407855771) (lf 891813885987192868) (lf 138003407855771) (lf 138003407855771)) (lf 3178789) (lf 810733702887145500))) (node (node (node (lf 4899086345) (lf 1135007169977679926) (lf 4899086345) (lf 4899086345)) (node (lf 138001260109979) (lf 666607515668217864) (lf 138001260109979) (lf 138001260109979)) (node (lf 991333) (lf 118759604322360) (lf 991333) (lf 991333)) (lf 3342691)) (node (node (lf 83418980840616371454885892) (lf 1008926171352268890) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 5436416009) (lf 1098953083654373384) (lf 5436416009) (lf 5436416009)) (lf 112434676557187077582389300) (lf 123156241842260)) (node (node (lf 1319063) (lf 122610043224084) (lf 1319063) (lf 1319063)) (node (lf 133605361377491) (lf 828743700665794580) (lf 133605361377491) (lf 133605361377491)) (lf 2056431) (lf 117655261069328)) (node (node (lf 8929043885775664726162) (lf 122608700489796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12839492374438441861204) (lf 909834881834975268) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3424567) (lf 927827292662120476)))) (node (node (node (node (lf 1138823) (lf 98964099989550) (lf 1138823) (lf 1138823)) (node (lf 33538661720085) (lf 111057050402890) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709958062240) (lf 129756868476964) (lf 123709958062240) (lf 123709958062240)) (lf 3342663)) (node (node (lf 1155085) (lf 8265123239698251857992) (lf 1155085) (lf 1155085)) (node (lf 17181376672) (lf 6789149491433807593480) (lf 17181376672) (lf 17181376672)) (node (lf 13429788193594314408036) (lf 6174670908) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3506553)) (node (node (lf 84626873552489231146975240) (lf 909801897895477256) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8634058124478159274122) (lf 972870987395973132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16577650871) (lf 8053260304)) (node (node (lf 1368227) (lf 6376095780) (lf 1368227) (lf 1368227)) (node (lf 1761367) (lf 765703198936973348) (lf 1761367) (lf 1761367)) (lf 3318163) (lf 98963563118616))) (node (node (node (lf 4630814725) (lf 138546787581998) (lf 4630814725) (lf 4630814725)) (node (lf 101717107957927) (lf 129749620613200) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990819) (lf 1062940778772791334) (lf 1990819) (lf 1990819)) (lf 3227987)) (node (node (lf 13892706439) (lf 8265123242996786741326) (lf 13892706439) (lf 13892706439)) (node (lf 13490495621) (lf 828737102253850632) (lf 13490495621) (lf 13490495621)) (node (lf 7449731119) (lf 118760812445770) (lf 7449731119) (lf 7449731119)) (lf 10939662352)) (node (node (lf 14698111115) (lf 765688908842614796) (lf 14698111115) (lf 14698111115)) (node (lf 100949364644899552838074382) (lf 882786895388770324) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16846119099) (lf 98961684070416)) (node (node (lf 466983) (lf 122606955757610) (lf 466983) (lf 466983)) (node (lf 14564376776) (lf 93464662720548) (lf 14564376776) (lf 14564376776)) (lf 3375385) (lf 119854284357656))) (node (node (node (lf 11208351879) (lf 9298167918430513791028) (lf 11208351879) (lf 11208351879)) (node (lf 66524279119897) (lf 1099008059235991647) (lf 66524279119897) (lf 66524279119897)) (node (lf 134156258156740) (lf 828760191998033970) (lf 134156258156740) (lf 134156258156740)) (lf 3342685)) (node (node (lf 14161191059) (lf 1135030259721961556) (lf 14161191059) (lf 14161191059)) (node (lf 7896134315035445444742) (lf 74772965195784) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16846315731) (lf 10939727918)) (node (node (lf 86321998758028) (lf 1004400583371014164) (lf 86321998758028) (lf 86321998758028)) (node (lf 53331750363153) (lf 6789167512429386874900) (lf 53331750363153) (lf 53331750363153)) (lf 1056879) (lf 981897974504865808)) (node (node (lf 11142328850567594852366) (lf 122609103093820) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1126021967331803290) (lf 1062950674377408548) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3326245) (lf 8264979100320919928860))) (node (node (node (lf 109960357789828) (lf 1008906379606097974) (lf 109960357789828) (lf 109960357789828)) (node (lf 137451504287898) (lf 666607517815701512) (lf 137451504287898) (lf 137451504287898)) (node (lf 991305) (lf 882806687403638840) (lf 991305) (lf 991305)) (lf 3195245)) (node (node (lf 85771907383428) (lf 123153356292192) (lf 85771907383428) (lf 85771907383428)) (node (lf 119310502109321) (lf 666609713080860684) (lf 119310502109321) (lf 119310502109321)) (lf 112434676557187076642734132) (lf 119857707090010)) (node (node (lf 1269903) (lf 1062972117538930708) (lf 1269903) (lf 1269903)) (node (lf 1089988771729391762) (lf 9002839851673342902292) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1153058960071049438) (lf 1135026961187029008)) (node (node (lf 33538930286643) (lf 107758515617860) (lf 33538930286643) (lf 33538930286643)) (node (lf 794719) (lf 107758314094628) (lf 794719) (lf 794719)) (lf 3506491) (lf 1008892084881096732)))) (node (node (node (node (lf 1597579) (lf 113257214492718) (lf 1597579) (lf 1597579)) (node (lf 101716973740181) (lf 118760812568650) (lf 101716973740181) (lf 101716973740181)) (node (lf 942181) (lf 1099008059235991588) (lf 942181) (lf 942181)) (lf 3260747)) (node (node (lf 1206980094371930116) (lf 1008916275210747976) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 680003) (lf 972868788104249352) (lf 680003) (lf 680003)) (node (lf 1639378441399517284) (lf 134154915053628) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3416479)) (node (node (lf 10330428900450345598984) (lf 945830694914506760) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 15906414733) (lf 828739303424589836) (lf 15906414733) (lf 15906414733)) (lf 13872528070710259515448) (lf 927827290380009488)) (node (node (lf 6778429477) (lf 134148203995172) (lf 6778429477) (lf 6778429477)) (node (lf 12618104422856248672278) (lf 882796790993436708) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3244301) (lf 109956800512024))) (node (node (node (lf 10000375941) (lf 7600959377255090946100) (lf 10000375941) (lf 10000375941)) (node (lf 135802102669479) (lf 115455097012306) (lf 135802102669479) (lf 135802102669479)) (node (lf 958565) (lf 7748515307749944885286) (lf 958565) (lf 958565)) (lf 3359063)) (node (node (lf 10035389081661512728588) (lf 9298167932724164952142) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 98531217821735768226848834) (lf 828737103596027912) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7584194641) (lf 14496268368) (lf 7584194641) (lf 7584194641)) (lf 89620666875928)) (node (node (lf 33537050976269) (lf 909804096918732812) (lf 33537050976269) (lf 33537050976269)) (node (lf 131405532684431) (lf 81370034765844) (lf 131405532684431) (lf 131405532684431)) (lf 68727329366077) (lf 100061195714576)) (node (node (lf 466953) (lf 118759201955890) (lf 466953) (lf 466953)) (node (lf 67626206978131) (lf 882803388063301668) (lf 67626206978131) (lf 67626206978131)) (lf 3522841) (lf 138546787516440))) (node (node (node (lf 7305658333200028598407) (lf 837769591886659638) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1531963) (lf 6789032397843495747592) (lf 1531963) (lf 1531963)) (node (lf 16040911047) (lf 118759201669170) (lf 16040911047) (lf 16040911047)) (lf 3440993)) (node (node (lf 14161240211) (lf 8265123247394833252438) (lf 14161240211) (lf 14161240211)) (node (lf 1646665) (lf 7748515291257270468616) (lf 1646665) (lf 1646665)) (lf 68727597867123) (lf 98963563241524)) (node (node (lf 778273) (lf 891794096455729172) (lf 778273) (lf 778273)) (node (lf 12396644407632502259728) (lf 7231925398996240449556) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 974959) (lf 1135020364117164048)) (node (node (lf 92487031301390908245950482) (lf 122609640030268) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332555816989) (lf 111055640952868) (lf 53332555816989) (lf 53332555816989)) (lf 3359023) (lf 900805693018800156))) (node (node (node (lf 1138699) (lf 8265105217603160948794) (lf 1138699) (lf 1138699)) (node (lf 68723570860085) (lf 801715503818375176) (lf 68723570860085) (lf 68723570860085)) (node (lf 7315742795) (lf 101161244426296) (lf 7315742795) (lf 7315742795)) (lf 3342701)) (node (node (lf 98966516703364) (lf 122605479125012) (lf 98966516703364) (lf 98966516703364)) (node (lf 118760746303624) (lf 7231790286609372577804) (lf 118760746303624) (lf 118760746303624)) (lf 134706416615604) (lf 138549404860528)) (node (node (lf 2214830105) (lf 122607492284452) (lf 2214830105) (lf 2214830105)) (node (lf 64327672045651) (lf 1062930883168141332) (lf 64327672045651) (lf 64327672045651)) (lf 8658034801) (lf 8053981200)) (node (node (lf 33538661834789) (lf 909835982755938374) (lf 33538661834789) (lf 33538661834789)) (node (lf 1843423) (lf 111056043720740) (lf 1843423) (lf 1843423)) (lf 3547567) (lf 8043744272225569259548))))))
set_option maxRecDepth 524288 in
private def p19155 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ce2ff85f28b7f17fc2df45af8bfe16ba0b5c66502d5189633286248bfb199432545ad8cca16b22dec6650b7900362fe800c8baf17f42eb45a58bfa16922f5c5fd0bd5165632c85948cab196432a462f8cb218ba2d1c6590b45178e34185e28c7b1a5431e46438d2a190a337c69f0d3918ee34f863a8cd71a9c33545998d4e1662323c6a70c8d18fe353863e8c471a9c31145f58d4e17d22f6c6a70bd919b6340868a8ca71a0432945f98d0217e2328c68f0ca118ae347862a8c3b1a3c30e459f8d1e167a314c69b0c5119a634c86688c671a6431945638d52158a335c6a50ac5109633584248cd319a421245cd8cde10922e5c66d084905ae2e5816a8b9317240b545c78b9a05aa2e2c5c702d516662e2816a801b166400645958b2a00322c6c58d001933f60c8844519f9099e146826684d30a3413443c787f20f1a1cec3fb07390e7e1fd839e87430fec1d0433787fa0cda19ac3fd06690c2614e8308861b0a741864307853a0c1a1b5c29f06d535be1fb8410881b0fdc206440f87ee103a15dc2a10575354e1538d529a4f06246934d33890e34ca68ec4db1a39339e14c8ce69adb11240d043d188020f4218bc2a5062d140e0cd8502868710141a14341880a0d021a3c405068d0dce15383728357065c0d541b1832e06c2669c19919a507b60cd81ec83df066c0f7437b854e0dea1bac2a706e906a60cb81a885b70a8c16d43af88060eba1d6c40307590eae20183aa83e7066c0f941f1833607c20e4c19903910b6615182d885ab0a8c16a42d785460b5a1bcc2a706f10e9e20183a68753100c1d443d988020f621eac40107a90f4e20083d287af10041eb441787fe105a20cc3ff08310b7615182dc9a970a9c6a54ce1880633820acc19b02b135ae08d8d698cbe16e634a85b8835b119c0d64d6781de16d41584c4d886213ea322c6650c8917be34a85ee987f04bc0a746498c9231325a7c05300ba0bf216ec05d08ce0b72158c29905610dde15383768c9319245a7838f187d19261c38383169519062c083fb1ace0d9432386490d4e1a7c32d8641082205741cf45c38bfe170a6b3c1290a4e0d941e34d658a5e09d2608cc1117e62cdc1c08bf6882b0fdc20a42bb807a0aea6b1c65f0d271a543494a6587ee060c1f4841094b3358c5328143028a2962532ca77027e29926b1ca6f14c2050456b4d6180a6357e01d807286ef136c1bb4d5d825a02840a74d5b8806144c16683ac989b2d4c626838518890dde07083769ab31e9c03587509aaf1eec035877a9aab014c0394d5381ae0de26a8c03b01ee353e00c80729a9b100c1ff83b49a97100420183729a931194230857683bf06540ef4d47854e035c1bb4d458a5e09da608cc1116760df459f4c1187160e146084d438b0e0a5a6a0c2a706ed34fe01d80789a7b02b40ec4d3b825e0552156c299055934e60c98081038d328e17682e7194534de2bd85449a6300c46984d35899a134413a4d33832602140e34d31888e0aca2edc44709020a640c980810062071c2ed82b28c13196430445b38cb216ca2dac60b0bfa16d20d7c467035d34be2c48d2d831e0a5a695c589083134a62c385509a4f0fdc2c1835b0825349614c8447055d19e604086789a47111429f849e9a430a8c202840305b9347e2c4841a8bcf1a642f3441b87fe063c20d4cb59a3e11342248cb49a3f2fe42228bfa9a3b03841bd4233851e08ca68dc02b055d06b60cb805d0359177e35385de8b831a7c2e04d198a12343a68bc52b0a5210e268ac197035906be0cb81ae9a2714b42a84d11896206940ec46638cca198a687c28f034a12c40ec81670469056626d80e103dd055e0ab816d02b134062128d01093d33be5e98cef190d343667a85d09a1718fc35385b69a132b0c683c1bd17a5341629e849e8cf3009405d80988b23181425f85910cf2126a681c4251a0319d434c86688343064401781a099ff12fc23f849a99fb08640d04cfb8902126a679c53f083930b66798c2c99f30abc24f8cf78c0a33d6347867899e706d45e94cf1836a30b2674c2190a7e13d22edcce90bb533be10c8c6e99db145c08a824099d706440d046198c3233a634c8600803f007c00882ba99cf112c01a838f056533961c380cd01dd338e226821d0341338628b8115075516c607785d309431a042d840ff8282027a07cc5bd0cca1a5a03ec0ff002603e203dc07d001e01ea24ec3ff08351076250841d0939337e2aa80f499bb11fc24f455581a603440be45538aa615942aa4ccf8336088c6674345880a0d1230ac6590c29183634c86188b17162c3064c0383a2300a5d8c48108fe2ec2338c6990bb518e6307861a8b27164c31c458f8b1e19c2307c58f0c1d336e15082ba8c43186434c867481fb035407e45978b2e18822f4c5e90bbb1a3c2ee40c38186336633085ab8d0616aa088c10f0226008a086c111021a008a66bc52d02620f520d7c05d035d335620083110689334e04581c88a07087c06a81ee89fb140c21584fc999f035426881ee999b05bc0ba8154999705c40bb815495cb0b8c1768ae483f333346658ccf17d607e46314ccd999a083c0fb820b179133462b2812f04ed333e0fe82131779332e6658ccd999a080c10c8bba999b2f640ff8c5899972f2c62b820718e52bde6658ccd004a00a457b4ccd9996299c0178a589997009c016803314b5) (ReplayFast.packedGroup 6 0x6824ddc3bd1c2d269e26880d5044607c23abc9d703fe269c4e389bb046e333a22ec0bb065e1d5c3a9404d809a11741614e4f87fe100c17b83b28eaf100c20084050eaa0d943ab4e4d827a01f2725c403080a015417982d69c9302ec19787568ffb0ffc20087fd11a20f7c46b4e4788021014722c09309260c5a721c4d103e1390620184011c65360e0598d829c7f0bd47184e3d85f201e271dcd4d128d38e620184011c6938de2678d4a9c6b035c1ba4e33854e3472718c05505ad38be3fe8e2d87ba1fd213cc537027209e26b8c05d1ae138ae1fb83e709ca10446b1851e9c1f020c707467b8cf61072714c52d07a116c610b813f0b6233aa2ffc1910bfd389e0de8b429c47020c7114e2588b20b9c02482c29c4711fc1854e0b88b20b9c7054e218a5e153270fc23703dd0da626280cd032217fc2e7863306d20e5c1db4dbd8a2e36f270ec037089e0aca70dc28109e93866227803719d5385e06784c906d5385600481e08bd7120424f45cd83c217ac2e646158c2a17ea709c429086613e2250c4a10c0e0aca708c4810d01383e1de830c9c1b343424d4e0b80920cbc1614de384c2378a31cc639061538262678d409c0f14f43474e058a8637b2701c4330391380630a85ca9bff17bc2e24dfd81aa07ca6fdc0f9023537e6007801901f537de19682c28133020404c4df58c020aba6f9c493012607226bfc4810cd117c66bf85f09be3005c0d84def85e60aea6f6c44919d6343466e42bf88b20afa6f5c4bf093537a61d182db80aa0b6a2dec5f10b7a046a277c5d30cda13ba6f3c4cf09f1379607084db03e5126667a84989bc7000400181c70bd2078269cc4811a7137862cf85d0858b0b9c22c80490589377e22a82ba9bbb0e8c6a34ddb8076376606b80fa9baf11540ecc2f7057502c605881d889e713cc34685d719d537562678d529b4f014c0d44889851a1494335488782e205dc6d3474d9112375444383530e9937561ad834f0e8d22263a7888906a2227a6e9c371075d361626c8d849ba305d41ec408d811a021c1924dcf827214dc1ea4ce98afa33a26e6c5850831104e2be83dd0825372e0c48357082937260828507073d371e0ed84dd045917ce2f986669b8b0f941f188d69b6f09446db4dc384a2040c28482349b83141c6dc86970cc6191420a8dbf82ba0e7a6dec115075d36ee0c3811e9b73141c28f4db7820636d206dc0df01b605f26dac5810a8f061c2a34db38a460f8469b4db1825e05f2460c12f04f11d763ae88f70efe0d44460475d8eba0d6c1a988bc8ebb1dec1a7875c9b3f042c6cf48a186b622826d7c04301f536b60978d4499b3336405f433583120cd406041178b8a16e408b4dab839e09e26d4c11f0b7a17c26d3c0a9029d36961f3818719d1368e08a83ac99d335bc2a2cce90a89208605780ad1041368609781529b3f14341194d9d862215942b48d9b87ae170e0bb83448293170c0a44d9982ee0f5a6cbc0991aeb16943054d3d807603ea32cc18d0cb12a7601d86a500452176352807290b314b469e473d85960d0a351c73d10b21a8c1ad8d9690ab10a421984fe8d4f2a240da8a9c8d471a8c05486a303161a9c42e852b8b0e14aa353c6a303161a9c32c8854902f06143e7c06b01811a8e3e78859102e366442e85870d4635d442a46a38e7a06044288d2709561a8a6ccc73d102e21643e7818110a234646cbc8551b2b16246ba42b18a160ac26c9c5851a35364631f865b082909a609282689b1f04ac096802284d30a041344d8d826205526c5c45509fd36262b3856d0aa134ee2d2867e8a5702a42558d3b02aa1544096852b0392074a353c8590e7a205c0c4818b0d4e21446934d878a1e15da6c2c4d50aed360e25b81d69b03062c69d4d7f8cc610526bec05500e935ee24881c88d4f0f7435381549af3173c67545af815a12c42d741478502051a68cc3eb0afa104a428c6610b56196c2ef80ad096219940dc80c08d470f7c2a8852d10a109a629282688d2b115466d45c19a3213022a3c4151ad2047a285c5d70c150cd666c841483bf02cc19a41c582160e820a3c525024a0a341f5857d03060fdc32d865d0bea1704337826904ce051c0a485470a8a1a540408481098e032c24d86750ce2179c33481c503be142c25a866a8b87170c3514d7780a634526bac18f083135ce082811e9ae3119c16d46a1824e0f941e4c523079117f62fe86a09a7b0c441eb464d862204e429b83d68b7f04642df864c9a5716ac0604d199a32105268dc18d08310f1e1b283c69a33198c3424d05896e076267cc523078d33a6337865c99c7349c354ccd901811a9e09888508d4b013c028817c8d0f16542e540c386b6030c693416b82d6158a2d7c0bf098216bc343469f858e0eb234ec57d0d370fac6b7469981c2136c0f846958a8a11142a3468f853233e2320c5070c811a2e1278d188823160420840ff805a03fa341c44d19d11a062228d048ccb0a4469e465987fe34aa325c2991a3517fe0198ce283af0a440eb41c78326071a0e2c19303890c3e14e830e88270fdc20942bf85360afa162c29b058908d6147823483b30a440ec41d585220752185c29d061507860ca81e0855f0a6415742ab85320aaa159c29905650da614f836885830a6c16042c385360b0a1b3c29f06cd0db614f836c87930fe41e443c587f20f122e3c5ff0b8d)) (q (ReplayFast.packedGroup 6 0x1d5c6a6829d057a100c20085b1099e0dec00980531c7916c66a68a3d019a1d5c0e7845d006a10942208d4d0a36251c4ca85b113c51d5e6a689251a9a06f44ca474b9c5e1fda28dc0391aa9140e45888d306a21d9a22ecd4d135110966a684251c6e291c1c68a4e884b291c1c08a3c88170b7c66d43bf846e140a1cdc2df00f10c7617b830b807a0e6a16bc45908b60a766a683be82d703140258e3902d6264449a831d063e26244c1899908820df415586010c6626ec4bf80c5134e012c49a857102f236aa0b5c0c502d60a7416b857102f227940ff830b13850b5e0258e3a853b05ac062804b1c760c74205829d05ad102e71c857102f2277c0ff89bd061736ac4d3429d80960a7471d80c51a9a0c2c2058425037a2492205c3bd1462102c506442588061014718430b807e0be418082dd80aa01ca14ec04b063e38ea0e7cd4d13e905ae062804b037606d40de8e3b02d624344d28225073905ae0b58d61121d05ae18f822502d6358448e416b880a100c16e83ff02d61ccc41f8351108105ae6b082fa818b012c4988951084a25dc22180c5063e257401b82af0c02183418e89650806101414e8423039e2554042896906160cbc0b58960818b031418f895c853b0c744b2829d0886064422e86010cd2121c0e78954884b2544221804b12621db428d897b084a259418d896912ba25cc17480371c0d10964a881910a36110c4b4876d08ba25ec3a5829d084a33d425f84970a7a25ca28dc04b1262146c062875708aa257228dc76d0a350226200840501120c5a3b6c47f0902259472389548eaf0b7c062895d0b23010466d451b8a3625440258931080210142c8895d12e60c6c4b283bd12d212fc45c8899065e2584178896e8b23110c01b89690b220aba3a5c40308021314263896b1c66255a33cc4591a01173617189f487330bc466d40c38312030a198c193087a35fa14cc74b102103d606784c90b99012e20084050096391c07a8299091a0c6418b807f066219e44db89b1073226bc30585a50bb519e633c8401080a123418b8017002201cc48546798632025c1ff817302f2101433c85a50c160e644fc89ef017627440aa81450e3f1c9438f834f0e4d19e62008405091a0c5c03f8099017628d44ed85db828a027214cc29901ea254228dce3712d50a663ab80f500962654723897d13320a644c18481087a26346f5867d0b4619e428d42998902020421e829900621db44d08e3913220df469885db0c02182c302825f0c66169467a89a7013a127c4bf83e51c2d1fd61f287eb87d6232a3b6c2990712384467b8d308ec313a446d475781ea26723a9c2370351031606282e312c11d2e47a83df11f103d60258e4701ea025c0e9458d883a34346b6430583ea01f207ac02f088603d430583050b1903d6200804b080a123418b801d00fe004401785a50bae02744e381f5027a03d44eb89728b1b10040258405091a0c5c00e807f00220c644ae89f90b1a168c2ea89c703ea03ea2c6c02f013a05144e845638432271a28dce4f12151466197804c89db09f470d43c39aea02721e0c32f0cea1834711439d8076353c07d439988820c12198c03113050c1615782ed05c60ba4502891d078228c216bc1bb036a1d5a0b5c2dd12a606d44a840c58806101416f82ed05ae0154483404b880610140b5833112e62594062896f0096258416e83c112a606e4483404b92f625cc4ae8389087e00c415986010c1a020c04b817302f205440258309065e25a2025c45d071210fc01882b30c0e19b4300858b053a23fc20183f508020ef41e1896b054e34744ab8195098e0e6428c851b0cd2120c18285630c8a13b41ce839f05c6012c16144ed87fe100c20288b507be1faa22ec403080a116c22c895305ba25821ccc4c709da15044ac40c592de03144b583bd080225a41cc840b12c2392c48382ef08b9102e200840505ca0cbc442439992d2100420282f105ee25847248906818b0a84041829d0806100468e89571a960dd40ca84310856031400c81d91a42241c4b08969004a0cbc024858d0c1e3892198c39902d6102c71c8d4d0661117605d874a8663293c51e837f0661102e1ff8403076a2882204c5b7023d0f0620184051c7d0cd61a880af06690efe201840513520b74506439b80a601e21ccc097064e38e45208a25080a0e644fc804308a6336c51a8a4703b20bc422e4399812e0aa4191416b9ca205ac199c097064505ae0b58a21148e38dc51e83ff080210141de833114620ccc05d89251c96283419788b706b622e2199c09707fe100472983e90ee10cc61de83ff0802101445688cb14620d443b1416b812e0c9c22a804319b638dc1ff840307ea10146eb82f11242240450e8a251432246450087f501760f041df876d0eca1d4c3b0840908160cc41998399073605aa3b6c3ff08060d941ed876c9243375c22a804319b60bc471b84051242290451a845d9252117450849219bae11540218cdb05e238dc1ff84050fea0ef45168921141202ec197875307b61d623fac09702e605e472a81550fe939561ff84011caa232c1f584ab11a139561ff840107d20fb425588f09ca705cc0bc840102aa1c8a728ce37012e05cc0bc897312ca05444b583bd1ca225dc21e847f1c1e183433a8cdd0a862562728c7f513af05144ac47f587fe10043fa880307ce12ac40349c78886) (q (ReplayFast.packedGroup 6 0x375e0dd81b71745374e22f84389b9b33dc1554c2b97a206d46154ba5836e06ec5d24c2f985e06d45ea4dc58332074a61bcc37036a2fa2625cc07036a312a6d5c2c70eb130d661a81b517c9369609f87c2986730cc0da8be09b47114c15d4c1380a62a5a1eac56f0ae60ebc0ba83d48fa7194430243cd81220f3409d47c38fa606943e14b3b961204fc5a546498c92368c59d81b518252cee0da8b3a9b4719240da8bf2988b2cec609cc1316852cee1c1838f167530c661881b517b530f60da8c4496972cdc0da8b4a96272fc40da8c3c96132c4c0da8b089887310c0da8bf68b3b18a42ce4b9b94b20514581c1bd16052a8655081bd17352bc623081aa954736f41da4a5d836e297254fca9f036a2a32548caf1152206d45514af1837a2bc26c8c47708ea23626bac0151ae92a8655081b5151d2e9e0da8a5c960706e45814b9b83722e92158ce19089e00dc1584af183722e9a285ce190a1622ea571c22f1a9608a256fc22f046e08b2539cadf14e629ec0db8a8094e706ec5394adf837e06f40dc8b9a952f118468a4a73836a2a5a1d2c3a507b129c656f8a7114e60e0c53c4adf95be0e3c1c28af095bf2b8c1c38ade98270e146094d8d875e0ed26bfcb9f03722a125fdc4c509e92a665fd8a83036a2a625fdc1bd03722e725f9cbf3166e0e1c5fd4d758042066c6b5c0f704592ba657481bd180d1a9e6b586a6972f06e40de8b969ad706e40de8ba09913322456582e915a1322617782ed1911340626d8d009ad300cc5384d4d888e32d26a5c0d501ed17062c185c0999f0c441a14ae785f62b9c180499188be26424a9c58112a603122bac575091e0724667808b02f9105e20b816104cd33a627283e719d134c634c8dbc81f3041407c8db88d3715e434d4d21858e0eba68ec2cf075d346610b8b8e98af2da462b8205179534462558d28894f129c21c4d0b858e36f2680c0e106f128b60f18a2d04ed211e423849c99ff15bc2b4855099b30b4c02f4cd78ade15a42a647418a0e1d02667c08f156526360c3898c98d331a40ff8c0c99472f8462e82071931316606b80f696c70e8c17d4ae7858e0ed2572c4d103dd2b862b78277156521ce283850910e52ace24781c8949f0f7c1f4888c9497080462c4a3d98e62da41048c56875b28041d6445b88b6311a51ac00f002202e2518c05905b128b60ba8240944b007407b473184a21cc2510c18912d51cc62bc817f01d213943984a1d8336091250cc431086612f2398c1030a12275a2e2c7310b89284632f8d6e81eb065407a4a0d9ad235ba504c18712490dee25d837a82330fa4074840f1ad20462502c03f01ed280615382a3074d27d6154832493df086c60c49e5830e03a46b58a64875b04441d649e3899e13fa4d8c3ad13620e9a4efcd0b1b751f0607580e90f81276e27586a293af37ec28f49d18cbe18f41c949cb803a006405c49c1822a09120c7c18f1b99039e07389c10f99039e07380e91095270607587f8937b01541a149bb8afa0f9c6b749b79a16047a4d8c10f06f126be081841693530f5c1e881351a8117c62c085f0934b141c1d045f1830e17c24d0c10302351d163a285b6933b17bc11a45f18be2370a4b4cca312d1265617682e717d9264616384bc81f303e408f4133827204cc1bc498d8b02262608f80f90a3d260e08a8242893312642e8484782de0eb23a2c5ed046904861b28cc6823b04840ae811c8e6317bc20b4257908e1cec1a888528493092412b870304961c1212bc25104ae1cc2124c7450d46092438b497f92fe1a8c41d82510f2d25fe4bf825704961e6a4bfc87b04921ef24bec051075d25ee5468c0705d62fd24abc05b12ad25de27480eb172925be082810310e51d86273876092d71424492496995ca2b824b2cae705c62b8a4b0c57909ce147a4aec05300a209124acc581030e10524abc23d0361009e0138a8492ab35ac20a409f81aa07ba04dc09f0002026a4a9cd630829254602a82d8801303bc004809c928f00640f940f5853e03d2347c4470d1d22e628788b8926b112467f49318102176a492c5791c55248621e8dea923b15f46d2429d83120a72159c0310565246621e8cfe921f0f7c6e2441187ee1042486c2911a2122ee22788ba9217143c6e94907831a3632480c1831a3123fe2008cd6917700dc15748b9886e10d40888023059e0eb245ac315016a0d0a442c03b08aa0bcc66d477980aa0bd469f47598a2e368a3a6c4d1044213fa20bc50904650d261a4874c869b04c41ea434b831a105a0a8c17502de05421a4c34906960d341ac88ba86970d243ac834b0ef10d261ab835506921d6a41fc83f16c607fc59e483f842e08045e1476d8ca218da3abc3f707f6239a2e6ca8d156607fc56a4405906202b43bd437b897210e216bc3111b3a10640b6817107ae15bc1a2429d815a0d6c66c8d26839f134427c416b83160a5a062c5811b7102262c081871b223722025c17302f2353404489470096038c21281510096291c0a083ff080a1fdc3f48a31069e1fe2044c089063638dc6a6829d080210145108a47147a0ef418f8a4b146212fc19788b88113353414e829b05ae17340e7844106f6012c062816b1c721d5c4a38995149628f44e08191006e132404486691be9022623d847f011228823abcd4d06f6031422e8ccf046e26540dd89ca8b6308840f7437b88ba) (ReplayFast.packedGroup 6 0x189c2c58633058a0d9c5098a430b2f0bc4445443b85de10ea2c6ca4900160fec020858d0c36183c0ec8cdb12560bc41628a1288db292400581d912560bbc2cb894b00820c6c66d8a2705e2284c15f86110c3a11b22cbc00b1492076449582ef05c20ff41fb80bb06be189c2c582bf14260bc466d8a5100860e344ba458d8636289c236c2b913710e6e1cd893e88af18ac308443b81760d7a187c1d1087e0dcc1fe83f908420abc3258ce7055600041c183091286186c187860f057d1086300860d07370ae40e6893686e700c44228619055d0da60e8893f087e00c4157860b0bae261c2b189d4861f279c49e89030862251416dc2f51bd10ae61fe83f9010a121c18740fd80aa37a41d184311a82004c03a400b85c2115c22980fd00160b941778a131256015401e839a80170b7c21d82e505de0ae416d800b122e261c4ff8a1f06d21de44b1400b898a0a7c1fc83fb08fe171430f85970b260db4005846d0b950b6e213837305b610842e2860d0cea24d2210c917143e37a44ff440b88fe1714310849685b7286c70c85c485ab1714205864e85730bbc17282df06360b6c213837308560ae416a4373921226144c98de9131d0b5625f842105aa0c441b942d585aa254449183a3123d108649e8915141e281c29e892d0b190dce6be892306e6247a16dc2ef05ca0b7c15c876d124e35f450740fd88ae0b8407e84210c620b6a4cbc1bd132d266e314861a926712fc1fe83f70a7a0d743148677083918c625f83fd07ee0c6c1ae86270c1a17140de898685b70b8422b80fd084212fc16d86308cab0afc505463187fa0fdc18d835d143e189c30685c485b7108425f80fd084e0ff41fb82b506360d74313858b0c1a0afc2e2891713fe288c16d876d0746286a317c01901ed1086229899b149206f449582f700f503f6229842b087603f421084bf1336252c09e8a510c5e0fe41fb85cf0baa162c32a82bf07e2284c1c6837f12ea29246ee8a428c5f06ec0d089cd03ea08741038975138a03540f78237036a26b2210c0fd027a114c21d83fd07f20fdc1ae86310c5a175c32989330842252c52883f307e213ac0d0442187f20fdc210862f129124ce1fc83f71336265c317c53d07e503f6229842b07fa0fe41fb80fd133624cc25f835d0c4e18b42c58653057e26144cb876d0a7a0fcc4c78141133e253a07ec453084e03f44a584bf07fa0fe41fb862f06ba189c2c5860d057e17140de893d127e240c4a88311113118be31781bd120518be17b894481fb114c21d842107fa0fdc07e85cf0baa162c31782bf06be284c05d892b146300f41798d7c81fb10ec2108453087606840fa821d040e25d407e89c48ce70cec518442187fa0fdc25f835d0c6218a431785d70cee19cc6b6849b083a1084273847881fb010c07e4cdd8cea3372717c21f00f9376e008807294af0dfc1c689f11bba256a529c9e9057e185c2eb8563139d29361fe83fb064222ae18888aa94530ff41fb84bf06b9285645d82ab0712265a4f0c9930ac627821b9c3a306e5115e254845693fb0ec468f484587fa0fe442249e7928624bc49e8ddd128926e60e589b8915b0ff41fc83fb07ee223445688c511960b1c1d882f88c9f0fe41fb864e933f37744c9436787f20fec262836692f30ff41fb835f1c2e0aaa4afc77912b51db61fc83fb098a0dfc4af876d06cd257e1fc83f70a7a0dfc1f7494d9a7e256a496c1f5043a376c4af464f8a7a0fba160c58b05810b86170892d037a267a2e2c3fd07f211fc18342e18c9e2534313858b0b8a0b844fe803d057e28541798078857f0ff41fd82be929b193c1fb83fd06ba0b844fe803d097e295c6fd82f714990b8617089790c9e00d41fc83f714a60e2c15686070ca60fc40a189e691170e8c445484581060c22327c64f05d227f2327c64f05de24b2327c2df007a0b946be8a148817183432742e185c227f44228a291c66189c1fe83f7129a295c25f8e2f08160d724a6c2e113fa21145148e330c4e0ff41fc83fb07ee114c18f840b129a0d7c04180bb061224b430d8def0c1e0afc50a4e3387fa0fe43068307061211fc0418a57063e2532205c2e113fa010c2054e2f908a28a417089fd07fa0fe42298a5708fe0c1c70cc60d0cea2462422c8451b2a293452b82e113fa0ff41fd83f7097e0ee416f82f705e20d744968a150c4e162c162484585c20c644fe42e1933e0b840de892c85c30b8401d899f117618042c580730b8b0ff41fd804700aa0b0450a430d87fa0fdc70c42e185c229343bc8a1485b311fc18640c986b60d4c42240c78192031c06585c480bb017416c4995932a38ba16cc46705b138be54282e3150d1c0e038806f0e0513ce22684f293b713944ed4e2b89ae134c2bb4e1b8a1e15dc26b83ae9c3322ec1ae8e178c561812708c4cd099615da2a2c57d07ce13ac2928545081934160598d04894f069433244a38946129a703c2c70d3e05ec1a349a5820a269269dc58303120d6c20a409b883a34ec04d448d891a0c5a231c4630aed37ee2298cda9127224c23988908eeb12ac2a947738a5a1dd429684730ee51896071822c8bcb18942f24dd38546374a6fac8ed11f20f944044deb87d20f6c4024d4d871e0ac2320c3db0c8126be24a8d4c896f09444d741df896e077a4c1c5171305242e087890a86d30e1c1b44c2d9bae30b24bec05512f9)))) (q (q (ReplayFast.packedGroup 6 0xae6151833f067a0dd2151c2a305720b1c66742bb84b2262215cc2b905760ee2169c42d086e13e215dc2d7054715bc15c800b06120aec1a2834309720a8c1d182c705a60f4c1b683d988aa336c00a843886db102c1fc836c87a70fe41fb8897074b23b41ac877085770c2415c800b09ba15841fc815f02d215641fb82a507a60ec416383a50dea23bc3da83471a020dec22a82fb00c20aec4c443d3861215bc15c800b07f20fdc1e983d9074614c41b6889687b3002c184856f07a60fe41ec841b06db1e841b682471a590db61fc889b001613742b0815f02d215641b6456f89760b441a3441b88360ce4298c2e905ca27a220dc34705a6102e17482ef13e2244c4fb8075070200ec4ad43d987720ae2184c2b9001613742b083f90ab20fdc26783a507ee15640b4815f07f21584005830907b20fe423a88f287b30fdc2ac816902be0fe42b0800b08ee0c221d2c3b1058e1ed44778dbd105623b443a82510a3e1a442ef85ed1a1d0c2626884dd112e1e8444d830906db275c0748d1b0fc10c26123825119da218a15cc00b07fa0fe41fd83a5083615cc1ec84c309a2133c20583ab067205d450f8a3b137e033c1b686370c3a0ae418489b500fe2b821ecc573140212e400589b1058e0b4c1ec845519b600546e943d980160fe41ec837b08a2292421084bf1131106e1d2800b07f20fd41fb8345068e384416382d107a6108420d889688430ba44f943d987f20054374807508410f4e152845519b600541e943a599aa0e941888530874b002c1ec84cf0ae6280425c84bb074a10e2298c00b061b115429889f305d215bc2e28987097e0c322b7c61b0c5228a2298c00b08a229221ecc57307b2102a1d2c56f0a6205d418883a5068514c62b983f70d3e0b5c37586f906b21aca236c5690ace381a21dc135004510864f982eb12450f662b783391ba20eaa19dc17706760f62205c3a9074e05ec2b9834687df00ec62c43d3862610e21cdc341068615cc1ccc17b075d0dd61a083430ade36621b9c3d107a615bc2e1436987f60fdc46343678a6214d421c42e1889a0dfc2a0821917f50b6e0218cda8577091c1288ced10e9076600a802101ed03f60088a2480170aec07e81d9001637bc4cb892681fb07641b382f101fa12fc170800b07fa0fdc16d82ef037a0d7431686530c9e0e3466d8043129d0b6e0ec836705e2002c17082db071a37bc66d804312090b6e17080fd097e14f432786530cf50aee0ec836705c203f415d84bf087e27dc3b6853d13e2102c4f5836905de244c16d843114ae11b21b4c2e1126603f20ecc0fd097e076417083fd07ee0d7431386290b1619dc1cc830f141d07661b382e101fa0aec00582e505de27a40ec891486cf03f41b38369097e0ff41fb835d0c4e162c1cc8a0a86d30b94505436785c203f415d89f300160d9c6f7892286cf06f44c9430f8a7a107215dc43f05d228a43148603142903f617082bb01fa27ec187838914a10c3e21f89fb05d2292415586010b1618cc1cc83671426290c1d18a4d07f20fec46240fd83a20e6c15d82e106ea0dcc07e82e105d20c3c17082e906d103f649d89eb108a186c30786290876244c1cc89e905ea015407e89f1070e25321b9c2bb06ea0e6c1708373127627ac422861f0c36164c307862906ce10ec4f8891301fa27a41ccc2e5057d0dce1ba839b05c210fc17482ab0c02162c31982bf06ce0e641b98421127d0dce17482ab0c0618a4300860d07f60dcc2cb8a1b05ea222a1ccc93d06e627fa1bac39b05760b8421f83f907ee0dd41cc82e905561804303858b0ca60afc1f78a0f127a0fc40a289d287df0b84174843f0556180431983670c0618a41f7861908da28fa1f7c2e907ee0b8421f82ab0c0e194c1fc83ef0a8224e4174843f05561804319836712f202ec488846d13b90e6617082bb07360dd41fe83fb127627dc1cc89e90b1a244c177843b0c4e18cc1b389f1074622ac456439987f20fdc17282bf0c26194c1cc83f08b1b27dc1fc83f708da27c41b386370ca20fc40a0895e88db0bd41fc83fb074638c418888c486eb11b44fb838d06fe256c4f8837505ca0bbc4f489131bba10c416d437588da27dc1bf89f1071a256c06b893b07fa0fec1fb858d06be189c2c582bf13d20e8c1ba83110ea9163605d89131302294c07ec2f501f911b621f82e907120e3c4a4897100620abc30086030b1618a415f86190ef2283a1cdc2bb05c207441cd89f3071229121cdc2bb05c210fc4f9894505d20aac30585d713c10e660a289ce8577002c236831f06320e644a28a1f108a186c30786290876248c15d8def05be19521ccc00b05c216341cd86270b1618341cc884512920e34310439983b20fec5118917071a0b144b189ff00860e621cdc00b0b1a07641708619071a0e6c30d860f0c4210ec482804319b60b7c17882bf122918860ec83fb120624bc1628043073224f21cdc1d9073518664a4843b124d163600582e103b216341b386350c6e18a430e839b8736165e21d8845122d16360ec83fb0b1a250c48182ef0b2e24f415f86110c3a0e6a2c6c1d907f616344228a1b122e0bbc21d86270b160b142cb89fe8b1b076430f861b0ca618a421d891f124e07641fc83f707e204f40a089050086316221dc3fd07ee10ea236c58d129611b4524800b05c20ff41fd83f703b224ac17780bb06be) (ReplayFast.packedGroup 6 0x96c35646bf86b6065c35346bd8a5a344235dc4ab00411aae0c481830d551a1629686ca83b300840cd81d9044d18de2968d288b5f006c00a8073032e06642d78627952a06d453e45af832e06645cb45ad8016276209ccd330ce23372010c6d500421bb409c86bd0dfe13060c4842d86b6214469d41398f6a00843768197085a1adc0c485ad0dee04e437386cd0982150c1408a910da2074415345ad83120f74260c57d0336065c0cc86cd14e6130436e827f05061b9c31b86d08983091c12d86fd0d8e1b8c08d8a10885b1ed401086ed085a0b4a21bc0a9054d10b636a857d032e06241ad88511202104c21680970c4e16ba216c6d5015a12c40cc81d3092a130434285ad102e1b0415386be8043008413d42d388e61aea010c015086e066c010842d05a613ec3e986dd0ddf11cc35142d38b12346c1698d748ddb1bec23986f88d9b065c54c46cb8d961bd437786ce8d971bb436683db0d951bb61ef83e90dd91bbe1f186ee8da71b4423986d28fff2c0c5d38a5a8fa703ec30d47b58036005403947b180d604723d7cca117ce081c63046d7895602a46e246d58dae11cc36a41d98b82076213dc01b032e00540398a98836730e45f581b315b504e609c827a8c5b060c34d42778ada159c31682768237142408185b90bde1a4c08d84b70a3e038c6e343a3874635c23d0c8a30fc60f9444b475790920d6c39b4077807a01da3aac3e307da0fa447846eb9642325c0a08b7a84f7066c0cc853704f51ba61738c748d3f0b8c55d468782de0a5a190c57d1add0a96284825114110a8615082a506420744191467b830e255232ac1e3044d194605481568bd313242f4463b82f215da2f4c0cf04c207842f48d328c6f04bc139459b8b361834707463599560e045c146318432085c5ca4471953e06f40dc8ba2817f062405f445d88e211720d8c23f0361151e08285468c5b05b414b46299522189e5508543153117060c58d42895f12bc2e04621998a32bc1c18cc88c3f08645e14153825603c40a945f3830e1a6c2f984b68c37186c10c845c8c37186c5a182031661186e100821b1791186670b83608c1f329c660838f1715122e5c7838519791226244848b0aed180e08182511b75176e1ad87228b87084c1058c9e8b2f12a425284388b27039c3c380ed0f2d106620c8b3c838b143408289b7038916365fa8c0f070a2cf22b7c443088210f45fc45618a3a30622aec51704b915662c38e208a6b00c415745339b9a10720e3c2611c2a071a298c3510f5514ae08289b71349140612c810513be2692279c517138112e67158378891b02043434471840e086410e8b5c88bb1174102821718c511765c081ff16cd10ee0818dff096d10d66988cec884b02a40aa44218106176a201c4031b0d106e6d682770a66140220ccc15071a306220bcd6f072a18ec32e440b8a5e34a21fac42718990f4e1e987ae82d309fc0b443d388e61eb21d2c18b0a550e6612d898286e7094c12c86a286db34046de436986461234195434d9a023754114433d8062349219dcd8f029d0ae6016813f0139012e4cc804b037a06d40198929057226aa186c0171bb507766cb864a809706f40da89290096117452a81dd0572109410e84f308ee0ac4523831d13f10ae66b0897283bb131c26289c31c8229020b4c24b03ba142429281690d2225820b4c5ed0bea105a005cd950015057e0c6813102a50526054832a80170fdc1fe814905721fb40af800a826f04dc21d415f87ee0ff426e856102be05a42ac88af117a1ea4074825913ad0aee66d804302ad0ae605483f707fa05241fc88b7054f04c40c5815485471f4c1f8416590120d6439241498292367415181650292002c2b083f902be05a42ac83fb07ee0a9c46f82b9112e0b1c15d858709f10ae615182a707f20fdc23888ec854f16240a442a382921624186416582921624153800b099e10dc21a842b029215a42b383f907f60fdc46f82a3058e225c0b283ab02ea05bc0bd810f0f6a0d1418a82b907f20fd41fb88cb1476248c6f78a9d13e60e144b642b987f20fdc036877082cb0fdc15383f90292159c2b4800b099e0fec46f816505450a9e0a485650ad2002c267831106820cec1a242a387320d1a0b2c2c7077105266ca814907f20fdc46581651b2a052400583f706220dcc1ba82a7099e0b1c16883a30dde223c1518d9b0a6a0d9c1ec845106410a8e00584b907b210820b2cd9506d205260b2818f029105960a48d1b02920a8c0b2814905ae002c15c84fd02920a8c1fc83fb11c61ec439888710667096c697416587f20fec16b87fe82930a8c00583f907f60fdc46f833d029220040b284f908aa1144188832082cb1334267834c82930fec1fb88e907da0fec1fb83f911be15740b2815f11ca23a426e83110c9a0dcc43f84cf050213e40a48455066505260a48d36867b0a8c00583f907ee0fec46f852d062226a42678372861304e429b827685730a8c3ab82a307f20fec16b88e085470a8c0b882b906121064186c3f907ee23ba184c3f707f20ae4186833d112e0b1c3b8800b09ba15841fc815f02d215641fb87b506da21d4128830886db13746de8d0119da091c18442bb89ba115417d806105761ed219ec3f907ee0ae41d2830d854605c420c430980d6262215cc2b906220d0416382a302ee216416b83f50016384427c83b90619)) (q (ReplayFast.packedGroup 6 0x150c0a2809a92531eec12688788fcf0fa41f387e6924f00bc0198afe91c704bc471491f923e37ca491c5090206263248fc3091c89246e28583891831245e646850b17c92456657850b182922e645c8d5b05411fbe3f7872706a22022489cca70a16301a1e5c37b068d0c8e1e58322916711cc3b48353116524060098d4e8fb711cc3ed44198832142c48049118432142a14cc4070531077617581dc82e710f40b9433b802a0cea484c4490bd51e262bf87888d3b060c34e45b189a216c2482c58114c921fe26c887e883704bc20d40c7851e031a2a2c27f0a89240e10b821916ed24066578cb3071a2e0a042cbef173e2fb45f88085175d23c610c8203178923a626d81330d31239641f8b7d17ca081462f48e3811e072225cc0db0971100e201857091c32f046028bff176617a45f048df80b63452465c4cf0459231e29f8aee8a7304c429c48c5835a11c245ec1ad05f522de0d68a72915f14b42b844c99a0213241bc45398c7604bc29c48ad95aa0bbc64a487590ea06ec0df8a829117222c5e581b71739222e0dd888a8933126467548ab89e606b46de489b85ce2a22445c1b5184d0d9e16682cf06cd04360ba8095021921fe13780dd03e521d655b81bd179521c621a83b4848b0434011817d01ba09123efc3eb0fbd218e562885d837a2f5241cc55501ed20ae0d28d04902f1b2c27c48078a2611a2359c6b316091e860da8c2088bb1e8422e8a4f0fcd18e61ed88068c330bac30c45198aaa2812243c1f509f90c5e213843109f104de0488137062d0cbe1778a86810b121c042832f0c721462402c01500451ff62638c0c8feb0cbc1b0ce2313360d823e9c1bf15191f0602f86808f6b1b2c343822c8df71ed437d8213171d16f608185bd1b851e560218dfa8f1316042bc88f88ed71f043c180ed0f11112e225844f135e307a14cc29907d60f744024539891214e218ac3150689164e07385930f5919ee02d81a882b30f5c2b8410f82b2043a201c4030a2610e22adc79504a220e2052c189014a156c49245118cf60f6c1ee876a87af1454288843886cf0d9c09b83d68c97192c3e98ad08c97192c3e9c2e505de2b32325c2e7192506c623281b08c33111c30c864a8eaf1d5c42547b58df62ce222bce2508ae0d823b1cc73043a2da237cc6f919311c8e5ef832f17b91bfe10a8bea8dfb035401143d1809e26f2004c0090ba900b61b383d0801300b42d985a300111bee108821518191be610e8b7a8def087464f46f58d0e07ba1e7c3cf0c751bb62a1841c8dcf32ec6338c53192a17a465b46e5981630242a18be08dc70d9c1eb427184e20722370c52d02751b765828bd502822cca22ec3eb07ba1f8213bc2791a01082622e82091669078e0f1827680b7016c02b817c8db30d3c38940e181c2136c70f41dd8056077200ec01d01f51b5e047817c8dab062c61f46d3843a3532025c04b10b91b1e02586c688bf012c22f44898096122225cc04b09711b460258e1a8d9b012c71546cb80963842352c04b19bd1a1e0258d848c5b012c6d840db8096036a2d2c04b0b4916d602586a48aef012c6a44555809615522b8c04b0aed05f6025817c89a700e403944c98862134c6bb824482e712fc67d404b82e6012a0f0c4c903c10cc626283308ad7032c15644f5886213fa200c1470c590ab601a80ef0b6a0ab20eec0bb03b90ffe27a84231a4505e6395872307ba1c920b9c1730ae215ac2a884ab02e705cc1ff81790ff90ffe1ff84010eaa1a1c1ed83e110191a1e20083ff0eaa201c1f3880282f305cc1ff840102f238b43fb417987fe10043fa417382e605e4212467b8ec60f9c3bb454f820a19ea294c379099e14a42a7427784b609dc51682410aca1a1a363c03910b9166e06a822301f51086243859b08410e9e13c81f2821f0e9c08783a884132fac1048bbc8d8702dc01140a5831233a2050c0a501420442360c4cf0266351235fc35b0312338a1d3c3a70eb2143c0f745979c020b0a2a6c52d0a99118e0218dd888bf117c23143658a0e0f6c1b28dbf08210a86150859689470a8425143d985420f621b3c2a106cd04de150813686770a8419d46818542363a1bdc2a106f516961508a9c8b430a8468b410d85420432088c2a10221008e150802288730a8421c40ff81fe14f42d085a50cda19fc27a84230d011aee17485348d6f06d45994627972e189a359c1b516211ac61da82fe8017002c4b346af801627b2356c00b12351aae0058a328d37002c4e446858016262a2d7c00b128116160058a368877002c50b442d801628aa169c00b14710a760058a0284f7002c517411982fe0462131c5811b8100860bf869a802b005436b8020817b01ac05e411b92b2094408d865e83b32d240da8b34802b00540c78020833316146894197801626ca00ac19b033200846b286d50522065c2d7827b002a076437286cf0d66098c1308181034a02b44d186fb08761b0a0ecc1d90d560fdc00a827b0b5e066c0cc80211aca1b5414886e70d6e098c13080ad0dfa10ec36341d983321b5435d81d3012e076414e82d283b300843428d10802b005413d819b033200846b286e50d9e1b8413e81d90db1005613d819b033200846b286d3002a1b9c371827d0dba076612d81d8802b1b4c355827b033606640108d650daa005421686ae802b006c0cb801500e61afc358827d14e6) (q (ReplayFast.packedGroup 6 0x1b7c42d883d0db6100213bc295052601340e882cd0a821a8c287852308e2055c0d684b912d209dc310450f87a6212440987571096143c39b454184ba11c411b82aa8a4701f420c870314b211d43e642cd852a01341da825d07720b3445e84f2859b0ee41da8015039a0b346de893b0a2709e434c42cd894a0b344c886870541143e4ac818910a112e606b807d01f605540988ccb001e2a5c25c44d58a8212f2264c8dd08e6236a191c3230f5d0f360d5867b10fe15da06fc0df079912f654981b9175112de549820314fd129e6078bb5180217a45e1404d9b2a0132230ca190f6910162858c43187a30c458485630a8205142e984038bf20a2a1b7c1b516890da64998c68864723c460e81ff18d90aae15583230406187a191cc6b03fe3062155cc9f18be081c5f241ef8fde1c941a987ec82b315b42b9840281b303640f7404d809a0b7c03d404d80f6013412d804d073a240414a84ab02b224b427e89110556244c20c8756855730d431889ee82b312942548015039a07441da84c9126a09e41b783230d320a840ac846109e50136026807a84ef246c659837f1955079e13b8de4809b079c026825d03ea244a0f3c04d03ce357c02a82f883cf01346d3890104ba074417c82ab02ae079a155c015039a0aac13c8de5045a11442678de71c120b3425141e783a2079a12bc2cd002a129415089910f69079e0fa89170b1a095c31a850b127e2c32026cda7052a0a4c0308015048e0ed412e8901061a07d402681e701c6169401d8d51044a04c41b485290ebe1014589850b07123032202c3d312be04740c285bb0b56030405683d5904e11cc4124369802a24dc289850f0541079e0e8815704ba07d46d381d103ce1d7c589838b0c350aae68088cb06f1079e589861b18660ac45d08da51615013612e83b505ea369c14a806103a2091c1b4804d04420aac0ab81e6855711442558de683cf00541ea81f50556079a1eac451080a13e425183d5100d10161ea86ca855707d40e884ab119e30442858b3b18860aac31c84731be9079e22881d104ae12ac3fd84f9102e142c39a84ad07360c442b581e7027e050c587436984ba07d41868901076a0bd414a8293002a091c2d28d51043e357c0ba812f026200ec071830d002a07341b48d53126e0f1628982a086d324046d38061086210cc28786d1075e12b425e83630a520f4418181e706d20f14202879b0f7a1efc5108714880b04740c385b90cbe26ec47e88f507b610421e2c35b0b061444621870b0a161c1c5e28bb704c22f9a1b4c369023a1ee423987ba86d316dc323836911da23e41f0852307890da62db85df08e621e441884051219079e1e9811d0b6e177c2f681e706d21d9c41284a710d90da62bd835b12be1c2a0f3c86b11aa208c34588d2809b0974116830d1202369c14a829300c20734123804d074e00540e882a106d212ec403404d845a076c0fa81d1086210cc0f384d50f6a136c25e83af073604040ba814f0c920c0c19681d107a6095c25583110ff612dc220804c8df3230c37c49418f9a216c140883c9187230c606821b16711ba60df8a5a8dc3045428b89411b791b5e49d8cec8d3f258424d42ed835615dc29781ab035219ec2bb801700321b82173c96505da0b9c65241fd8d3e08540fe8b5c8d3f2e040fd8c628117022c36b42ad855a0bb434f43b385920b441d9411382261ba24b3c1890641258e240894a8dd302dc66c42ad8dd22ae2063c0c70559258667b82ae821b05ec086495f8a221d924adc98307692556101821b16b525460c08712929f06240c18700929b2ae40de8bcc929711247068cea929308a46fe822e80b7006402d49458aee237a2e1c5c319dd1a7652f81bd1609051e0a3869c92872f4c2858c7892830f3c0be43d787ae090a437cd090fa706ec3e944f789ee06fc52e405b802e04ec02d462f801e18ba3ccc16f1a8513de52f81b9162107ce06c81f289e3093c3cc441f89ee107c27847a7957e06f45e843e587ca1dc23c8c3730f4e09543c845c38b862f941078c188ec71d8c5e5485f81b207c23fdcb3b18610dee1bd83408557202c394835b101d0136155850b0c022e740268bdc896f05fc08f85b70bda191c3fd84b710de0a0442f46398eaa0f9c31c44c9822a132449a4915840a316a31acc41036a2fd22c6c9150b1a142c31a489d87b60f9c44e493f827e2cf2493cc5d040a2dea041c50b124e37845848b4b0572020c0da8c3a919f30442858c8f16f20e0464548c38432346237cc6f917c11fee46e87fb0d42233a45fcc4517e51d7e654850b18110d3e461834f0efa0d4c45f434f869e0d6c3af4869820621a246bcc0f167a0e1c60c47fd8ffa2f02026c58b0099186e5a681b51671082630d82088af7160c2bd88d6927b24f4591814315fd24f60a2813f170915ae5838bbd166a2f6c2b58be6924f249c6754911967a2e0c5ca891116f914c636c835b0a6124ee1b683b491871e0447c8351118524e601a8d66926f04441d582f5075d24d667082f51b7915ae0a0856a879f0f3c25c40dd95ca036606e80d902f922be351847708e6210a3fbc587115d1cd650c86ca84af1fe4390835b0fed03fe1c680fe8193095c0648735069e1ce2499c20304322f02385c11d030e283236cc7150db21c2a493c037124d24be64b8b27027e2e32496c1ad05f124ae70181f28137) (ReplayFast.packedGroup 6 0xd7c08d412d8a0607bc1a783ed070d04361168015021a0bcc238410d86f60d0c0f480828047029c0e681d100be0054117822901aa04b415b831902b20d2c6658ccd012a22e401183d70e7a09cc6c0810d129210c40d58dd6821b12a425281e5034e0432139cc7d19063214643837f0a0504b6053822f00be1d7a053c1cd03a2017c15882b7014e0a4c68f868b00fa04b4371863108021d5c1398386814f0ac415b81d1014e01f40c5868a814f017c32886ff0d46347c05383730af90ac60e8805f05be00943af86510dfe10643c987c906e61b740f682b1127915f664286eb04e512be64e86f7193d0c56150831487af15f42158d46821b04341eb42cb8152281202fcd9500bd0a861658738834f069c150411b895e1e2436c879f08e61e1c08d87d48ad709643d84159856e2b8a04fc71d0fb20d6c3eb405f80be0bc417a81ad004a29ca02fc1cd03a212a4252805f013e00542c682b706320ed4571856b04b60a5437381588b1b017c04f8025045e354417d44af901612bc394456b82ea05ec2c641ef8fde07bc1ad871e8acb07b40a2814315f50a9e6f583e907b6176a02fc3b5013e0054054818b054e009412d82f705e20adc6658ccd02aa017c287c295079d0a9e0c580a9076a027c00a816b0ace08bc0798ccd054e05541a68d1c82ab1a040aa43c5858e0bea1afc6c3125d07b65b48c7102822c6a04fc09f05ee0bc46ca8015076a07b42558651076a07341e2825d06be36f411b813304121dc21e2c6ff0d4609cc053837310c50b360c6815483db36bc23180d112160f141d740c781a20eba04fc0251a5e031c01282df013e1a8c053837303da032403e8025002a05ac2b482cd12021de401d8738859b00943b2409f818e01f401281f9039a031c0b5809f0aca23044ad81ad10e1027e06a809e83db2f442858c76813f027c2b581ec818f009469780250dfe1a8c0e881cd05be029c1b986d3004a1a8c05383730d3612ac16f876508e61cec429881510b6061405682cd1b4e20ec44586b3054a06942de813f018e30a2166c73b030a12ac42d885305ea018435186510a1e0b3401082790cbe1b5c2dc8d73109d029e2398796808b029c02247a9821a090236fc6df05f51e7e0c3894e8ec7332c66687c102a91bfe3b187490f3e1bfc59a479f841e08345a147638ec6240c5ec821b16650f0e01883c28ee31a8c37782cc8ecb22f453942fd916e0bf23afc2f9060201546af47498422082c1098b8083fb07f451e46eb990e31bc10d8b708da72dbc6408bd10da631da318c6eb0c6227bc59e445f88be2a62390cc55198e32e42f48c6a8def0dfc64d46e798b2079c11642c9859212ec1a0412d83a2055c10482730dc604b45958b93027e143a096c2ab04e63272078c1f5056e07340e8845301e233346658095117215f43734095825a0252375cb7d0dee2f9230ac7210c2a210a36fc1af0d4d160e0d685828d871b7c3754387972633241c38cc48afb38d4098857c8a231444361415982b20eba09bc177068e04da39cc083068d1cde5bc821d19211cce284810313111c86390873b06ae214a390c35906aa1ce218ac02301060c52381cbe1028a2c2a371ccbf0df209ca24ec1710939016e02d8d148d171a2c0ab435f86be097202cc05901711b7e0a1814516011b6e493821703fe2d8236cc473101112be0c487f1095e203a368c06b0a01143e3e5871b06b61f32139c2730a1d1b0e3b2877d07c21dc228fc5810a3d1a2e07d80d302a918d6015803514cd135e26b88948c431cd427f461f846e08222c1c343068202dc54b457d9a8e38d421886e28a9708e411d826f0c7605f22a4c2190a7306f40da8aa488bf187c29c8203096e06e45cc4385836a29a21a9c20116710ce656881bd17c109de5a781a884af1b643d483530f7102d63c4857d0b0623f2041c0b50d85013602b8346804b09dc0268025095613f418b825b035611c2012c4a3009a09dc22f82fb05be074427e8225008a073422884f903ea379c3a68295035a1b2c149825b0e6a095c19682cb06720ed419d84070106238454c8025150a1ffc0128a6714f62a2c09f83850f85020e54c84430105117e22f84a39b2a0ee222fc2770a961524026801505f6117c2518735058e36541da450d90e621ec28688ea85a30b44403461f953214e425e46158e660d6c420436986d2328a2d2cb99037229fa2cec21704322e1a00ec01100390d7e1da84f3080236f204cc1b5153500965818b97004a02ec1af859d0131140e45985028b1b025408844ef889a13bc675457b94e206f445f42898c2a0a222b5c4d9118109be0be826f10bd15063fc83590e4114e60ff8219037a2ad213bcd9504ed148e5cd8aa08a272c1c05d8be08a1f21243e483eb0956213226bc3dd111913563cf806b0e9113264b4891284eb159c0ac413384f23404099427384e60fa41f384ab0fa109ce3e583ed0956215a099c27504e6135c09944b986b623d2202c80d07c2200a13bc04d05260a5413b825b080a12ac2388465835619ec0d48af108ca0f342188539001e00646b5440584ee096c0fa8295052601341da83cf097207441dc82df1542101425e83891afd12e613b8293052a096c1da83cf07720b7c0fa804d03a212ac25c84c8879f06b40d5867b15e211940ba8177079e0eba25cca991542101426a44018a263402166c8530f9a))))) (q (q (q (ReplayFast.packedGroup 6 0x18ec042850b18622d2c0198ceb0ba617e43d080df050a050c62140df83ea15bc0198ceb0ba233d42e9866d0baa16cc12f826101be08846f281f3187a192426183ff09da339465640df836a308a042c2930d021b1c0bb81cb0d0e096c6d3807b05ee008c2b782f505be0c3448081f50c760a54042825f015204ec6678461074e037c0728baf165e2eb45d580cb01de2eda072c0e504c230c461b81a7090212fc01a84ba81cb15bc5988bc70b1a2efa06fcc33176609845e040858d02072c14986c70d0e096c6d3807b05ee008c17a82df061a240431d827902ee008c16f825b01521a7c09d8ccf01ca021406f8d951822140a072c5bd055e00d40728bf9097e1e72157cb41165a12fc2be427984f204bc34f83311b2a102c15784bf05322fdc01a8b3e866309e42b78d9508160abc25f829917ee152c5db42af80be306a042c56f010a0abc300867106622ee46998c0286632ec4198469f9626186c5d98c0b006a1204372868e8d37063c27e46878d021a1c6ca82930d8e05dc03d82f5052a097437083b48d0f0a4c34086c7007201cc03d830d002a15cc6ca868712ba0972343c573007223a449b83b48d07008c0e9468180f60bdc011832a8c77128c01d82f70bc2008c6a8814b0655164617f859080bf017c48787550fd62342305ca190d9913ee04581c8888f080410182d084e705fc4d041d98ed223641ad88d4834307fc0d041a784e6069c5bc803d166a06d46aa8b48834f18ec5bf8b7b088e2bf42f5860519ea182c2eb84bf034e29bc0ec8053166a35b420e81bb03ea14ec5b48d151b4e109c218823709f60822223c63b16fe2dec25f82e9088e2cd445d860519ea33ec0e58b588c7712e413941f7841607dc1068b308c73010c01f832a8ac315845e9461f9b160bea215c2db085637722f8c5090a3d17ae22086ba89b7120425d43bf89b60efa041c083068517a63c2806b0e351786149804a8bbb041443445db996214fc659414f8316053a2dfc185030e1c92222c387071a0e0466343ff8a7e11141ff45bd8fb61f622d8c53f088a12042f58675038f19c42f381c68b43098409c41c7898e071a11ec23d0cf5167e4ce85e08b3b17c40dc8db6891310e42d084890aa1165e3368682854308dc2d84003800633aa00dc01b0541119e1f384668a6715cc299456580ae3452291c2470b8102e60c180b889b3148c54c44bb888e1a7a150c00f054109be26c826e893b06fc42e4467830e0c82197c49d1b690b9623382e5065d119e44d8bfc83db15940f68b1f027e2dca1ddc1f507e901d601e82f700e90c763d1870906b61e92164c2c909760d04233847085930b2403d42d1971e2d0c16881bd14f10b461688b8705d22d0c28581b503762d4c5bb80530c3e06a216cc3bb05b10b467138a79168606d45a9831d1729044608882d085330a646fa43e587d60f92250c1cb1b020722077c143071600d425080ee867f0cfc17c458d806a152a06cc68701b115f640d81a510c115de2408d0319f515b672186fe8a9712041984535848e222a11fc56d0ace15dc11f45338ace08ec37a43e386ae14ca1e3c10502fe0f8c1e380e90b7d14ce2c0806f0d52372a27ac4550b21132e2658c25036a2f22265cbc9037a2ad4029807b05be2f246af8073041200f42858c6485d7111c175869e8973008c03d409d810217742cf8cf51a72027414085ea896f12a419544af888e0ba425f8532875725545258b7681430eac00a80a102a112a625580a902ae1dd402180a90b3636b41938df303a5112e2ce844a894f00543b14491974a30ba06cc54b01b10cc625f82e90d3d0a7e14f833088db124423643c7824e0f1a24ec66102ce34aa236c3b1058e11b424e834689230b1c2b485730762211a232c4ab0655116e22c845a847f08fc0d54451863e154a225c73717b5108629e88948833114c0124405876a2d8c1dc4271897e305a047c08f0c76124413844019b22224a1b6c36d19d90f5e1f188f28787112c65a439b88aa0b6a1a9c25f134d07960f288628697109c27a42e788aa1d32168c275075d091650e8244856312dc0ff82191569056648a8bda821f0ab44ca821305cd03fe22280fe81f71b6c5e0835317c1031e2848740817305fc4a840878eb2043a02dc087017100b607d8dd9018d008e00a81cd03a2056425584a9004a0c6415b80231bce13f418b84f9044a00b469a815705620a4c14a873500b6046c0398470856305642558023004a12a427c8de706320bdc17882951b2a1cd41cd86b084e729bc0d3c1bd1669066e1e1853482b3069c0fa81d1039a00540118451095609cc18c82b7062e13e46f381cf09961ea40d58a7311160bdc0cd84a71bae00bc0ac42738956008c22881a709f2379c0e784cb044e34bc3af83b50eca00ec4be807283d31e9c0df81bb151107960df81bb151d069e25584fd0045066e58c8b17165217a4592415998de321458e8c5118f610846414155895613f20a9c3db07ce12e2096c04315c5046e05b873c821b015c0d440f189760b4205ac4070169029e0cd86fc812b0a6c2cb405f8e9618e420240238046029c24a805f095612a40e881cd004a096c18c8d1f052a0a4c232810d043e02546a88470812b0c6415b81f5039a07442558015199633340a980f102aa025439e88b90a061d741a783d7095e1394390410d856e1944373810d025a) (ReplayFast.packedGroup 6 0x236c2038503086e23343d6876700d60f740c483ff0cbe196c2dc864711b20964301811f1ae621b408081611192145c690836319f109ce081823483bb364c0ee88d284a30af436841dd8ece0d5c44881958152008c25b417f83ea1eb446c86f10de6234c0a3802110fa197c0f185b910da17cc128827303b618920bcc40b004a350a0b7c07d0b2600c20b6c2c706220dd205ec0ad017905961ea87ad074a1fe40bf8d2f1a861d9c469816d02de02b403588d904b216041f1803b066a22441d388b10a2e33b469088591a0101de0c88195178100966ca802307720594012830b00ee2ba20b2c4b900ee1a9a0a2c6cb09fd01de0118076816f02a403e407788320094255831f06320d242c18077146207743ff8a99028a0aec03a854102ca0f9c1ab872a80ef0d242c1834306ea02dc665817900ee2a82183c53b060d02e605c85be88571354038806f0e190e2e0d4805707150d761ae875088130884070434186360d0213fc4eb0a4a09fc48e43ff87ba259a1fecd6101bd07ae21981eb03910c96192835706b21ee2192c71506aa1c4a046c08d06490fee0dd86e887f303546d7437984a21cca107c55b0d4507f610781fc81b7036c1bc41678ed60f5208cc35b0232059c35f4205840a2aba1fbc4fd09950fce6dc8d6308210fc601281d287df2d2c10b8c30852f159c14b43ab853610fc33c4203840616c20a5c14b0ccd08f6128892282eb05d411e420f841e0eaa014c03700510f9622a89e28037006400d43cb844a01f41e0c3a509f9064e0c9857685d70a4c287402b80560baa1dec3110b050a6602f8490836f00c40dd81b7165905e60bc845d06b20a621d3cd2f076907ce0f9822c8677010c41c424582e20a5a10ac1150a2e0912109c21504262d02048c2b505f1020e00a8082802f00541e540118022005c00e833a811b0234048817c86f3182c1bc40db9396036a1c5c1ad15e20d1a1c3c2ff0c3e13f4267818f15450e0637f822f0c2901ce01e807286fb01ec17b803d1aaa30d2074c1ef01d2095a189c31306f50dae0d38c57042207ec5de427b84f6178c0eb436783921a0a1aec8a111490cc61dc803a860f13f44ed82d0841f083c10682d083db07b4308403b98de2f4c6838ac3060e0b7c01d8d5519e100ee5e98d07158600f401d8943042e00c2183cd0700f62b0a174c42309dd095e2988256806b00dc31a4027806a00cc01340e781ce0b8e03e81a685c3035410f8dae85af2bbc0de8c0c801707d400586fe85ab06f456c41dd835a2a820e8c21704320b420cdc033042e381205ac0b5082905ce23988fa80632dbc01882e116d500c60188b75033629b40e681d116ae05cc57d4031897e07745ab803103962bea0eecb33006e113c0188afb03a2152c5ba41739666020422781dc806300c417485eb0c0a33d416a819b16ea05cc16b8b5716d233cc25d8919083a0b4423d8b6d0a76024c6d38d77039219541fa42e185aa00f46aa82d78d6e2d1a16aca6d037a2cca0f6c47f0c56187467a835d060e0f7424b419b83360b545b5419b83a22bec0e68b5701022ccc22182d703da066a16bc2e916dd0b560118da285a7062c6d042c1832e102211ac1a50cca157c11a42bf84b214243018103034a1d12159c3c11231000e10c844d098a0b841de86890d1a18cc2eb800306d5016e02b805a855f2cf41c78c18805300a46b4417982f20f943bb83df0ef90a8e0548d4a822f34043604007800e045a14ec007111109ee00385c8832f001c2cc414b800e171a0a0c0070cd5036660d838b1681035e27e8d93077101d603a88a30fc60fb444740758fce1f7c44a400b81b20822004c2f10d29001e19886ad00120154269800680130a7400486af05c601d42c58601001501d600482af0d5d002e00486af11761a12004c00b032e0022005c00705be0afc18f831b0c22161403a843a800f16b400386ab029616bc1fc83f7028a035c1f840078b5a1aac2d7814502960df4216827b0282002c00484cf1bba0a741718685029616bc1fe83fb089e22ec0cd8601000e0b020a0c14b0b5e0fe41fb84410d560e2c0a082a30565052e004814b05be1abc0cbcddf074d053610b89c68297052c2d786af0016055c3558141001211541fe83f907f60fdc0a682b7032e1fb4367880310020c441b38374832f1aac004845507fa0fec0c78de7085a0e043f4846d0fe505361fe83f907ee1f743f182d70fc1052e2d7800902961abc44283a682970a7435782bf0c261844329861d070e161435585ad07f20fdc0a2854307e501d630e85c480130b4c0cb85850d5601d400486af0c9e035e32986071c3a1a12004c6ab00ea065c2c282d3001216bc18d82d5087501d616980090b5e0dfc1c4838d085a1abc13d800b0d0a06f435683ef029605342da80748013065c16985850d561a1406b800b071a05042ff821d00110f5e178842a81af0f5c216853d01ae06f435643d78eda1aaa1d3c6ad066306f434240d781ae0fe41fb83ef1a7a04f40fa83f3066235b21c3c319108a10ea0cbc2d303a2065a198c5d70cad065e0e685af032e1a142d6802f0ac617542d189310d550abe17182be84f3167c332426190961d8446c413b91b20f5c40740ef9b1211a424440e5888a0e1c168837f1721037e61581bb036e2e82042c2930d021b1c0bb81cb0d0e096c6d3807b05ee008c2b782df03ea)) (q (ReplayFast.packedGroup 6 0x252c33a867703ea19a42c784c308f2138c30f8ada84d305041be82d4816f089405b4267928e06a211ec06b0479098601c82dd05f108f6197895881ff03fc44b888f07c2228a0f9c1f3114a09643d241f39b2a0cc40ccc02504c2229c11e819903e508f645287a5113e08f412d874f10ca01ac15f881c84c31e9411e800704b622943a788650af213940c2806b06f108f611e87e504c202a41dc890703e50986130800710861e9401282671bf234fc2a988a709d61d3c0358af284cf001c4bb88a484c308f41e087e4847b128c421874f000e03b409e823d1c5e1e9403d806b14e908f6421823d1c9a20fa11ec007108603b409e82e283db096c33d405f80be2a82096c12d045d03fe44e84d681c32f941be8a8301c22c1c5f0831f06362fa45f381ed05e203fa0f6c0e1160e2f9c0f681a709ea2fac1c6831f17d214f42288be106fa2a0c177889483db03845838be7063e2fa418d8be100820df454182ef01fe0f5c178800917c62fac228837f084103fe25f843d05de2f7c5ee872303da382a070c37d1506025c07080ff17d1038604b837d150612540dc8b9d047a2f7c07081d2847b2f841be8a8303722e7425f82ef012e144c3fa8bdd05e20174196836081ff07340e9802500c221d2070cb071be62f8428980e1035a2f72070c2ef097e018443a80e11c8a0cb422b40e197ce373c1848409077e03845f580ff034d08ae0128874840315b40e2410b821609e20fbc1cb065505960b2848a81cf33f407385d30846165a0f9c1f3031e229a0f9c8a511321d3c29d8d2f0f4a01ec40e824700d607cc432825b1086139c00384fd07c22bd20f9c06b030a040c0d28da91b8505d60ba808f02f90786148827a83930c9418e414180460c6400a8453004a1e540a08d95069212941c084d107b20dec1d982c882ab0ed401d4141804600940aa822b02820aa46ca8615003d0556012822702a905060128141038b0dac0fb8031042e08045dd41b384520e6c113416f804a2eec25c81bf14fd05961c783831711039e29f80e6829f0abc5fa40f78552007a06ec4e51b65034611c80dc819f0e940b7407795c601f202dc0f718b203446c64049819e078200fc01f02fe053c0248d610365012619c814f05c2053c1e582d706d200940248a8915da2ac4221805b02ca2aaa02dc2d71562131c012805b15da2a241b481cb14c6158c01785d109de33d4239841c80930b5c1b486a7037a1ff40128c0b0a7e2f0403b8203176606b41728bfd009211641d5847f03962ffc6f9891f04be3024196870305120b0a0a7c3fd03d1016e57688c715a1007e0bf81c500b61a9c0f4801f029e06b411f8293052a07240478af104b60e1a0e4c67b11be096c1a5414f83d208fc01286f905260a540998175045a022c0e581f311be05f40a78945085e334c2978537039107ce11686f9011e123c5598cd711c60c240e4c35f1b2a017c2f48aea803f1a9c00f842708aa06ac37c8adf115d007e0f486a7003e336c0078d150ea610bc07d81c903e608b445741f3801e2a5c01282950816205a02dc1c503d2071402d817e82cb12040b2405b8d4e016c099c23705260a541e6405b81f61a9c0d68339004a2ba40e986510636160c14982951b2a016c0f9825d07721a8c358838711561b8466b813308e625020f9c25b0772071e17586b0838b05fc0ca80df036702146254195807a35520bfcbf1037a06ec5898add18ee369c0d68d61010a096c11b82f90db622ba0b7c22309f905962638de3038e35e20b0cac9037a2f6207fc1f501fd057e1f384eb13a2119a0a0c45300460b6a093c3fb0d3904760148cea822f045c08e82d10432299a08ec21704362a4a08bc1a70366087454140f58066258a073c4490931009e0138b3681b7095c12c875c817b061405e40af86a62ab2050c25b03e500866868cea800f001c010884b0142236412a80db02de14b40128d28800f008442588d904aa02bc2c380a10ff22334093876703021eb42c9816f00d6009412e80e704fa21f4297855910aa045c1ea8291015a001c08288c90aba36f42b8899108ee2242057c0a10ff2008442588db0506039c3d640218042057c464810b11b2093c284828f023a236c2bc81f50ece02843fc81810de21eb403581c5015e35cc22c846f10fa16dc2f6863f0c8e367c1cf81db01ea0c2429088cd0282120c350415f8f5a05840af8d1e82c31d9c0358021023a236c46c80a10ff2234c0bf84dd0479057e1d884008043047446d88d901421fe43b386f110da1eb412d81e310fa0a040928525015e232467681db04ce17dc33180211a5e234a057c125051a096403585790302141c0828d730a5603e416085b708ee11ac23784df015602bc2fa829d012a1214134411d91b21d9c3d6806b023a21b40c788d3057e0f5208ec25b02c9036e050826109fa01f42c982d0814310043d6819511a61d9c0c281611a5e01ac12383d5015a03042d485b9023e0284081833310d902863b38185032a234c2c4806b02c20f5405680c10b5216e46978247031a04746b980e31192057c1d8846d0aba036c05041958ece06140b0819511b610dc46684130cc216ac1ea81dd815a1f3a0b0c76702c222441ab865911a505860ee88db0ece0f540b088d313fa1eb446488d9030a04142bc82591a5e01ac6b980f90b6e09842ef85ed04b608d4436416183ba) (q (ReplayFast.packedGroup 6 0x12638282050f3500b66de8ce1077201d416382f104ae059200ec1f509d202dc27e82d100fa101c064801d076a1c3c21b87111c6a048200ec0b701921c640c181f509d213f4168807d0b020074382824902d214242f8896b0e0e1a440ae85ed0466076c12e8048803b07d403e818b003a101c08a802d081a151432f87070c7a18b41c9836319c236f41dc82c700b100b628b840703ee095c0e482c70c7200b2064c183080e13a40c484110cbe18f4349839301920d8c239879b040e095c0e48d0b038d081e2748183016e07d427e8cc2838f11cc0c4818309d2071c3d9420589821e2a0e3c2550439060e05b83e708e61efa05bc0b707b603a2081c4730f0d03a635e84730f6d02de2c084e903ea040c206865f0c7a0e541548cc301d2148c2328c7f016e2e32081c103074a1e7a081c4070392095c2c084170552071c3af8b9281db160420384e903ea04f4076818307d201f420b82a90206095c0e48b93038f0ed403a83c4820707d4076813d01d301f45c640c9849617c2055c0c90cb202aa064c0ab031e032437780e881931a8c239800681570324351406380c602aa064c473000e032441d879702061a8c1038205038e160415289e510b60e943e640c98d461cec0e380070f2e03243e68593120a08ac32f40c9838e1a8c00382070192185439d818904260e9442d83e709ca26ec492821d0cbe1414427863d058e36ac08a83af00ea0d8c20282a90721084e1b98796840f071c351873b0f2e06241b9823c83fb01d403d40e980fa03a209ac31110b21534714813502da38220f2c3e9000d071e37788528327028c000414f80020516051807a81d3164c183885a81c305ec2b2824281bf1cec274877e81a305ec0684087814601d401180e1010e053c07480df042612fc00340e981461bec06f40878552007c179807501c2028c01180df03ea07f41098087097e001c1bb88d681bf01d4070856101bd03860dd80a281bf08bc35140a380ea00ea046c25909e1020e43d824d0f7901d625c82f70656240425c808505ea00e4054851b09a6013c03a81cd199e33fc697829880eb021428d80df0152240416581b71a5e03a202dc0a30119000e154801f00b60c6c020831f1b2a0d2404180a90006160c550862904f601d2041c31f040d016e18f82f7056a0bc4054805b1b2a0a54149808303de01dc0c9834f08a233fc01480e10289064e14186290192096c0e3408380820c6c15a8d9505e2020c0c9890b0769016e05482f105ee0c6c697805b03ca0d041a185690489079613e81e480b734bc020831f1b1233fc02d834102ff05fc281427d84fa140a074c0e90a050a3e0f98473115109ee13d835706b223e2146c7bf051303ac003427d83de0fb41a7427b8f020d543be427986b20d543bd417f81b603a401840299a22161c266802882cb05fc202816484eb07fc265426987721f4a0d0c1a11521084e3a48213183d068629f819b8a7212f20ccc8c505fd05361588004815702ac06040a18f6a028209cc1bd000902be2748447099501e60cc816a800701e41e8834880032afc0578ac904d22ae40a08ac7029a2af423f8ac5000a150c540819b0432348c01880031bda19d456080010c1a118c16c834c815f09a455c8141158e053455e8ac5000a02bc018819b150102be1348ab9028205341938ac7087a2af456280050a86072c55385a1015e04e20a6c005158a09a455c8141158e053401880430636297c21e84bf0dda19fc2eb82751592166c55681a1150109d61348ab902822b1c56284bf0dda19fc2eb8563150105360028ac504d22ae40a08ac7097e0c6c52f86ed0cfe175c0a68a8084d309a40fb8ac684d30aa45398269097e2afa134cab9150206b40028269083a33cc29d8ac9055a121c2854269957219f430482ad117508fe163825b0c6e0db2115c5b90ad503ee1a480fa843b16041f9415f81d6057a00ac429002905be0b78bc6841f07dc195400386fe000a00ac4330029081e27a8552840b25fc124835b041d07de0118205077207da102c0251a5d07de011807b004a21ba022c2b7008903be59e81b516a100d612d81a8805333fc0774027806a00a4013403383fe2d7a010c0330041005600a831281df00540774111802a04420e6c015062904de00a81368333005413a4193802a0dea0b5c015075903d600a84388043008448440e184b60bb203bc005037a038201fc03f00ed0126668816a806f06b41b64005950600140e5887515a2001401b81cd15b212fc53080490332192c0d68a98806f03d424a81f7000b2b4455480051596322401b822b15b212fc26d4005800a03d61158ad8800b2aa456884bf000a21d41e5820501ea069a002c44315522b4425f8a990902126c33a86770b1e2b6c002819308b206b4566419395a212fc23c829f05be22b432583a315a500162218481093619fc2eb85ff034e147455b82e1040e2abc4b184c708d600140c941ed852607b20c8c02502eb074c086c23f04b60a4c14a810d15e205d2024c02f08860df413481bd097e21d454c81ad159a0acc567819109022aa46f9825f040a33ac2e785d10bce33d420e853b00922b6c1878ad680930df422a82e71bce2abc0248ad2840b0df41038adb07960b9c10281a6840f07d41be821d040e069c1fc8aae832306f416f8a99035a2b3422c829b097e00bc22181911242) (ReplayFast.packedGroup 6 0x101c00981c900ea101c12b8ae7039101662038013039201d412b84730006001c1da801d01d202ac1c5819101c1004e239840704b211dc0f980130076053c0de814503ee2f5c3b282f1076a2f3c1cb82c50c2233d424e86ed1795004e045847308ee07cc04f8085002606b417d8003032200ae0048112802711cc23b81f30116027c042800b080e07dc07f801305f6000c03b87ff03a60ed4548809b0386104432d80e90bbe360c3ad4013852611dc0f982f1057a021400581f7152200ac15f85010e861dbc009811500b5004e15e85010ede0b1c00582bf0e8602ec009801900b20852015c1bd037235fc015861908fa11fc0598d050bca0cda05dc2bd010a0afc28087430ede096c1678009008a201204fc473001607dc0cc8061057e1d0c12d810e8117002c239847703e60964035814f057e0d442c080ff00921044385865f0cc216e42d5811f017a040404b82890156096c341896f10ce0e2c149808b01d2021400a404980920e9421b80ba8093030c0f2840703de1f5412d80ab00921934408800704fe027a061c2a7000d02461d280910e4d01be12d8399029e068c0378d0503e603843ad40bb82a6001a01bc25b006e0e62046c0c3011a000405d806b04ae13dc0aa80e107150236061800b01a602340f180ad01b6060406b80ed096203e43dd8d5711020384002812511ce0a04082817303c2012413288ef078e076207cc47301db23dc12c87b881af02340f180db06b6035c12c879d014a03864c182c7077a0db2052c35b0d8a1b240fa87b3028e1efc05287b70c820f4a06bc08d03c6036c0fb87bd110601ac002828111fa012411f88f303b223ac29383c6818707dc051830d01b6023406180d381560dcc12a87bd06b61eea061c1d303c60d9c6f98ab3085e0d140b8829701c10236041835b011902461ef80fa8017002c0488d9510610246005878f0122030c41b83a50f8e034c1ef8d110a5a20b2069c06b0016035c41940c383ee0244005883306b61e3c03580f91a4e030c35f865b012e058c410864701da0c0c18880d281f3002c1f583dd0f8e10dc41640d3879220b2048c72f0017002c2398102801711cc005407980ea0c34163803d00e605ac2b9801a8017034c396878d105e04d40c482590b020cd40c9881f00160c3403a8015105235cc07c85b70b7218fc32f8dc91ade0dfc1ea4015858e0be400a8091056e01e2005c78d105e1cb4005882904a21ac2005c295052603a41e7825b0015034e0c7811901a602ac12a812109ce11cc396878d030a03e441489fd026b03dc0f94121831e11cc41a40d39a5e096c32c818f08e61e3441a87c501a6206208cc57f0af220d2005c1f7001634bc08c812100ea29cc0d684fd06960ed40d5840b08690486055803b04a609543c741198156170c00480b6801707dc087800b035a044c00482fe822704cc0d68295052602ac0fb88e504120d2c27e869b04ba0ed42b28cff0dc1043e0558901073a01d431888e51c86102c27e400b852607dc2388009021e0e9405486d502a2221c27e81d30aea002a087c1f71522059c2388009021e040c1c28a66821f12fc30d41038e5a01ac3c640ff8312061c01640d782320f52069c73107a9020e0418259049e1e6a062c367125610bc68a89828127068454c406d88e63562004c07d001207dc0a440098126000c17880c505b6109c004807d1b5e0c9c0c686730aa90026154801f01260bc406283f900860024001877901560d24193831103921dd40a6832301fe01b4288409380fa02a40c5809300861a2a049c09300ea0bea049c07d0126000c6d780d3059a0ee2049c0d7004a02a41f883290926024c25040d780f60e9406b80ab021e0a3c3c8800102c213ac21540f79b2a01c623b80f680df01bc038802c81f71dcc68840f788ea03d606e81f711ee20cc3bf80ad00de062406085ab0cc202d420785870aa214b447983df074a203a078c1bb129903b64fa801e81d30b1c45a8015022603c417d82b5056e03d4088837110090236046892881c708a40fc80aa81bb09e447b83570efd032610881a6818b050407b40a1844e0714055400b816e0a54149800b014202aa02ec34900ba03ec26440b78dfe08bc05540af83c602aa024c1f7009102960c781f704ae01266ce8134805b1c542398716803b00b400e84730f650076274802d009202941b1801d06ee02dc05781890a0e098c10e892506b60f6c07487be815f02bc38740b783ea07ec29183f6815f141c28f86970cc619141b2839f01d205744928718814b01242c080a5015e062405b8d3b1ade23fc1ed87b6815f00b438780a5080e0ed400e80e30b0213a40fa82551b721a5c322836501d213f407240a58cbe1a4c239802d09d21ecc12a80c4805b00b41d2804981da040a016c0ed009200b43c384c10f0500b601680a503ea1a6400e80e305a50296274804903ea13f400e80e3099602bc0fd80a508e60a32024c02d06c607d427e801d01c6101c274871907ce012432f865d0c7a19bc1c882a9019203740b683b90392183a06ec40704ae1be2064c7151a021c4405780dc80931c641f38715005a0d8c0fa84fd003a038c2c08407064210340ad8257039205b46808711015e33e42fe80dc805b07d427e801d01c603b420384e9005a012412585f10d2e198c05b87190e0205a41698706816f062469d89bb0f7d)))) (q (q (ReplayFast.packedGroup 6 0x5ec12f847b09f5008601080ab00520014004875e804302ac01d80211b1613f42668d108053005c01680a101c60e6c014402d805a00bc0fa80a9002e001c07b803b0a160a4c14a825b006e011c0f681ad15e20bb40bb828f068e010468f805d044a176a020c25b052a0a4c1e783b6806f07cc0018d1f003e11cc1ae402f805a02ac054807d000900b600b802d005e07d40d98037002900be01680128003001c0dd81bd000100b60e980f7008200b40fa850b021a011a016c1d3008203dc08681f5000e0a5401d87ff152200bc6b685d50ba617442d185f919ea00b401cc22508aa00e415c813f00fe0a14145825f0a762acc40b402d807607cc239802c808302ac0028009000e005c0de85cc800b06f4002403d804200ea016c0071522066c04982e91a45006e67f8d45003604da002c017000e001410b81ff14d5008600b821904e9005e01684d1002e0082016c017005a0fe400b80ab03a200ea010cd8b0059005e0168007002e000c010822108aa29cc019c1ad0b2100860168033043e005c18f844303ea001c0e5813300722a4404980210c4d00ce00b802d00820a8c05b401783ea001c0fb8017043e08840c88af7088633ac01d803901261ffc2e9813f0805005e016803309a2115400b84a909f1005e111800714e606b4016845509a234bc00381cf1a8607a40b8801702fd00ce0168007024e00bc539803b03ee074c0fa80b70886035467585d30bf204b409e828504be00cc4a4892b086237c201dc007027100e60038038806f03dc285402d805a00a401d8133015600dc01e80cf1c5d011e0de8007013100f60038548807700a4099802d0156001c01b8217007306f41c24037800e2a62016c029004a07d4110821f04b604cc00383c3023a174c2fc866d004e2a64548809303360a1c12f8de50af6039c239841e805300b4009c0070052004a016cd2f00e200b2019c86f0063062c69783b5084a04c401b402d83ea142c00a4029801221ba009c0070156004c018821710e9005600380f08027082c0644007800e01ec0fe8015032a01cc02382a9003e00f4179801303ea0c3401485e1036a116c01182df162a311c62784bf138e0acc017894b0b9e312423d81d30b160d9c1358df7123d00a60fe8015032a30b200ac07b0046001c19540138156004c00a8029073a112a014c39d002a02ac0e8837c802b02ac0fe8901002a06546d7837d042e03ba00ac39d00c200540dd814e802b004c055890107de0a8400a821702b1005601981a6802702ac0ce819f00f6240400380610552004c105821703fe053c14a8293073a074400a836f0a6603447218683003b07f403d826d04d615c40be833f146a012a00ac29500f6008c16f8901061a304c02981b1054215c457c8b65067a181404e8b55011e35ec6bb8d4507e9004e15481fd002606b461a401380f607f417c400780c206ec03d819300ea001c14a84d30a36015417c802506360ad408d80290e6a13e2003c4d3009e06ec030807b03260a4c03a80390152001c05586a50c61001e0dd806100f6064c05484d3009e0a4c0e5851900c2064c12d80751a3e002c01c85e10246134c02a8051045a0a440f383a901ca0f4c00380b90bba047c16085b7015a177c2f687690e7e031c687400d801a1ef4006877f001602b4009800d052203fc20388eb01ea04140f98015048e0dcc04181e31106007440783a511fa10dc00388f308ce04a40a5401d815a0a4407f8407024a065c2d381dd017a025c04640158026101c00680f503e623ac082800b015a01ac0fb80ff029e047c2db85bb0b72177c2f685ab0cbe08d40ee80bd012e01240e98d6f0386155c0eb4013802a004c006800b03ee03fc3bf81dd0b52169c2d585ef0bbe198400e8517016a103c67f87f7074a04ea00ec77f010609cc43d4015801a101c3ae80dd06ba0b1c45a80150026003420380dd06ba1d7400e8075071603a200ec40701ba0d7400380750efe01ac3ae823100b6038402480ab001203ac53b40138f7a003600580ff0b0211cc00984150cbe196c33085ef0d26177c2d58135001a00b436486c5015a018c05f80c100ce00ec003801d015601643d5805b01061e6c0d282350be219940ea810708de11ac27084b30919016e12d80e080b3341441581a307321e6a01dc02d01fe160420a86610b5602b40608067017e018c16f865b0bbe1ecc0dc8d050cca075425984b5010206fc28386c50d9203fc2c084150cbe190c0fb895309ba10fc01d84df0aa61efa01dc5cb012a165408483a0801b11cc09a82df01fe004c2c084150cc216ac32d85df0cbe190c005825903ba1ae435a803b0ede02244a985470a9e269406684c5087e01a403281b908d6341416180950c2e12cc058800c8077004c2ce8473001603fc2c084150cc216ac0ee874304b2196c31185df0cbe18f401d805b1b7a001c1b1805880b701bc00540598156037c075815f072602443c0403b857a11dc0ef81f3058e1d6a009c4730016101c009802d0392095c02c805b056e001c01d801d048e02ac0cc890104b601e40e6850d0f361ecc25681a50215016e02c8013080e0c9412b8473001600ec02d8077003a001a03bc25b0155016e3cd825d071606940fa8ba30a16310201dc059002600b42038257039211cc003803b0106034c6d581e30f661e7432080a50f6e10dc3c3405980b2) (ReplayFast.packedGroup 5 0x3610481330019002e1808003000a07d414980110016215422a874d08360d9a005c1f505260044005800d1bf2010c053845e801706b417f400385be00140fa800b0026002400a8003004e005c27e853b00022a446bf868f0902006a00bc1f50012003200ac013000a07d4004800b05be2bdc00a801709fa21540c783b5000214ec149800503ea09742798239152235fc34784810c4e34a40bc8cd304dd005e00281f500260024005800c802b004c00281f50012002c00a801705ce003200bc2f1052a07d4004820908aa0f9442a83b50c420adc45a8110802b07d4004869b0019004e0058470801b000454c8117033606e410d8b2c801700140fa802b000a0c1400281f504ba08dc4724005815600140fe80f70016004c0f9800d01520642009c00503fa002c09e80ab01ee0a4c0098a91153218a414585fb0c1202a400081570ffe03cc19e84a705e235fa009c00503fa02ac12d81af002605d2005c0ab000a07f407b801503e6002c006ca91097e1a9a005c0f703e6002c258825b048e068c0d7803515e2003402b85d9068e177c68286650e8d00560008005015607f407b825b004208841128017000615bc01386df05f600540d78d7f097e136c00dc1cb0c4d005e00281fd1b2a02ac01082250442074c0c886a709b207bc1958327008a0bc400b8df30926006a00ac00117d2306c5fc8b4102de036400a40218002001405581fd04b6154c00b86df05f606bc54886291542066c6bf8389095d005e00280ab03fa0aa40018d95003e06441da862900be05b41a740158196050c49c401380060bea006c00103e601b40e0400784e2301a002c0ab000a001c00981cb0156096c006820e802702ac002825b000e01ec006826103a50036000800b0552347c00f8ba304e206940068876800f014c01a40058156001c00080ab000a089410f801315222a6431385a50406066a009c0050156074c054862f006900160558007000202ac0028221002625ec013825b002a35fc5488627090218a434740159a3e09dc0d48af1035a013402e401383a60aa407b8199006d0016055822d026611c2000c005004a0002003c10d08e10016003802905be005c0028a73002607d4285801500060ad40194005804200a416f800503ea142c023800711790016055803d07960012010c0170052000c0038198802f00840e9800714e634bc4378017076a0c9c676838b123d008601482df004207d428581d3021a011c01081d3021a001c3ff81f5000e04345488d6d0ba233d42e985f90baa168c54c8293052a00bc049802d027a0a2a017c1f5007100b60038a9108922a640fa8017045a024c19d8287093e)) (q (ReplayFast.packedGroup 4 0x74c17e80af018a0ed2005c003001a17040078087031635740548e130015003e001800d0b82003c2438010801f00340c58d5d0006170405b80a114e6134400780af1c2602a41b3400f8cf604bc133400d8006005404380a3001e008c480800d036e083429a400d9aee0eec205800c802b000c53981ad05f60044001800f08aa028426880148023000c05b400f8006003c03a8c2d002e02bc6d3400f800629cc0d682fb000634bc154800f002221ba007c2a9000634bc57881a9001e00640e6801a80230ed4008801b82fe007a00bc30d1aee146c21783668007008c001401583ea13fa009c0310155004602d80aa801307d4004400d83ea0802003c12d0155001611180aa8003000c03d80f7000607cc002818f07720002002c003051e00140fa8007001213f40064007800a07d427e809302660aaa000c001000d002e36a83668007000c03a800b00220982005c295052600140fa8003073a00440e98013001607d41ce807511c9004e480830d052a0a4c0fa82090a66097411c801d03d607c2008c00503ea000c1ce80750c6211543a688e4801724040688ae5047600747214003801600140fa800300220f0400b4011800a07d40058009052a0a4c001813304120d2c27e856512ae063c35e817d025614a41da88ab04b9002e00180a90015) (q (ReplayFast.packedGroup 2 0x7cc036814e8003009400040038016001403a8003014635846eb4005801600140048198800b00140c58023000606640098a73015219ec0d581d3085e238a002c00b1aa2002c182800b0006001c0028a730c5e34540d48515062e1e641204007800629cc0018d2f0016008c07180d50c5e00fc07e80070352) (ReplayFast.packedGroup 0 0xc03d800101ee00146978268800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19155 : (runProg 6 (evenMask 217) (s19155,get4 s19155 0) p19155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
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
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h20 h38 h44 h52 h76 h82 h84 h86 h88 h94 h96 h102 h104 h106 h110 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u86 Z1210 86) 88) 96)
  have u72 := (R u96 (R u88 (R u86 Z1222 86) 88) 96)
  have u120 := (R u96 (R u88 (R u86 Z1223 86) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s19155 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5179,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1294,Z6572,Z1294,Z1294⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7267 u44 44) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3632⟩,⟨⟨(R u1 Z200 1),(R Z5703 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1510,(R Z6752 u82 82),Z1510,Z1510⟩,⟨(R u49 Z2707 49),(R Z7672 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3823⟩,⟨⟨Z512,Z5922,Z512,Z512⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6894 u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,(R Z3016 u106 106),(R (R Z4733 u72 72) u76 76)⟩,⟨⟨(R u15 Z760 15),(R Z6195 u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2143,(R Z7127 u94 94),Z2143,Z2143⟩,(R u63 Z3270 63),(R (R Z4902 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5486 u87 87) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1318,(R Z6612 u44 44),Z1318,Z1318⟩,⟨(R u49 Z2514 49),Z7297,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3668⟩,⟨⟨(R u86 Z281 86),(R Z5784 u124 124),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6775 u110 110),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7729 u94 94) u110 110),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3878⟩,⟨⟨(R Z591 u44 44),Z6008,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R Z6985 u94 94) u104 104),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,(R u63 Z3126 63),(R (R Z4761 u72 72) u106 106)⟩,⟨⟨(R Z889 u22 22),(R Z6232 u82 82),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2214 u44 44),(R (R Z7181 u82 82) u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3376,(R Z5016 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5547,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1390 u95 95),(R Z6660 u110 110),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u52 (R u49 Z2544 49) 52),(R Z7357 u44 44),(R u52 (R u49 Z2544 49) 52),(R u52 (R u49 Z2544 49) 52)⟩,Z3718⟩,⟨⟨(R Z378 u24 24),(R (R Z5835 u120 120) u124 124),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1787,Z6823,Z1787,Z1787⟩,⟨(R Z2883 u24 24),(R (R Z7826 u44 44) u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,(R Z4102 u76 76)⟩,⟨⟨Z689,(R Z6075 u104 104),Z689,Z689⟩,⟨(R Z2024 u104 104),(R Z7051 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3196,(R Z4832 u72 72)⟩,⟨⟨(R (R u20 Z991 20) u24 24),(R Z6432 u44 44),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z2302,(R (R Z7220 u82 82) u104 104),Z2302,Z2302⟩,Z3452,(R Z5088 u87 87)⟩⟩,⟨⟨⟨Z141,(R Z5595 u120 120),Z141,Z141⟩,⟨Z1452,(R Z6720 u94 94),Z1452,Z1452⟩,⟨(R u113 Z2633 113),(R (R Z7584 u94 94) u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3761⟩,⟨⟨(R u65 Z452 65),(R Z5855 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1819,(R Z6843 u44 44),Z1819,Z1819⟩,Z2968,Z4454⟩,⟨⟨(R u15 Z731 15),Z6136,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z2053 u38 38),(R Z7100 u104 104),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u63 Z3242 63),(R (R Z4883 u72 72) u106 106)⟩,⟨⟨Z1260,(R (R Z6515 u44 44) u94 94),Z1260,Z1260⟩,⟨Z2354,(R (R (R Z7241 u82 82) u94 94) u104 104),Z2354,Z2354⟩,Z3539,Z5152⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5187 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1298,Z6580,Z1298,Z1298⟩,⟨Z2468,(R (R (R Z7274 u82 82) u104 104) u110 110),Z2468,Z2468⟩,Z3639⟩,⟨⟨(R u65 Z227 65),(R Z5765 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1525 u22 22),(R (R Z6757 u82 82) u104 104),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2727 113),(R (R Z7690 u94 94) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3842⟩,⟨⟨(R u15 Z525 15),(R Z5963 u82 82),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R Z1893 u38 38),(R Z6907 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u63 Z3025 63),(R (R Z4741 u72 72) u76 76)⟩,⟨⟨(R u15 Z767 15),(R Z6204 u82 82),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2153,(R Z7152 u104 104),Z2153,Z2153⟩,(R u127 (R u96 Z3300 96) 127),(R (R Z4952 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5496 u87 87) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1336 u82 82) u94 94),Z6627,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u113 Z2526 113),Z7333,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3690⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z5788 u124 124),(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1712,(R Z6782 u94 94),Z1712,Z1712⟩,⟨(R u102 (R u86 Z2798 86) 102),(R (R Z7750 u104 104) u110 110),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3885⟩,⟨⟨(R u15 Z634 15),(R Z6016 u110 110),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z7022 u44 44),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u127 Z3151 127),(R (R Z4766 u72 72) u124 124)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R Z6276 u44 44),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2237,(R Z7187 u82 82),Z2237,Z2237⟩,Z3394,(R Z5032 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5568 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1397,(R Z6683 u44 44),Z1397,Z1397⟩,⟨(R u49 Z2548 49),(R Z7372 u44 44),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3735⟩,⟨⟨(R u1 Z411 1),(R (R Z5840 u106 106) u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1797,Z6828,Z1797,Z1797⟩,⟨(R u49 Z2932 49),(R (R Z7845 u44 44) u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4111 u76 76) u120 120)⟩,⟨⟨Z695,(R Z6087 u110 110),Z695,Z695⟩,⟨Z2035,(R Z7057 u94 94),Z2035,Z2035⟩,Z3208,(R (R Z4861 u72 72) u106 106)⟩,⟨⟨(R Z1075 u87 87),(R Z6467 u104 104),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2319,(R Z7226 u82 82),Z2319,Z2319⟩,Z3464,(R Z5108 u106 106)⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z5632 u106 106),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1471,Z6732,Z1471,Z1471⟩,⟨(R Z2645 u116 116),(R Z7617 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3765⟩,⟨⟨Z472,Z5859,Z472,Z472⟩,⟨(R u52 Z1830 52),(R (R Z6864 u44 44) u104 104),(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z2981,Z4570⟩,⟨⟨(R u15 Z737 15),(R Z6144 u104 104),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2107,(R Z7107 u94 94),Z2107,Z2107⟩,(R u127 Z3250 127),(R (R (R Z4887 u72 72) u106 106) u124 124)⟩,⟨⟨Z1271,Z6535,Z1271,Z1271⟩,⟨Z2361,(R (R Z7246 u82 82) u94 94),Z2361,Z2361⟩,Z3557,(R Z5165 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5191 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1302,(R Z6588 u110 110),Z1302,Z1302⟩,⟨(R Z2477 u44 44),(R (R Z7279 u82 82) u110 110),(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3645⟩,⟨⟨(R u65 Z238 65),(R (R Z5771 u106 106) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6762 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2744 113),(R Z7696 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3858⟩,⟨⟨(R u79 Z555 79),(R Z5987 u94 94),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u102 Z1899 102),Z6920,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z3057 127),(R (R Z4746 u72 72) u76 76)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6212 u82 82),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2157 u44 44),(R Z7158 u44 44),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3322,(R Z4969 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5504 u87 87) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1341,(R (R Z6636 u44 44) u104 104),Z1341,Z1341⟩,⟨(R u113 Z2531 113),(R Z7343 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3696⟩,⟨⟨(R u15 Z314 15),(R (R Z5820 u106 106) u120 120),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1736,(R Z6811 u104 104),Z1736,Z1736⟩,⟨(R u63 Z2815 63),(R Z7761 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4002 u72 72)⟩,⟨⟨(R u79 Z648 79),Z6032,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1983,(R Z7040 u82 82),Z1983,Z1983⟩,(R u127 Z3162 127),(R Z4813 u72 72)⟩,⟨⟨(R Z969 u87 87),Z6312,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2273,(R Z7194 u82 82),Z2273,Z2273⟩,Z3417,(R Z5042 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5579 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1404,(R Z6695 u110 110),Z1404,Z1404⟩,⟨(R u113 Z2572 113),(R Z7429 u44 44),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3745⟩,⟨⟨(R u65 Z434 65),(R Z5846 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1808,(R (R Z6832 u94 94) u104 104),Z1808,Z1808⟩,(R u113 Z2947 113),(R Z4178 u120 120)⟩,⟨⟨(R Z719 u110 110),(R Z6104 u82 82),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z2039,(R Z7063 u44 44),Z2039,Z2039⟩,(R (R Z3227 u94 94) u110 110),(R (R Z4866 u72 72) u124 124)⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R Z6496 u94 94),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2342 u110 110),(R (R Z7231 u82 82) u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3491,Z5114⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5638,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1493,Z6738,Z1493,Z1493⟩,⟨(R u52 Z2664 52),(R (R Z7639 u94 94) u110 110),(R u52 Z2664 52),(R u52 Z2664 52)⟩,Z3794⟩,⟨⟨Z491,Z5865,Z491,Z491⟩,⟨Z1846,Z6873,Z1846,Z1846⟩,Z2988,(R (R Z4661 u106 106) u120 120)⟩,⟨⟨(R u79 Z744 79),(R Z6155 u110 110),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2125,(R Z7113 u44 44),Z2125,Z2125⟩,(R u127 Z3255 127),(R Z4894 u72 72)⟩,⟨⟨Z1286,Z6547,Z1286,Z1286⟩,⟨(R Z2370 u38 38),(R (R Z7250 u82 82) u104 104),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3578,(R Z5170 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5440 u87 87) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1306,(R Z6604 u104 104),Z1306,Z1306⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z7286 u44 44) u82 82),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3661⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z5780 u120 120),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6768 u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2775 u22 22),(R (R Z7717 u94 94) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3866⟩,⟨⟨(R Z587 u44 44),Z6000,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u102 Z1956 102),(R Z6966 u44 44),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u52 Z3073 52),(R (R Z4750 u72 72) u76 76)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6220 u82 82) u110 110),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2203,(R Z7175 u82 82),Z2203,Z2203⟩,Z3327,(R Z4987 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5517,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1370,(R Z6651 u104 104),Z1370,Z1370⟩,⟨(R u113 Z2540 113),(R Z7352 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3703⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5829 u120 120),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u102 Z1757 102),Z6819,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u127 Z2846 127),(R Z7811 u44 44),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R (R Z4039 u72 72) u120 120)⟩,⟨⟨(R u79 Z660 79),(R Z6059 u94 94),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2015,(R (R Z7046 u82 82) u104 104),Z2015,Z2015⟩,Z3175,(R Z4822 u72 72)⟩,⟨⟨(R u52 (R u20 Z980 20) 52),Z6343,(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z7200 u82 82),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3434,(R (R Z5051 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5584 u120 120) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1414 20),Z6713,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u52 (R u49 Z2597 49) 52),Z7577,(R u52 (R u49 Z2597 49) 52),(R u52 (R u49 Z2597 49) 52)⟩,Z3756⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5850 u106 106) u120 120) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1814,(R Z6837 u94 94),Z1814,Z1814⟩,(R u113 Z2956 113),Z4406⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R Z6128 u94 94),(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨Z2049,(R Z7071 u94 94),Z2049,Z2049⟩,(R u63 Z3235 63),(R Z4879 u72 72)⟩,⟨⟨(R Z1154 u24 24),(R (R Z6507 u94 94) u104 104),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2347,(R Z7237 u82 82),Z2347,Z2347⟩,Z3508,(R Z5135 u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5648 u124 124),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1497 u94 94) u95 95),Z6747,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u52 Z2668 52),(R Z7647 u44 44),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3813⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5870 u120 120),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6888,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R (R Z3012 u106 106) u124 124),(R Z4710 u120 120)⟩,⟨⟨(R u79 Z750 79),Z6167,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2134 u106 106),(R Z7118 u94 94),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3265 63),(R (R Z4898 u72 72) u120 120)⟩,⟨⟨Z1290,(R Z6556 u110 110),Z1290,Z1290⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7255 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3602,(R (R Z5175 u106 106) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5183,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1295,(R Z6575 u104 104),Z1295,Z1295⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7270 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3633⟩,⟨⟨(R u1 Z201 1),(R (R Z5705 u120 120) u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1519,(R (R Z6753 u82 82) u94 94),Z1519,Z1519⟩,⟨(R u49 Z2712 49),(R Z7673 u44 44),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3830⟩,⟨⟨(R u15 Z518 15),Z5955,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1871,(R Z6901 u82 82),Z1871,Z1871⟩,(R (R Z3017 u106 106) u124 124),(R (R Z4737 u72 72) u76 76)⟩,⟨⟨(R u15 Z762 15),(R Z6196 u82 82),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2144,(R Z7132 u44 44),Z2144,Z2144⟩,(R u63 Z3272 63),(R (R Z4906 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5490 u87 87) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1324,(R Z6615 u110 110),Z1324,Z1324⟩,⟨(R u49 Z2518 49),Z7322,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3680⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z5785,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6777,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u86 Z2788 86),(R Z7736 u44 44),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3879⟩,⟨⟨Z618,(R Z6011 u44 44),Z618,Z618⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z6997 u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,(R u63 Z3127 63),(R Z4763 u72 72)⟩,⟨⟨Z917,Z6243,Z917,Z917⟩,⟨Z2217,(R (R Z7183 u44 44) u82 82),Z2217,Z2217⟩,Z3378,(R Z5017 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5548 u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1392 u95 95),Z6667,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u52 (R u49 Z2545 49) 52),(R Z7358 u110 110),(R u52 (R u49 Z2545 49) 52),(R u52 (R u49 Z2545 49) 52)⟩,Z3719⟩,⟨⟨(R Z379 u24 24),(R Z5836 u120 120),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1788,(R Z6824 u44 44),Z1788,Z1788⟩,⟨Z2912,(R (R Z7829 u104 104) u110 110),Z2912,Z2912⟩,(R Z4106 u76 76)⟩,⟨⟨Z690,Z6079,Z690,Z690⟩,⟨(R Z2025 u104 104),(R Z7052 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3197,(R (R Z4835 u72 72) u120 120)⟩,⟨⟨Z1023,(R Z6436 u110 110),Z1023,Z1023⟩,⟨Z2303,(R (R Z7222 u44 44) u82 82),Z2303,Z2303⟩,Z3458,(R (R Z5095 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u20 Z147 20),Z5612,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1455,(R Z6724 u104 104),Z1455,Z1455⟩,⟨(R u113 Z2634 113),(R Z7587 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3762⟩,⟨⟨Z459,Z5856,Z459,Z459⟩,⟨(R u52 Z1821 52),Z6847,(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z2969,(R Z4458 u120 120)⟩,⟨⟨(R u15 Z732 15),Z6139,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2083,(R Z7102 u44 44),Z2083,Z2083⟩,(R u63 Z3247 63),(R (R Z4884 u72 72) u106 106)⟩,⟨⟨Z1262,(R (R Z6516 u44 44) u94 94),Z1262,Z1262⟩,⟨Z2355,(R (R Z7242 u82 82) u94 94),Z2355,Z2355⟩,Z3540,Z5153⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5188 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1299,(R Z6583 u44 44),Z1299,Z1299⟩,⟨Z2469,(R (R Z7276 u82 82) u104 104),Z2469,Z2469⟩,Z3641⟩,⟨⟨(R u65 Z232 65),(R Z5768 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1526 u22 22) u32 32),(R Z6758 u82 82),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R u113 Z2731 113),(R Z7691 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3847⟩,⟨⟨(R u15 Z531 15),(R Z5964 u82 82),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1894 u38 38),(R (R Z6910 u82 82) u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z3036 63),(R (R Z4743 u72 72) u76 76)⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R (R Z6207 u82 82) u104 104),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z2154,(R (R Z7153 u44 44) u104 104),Z2154,Z2154⟩,Z3318,(R (R Z4953 u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5499 u87 87),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1338 u82 82),(R Z6631 u104 104),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u113 Z2527 113),(R Z7336 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3691⟩,⟨⟨(R u15 Z305 15),(R Z5817 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1733 u38 38),(R Z6786 u104 104),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z7754 u44 44),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,(R Z3978 u72 72)⟩,⟨⟨(R u79 Z645 79),Z6023,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R Z7027 u44 44) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,(R u127 Z3152 127),(R Z4767 u72 72)⟩,⟨⟨(R (R Z965 u84 84) u87 87),(R Z6280 u110 110),(R (R Z965 u84 84) u87 87),(R (R Z965 u84 84) u87 87)⟩,⟨Z2238,(R Z7189 u82 82),Z2238,Z2238⟩,Z3395,(R (R Z5033 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5569 u106 106) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1398,(R Z6684 u44 44),Z1398,Z1398⟩,⟨(R u49 Z2549 49),(R (R Z7378 u44 44) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3739⟩,⟨⟨(R u1 Z414 1),(R Z5843 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1798,(R Z6829 u94 94),Z1798,Z1798⟩,(R u113 Z2940 113),(R Z4162 u106 106)⟩,⟨⟨Z702,Z6095,Z702,Z702⟩,⟨Z2036,Z7058,Z2036,Z2036⟩,Z3214,(R Z4863 u72 72)⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R Z6476 u44 44),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2338,(R (R Z7227 u82 82) u94 94),Z2338,Z2338⟩,Z3465,Z5111⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z5634 u106 106),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1490,Z6735,Z1490,Z1490⟩,⟨(R u52 (R u20 Z2656 20) 52),(R Z7626 u44 44),(R u52 (R u20 Z2656 20) 52),(R u52 (R u20 Z2656 20) 52)⟩,Z3769⟩,⟨⟨Z475,(R (R Z5860 u120 120) u124 124),Z475,Z475⟩,⟨Z1831,(R (R Z6865 u104 104) u110 110),Z1831,Z1831⟩,Z2984,Z4574⟩,⟨⟨(R u15 Z741 15),Z6148,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2108,Z7108,Z2108,Z2108⟩,(R u127 Z3251 127),(R (R Z4888 u72 72) u106 106)⟩,⟨⟨Z1274,Z6539,Z1274,Z1274⟩,⟨Z2364,(R (R Z7247 u82 82) u94 94),Z2364,Z2364⟩,Z3561,Z5166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5424 u87 87) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1303,Z6595,Z1303,Z1303⟩,⟨Z2478,(R Z7282 u82 82),Z2478,Z2478⟩,Z3647⟩,⟨⟨(R u65 Z239 65),(R (R Z5772 u106 106) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z6763 u82 82),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u113 Z2745 113),(R (R Z7698 u94 94) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3860⟩,⟨⟨(R u79 Z556 79),Z5991,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u102 Z1900 102),Z6922,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z3061 127),(R (R Z4747 u72 72) u76 76)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6215 u44 44) u82 82),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2159 u44 44),(R (R Z7163 u44 44) u110 110),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3324,(R (R Z4972 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5506 u87 87) u120 120) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1364,(R (R Z6639 u104 104) u110 110),Z1364,Z1364⟩,⟨(R u113 Z2534 113),(R (R Z7346 u94 94) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3697⟩,⟨⟨(R u15 Z320 15),(R (R Z5821 u106 106) u124 124),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1737 u38 38),(R Z6813 u44 44),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z2821 63),(R Z7762 u44 44),(R u63 Z2821 63),(R u63 Z2821 63)⟩,(R Z4034 u72 72)⟩,⟨⟨(R u79 Z656 79),(R Z6035 u82 82),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1984,(R Z7041 u82 82),Z1984,Z1984⟩,(R u127 Z3163 127),(R Z4816 u72 72)⟩,⟨⟨(R u20 Z973 20),(R Z6323 u104 104),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z7195 u82 82) u104 104),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3418,(R (R Z5044 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5581 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1408 20),(R Z6699 u110 110),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2573 113),(R (R Z7469 u44 44) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3746⟩,⟨⟨(R u65 Z437 65),(R (R Z5847 u106 106) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1809,(R Z6833 u94 94),Z1809,Z1809⟩,(R u113 Z2952 113),(R Z4182 u124 124)⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z6108,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z2040,Z7067,Z2040,Z2040⟩,(R (R Z3228 u94 94) u110 110),(R (R Z4876 u72 72) u106 106)⟩,⟨⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z6499 u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z2343 u110 110),(R (R Z7233 u44 44) u82 82),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3493,(R Z5120 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5640 u120 120),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R (R Z1494 u94 94) u95 95),Z6742,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u52 (R u20 Z2665 20) 52),(R Z7642 u94 94),(R u52 (R u20 Z2665 20) 52),(R u52 (R u20 Z2665 20) 52)⟩,Z3799⟩,⟨⟨Z502,(R (R Z5866 u120 120) u124 124),Z502,Z502⟩,⟨Z1848,(R Z6877 u44 44),Z1848,Z1848⟩,Z2989,(R (R Z4663 u106 106) u120 120)⟩,⟨⟨(R u79 Z746 79),(R Z6156 u110 110),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z2130 u106 106),(R Z7114 u110 110),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3257 127),(R (R Z4895 u72 72) u120 120)⟩,⟨⟨Z1287,(R Z6551 u44 44),Z1287,Z1287⟩,⟨(R Z2372 u38 38),(R Z7251 u82 82),(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3579,(R Z5172 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5451 u87 87) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1307,Z6607,Z1307,Z1307⟩,⟨(R Z2505 u104 104),(R (R Z7288 u82 82) u110 110),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3663⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R Z5781 u124 124),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6769,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7718 u44 44) u94 94),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3868⟩,⟨⟨(R Z588 u44 44),(R Z6003 u104 104),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u102 Z1957 102),(R Z6971 u94 94),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u52 Z3082 52),(R Z4754 u72 72)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z6227 u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2204,(R Z7176 u82 82),Z2204,Z2204⟩,Z3372,(R (R Z4988 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5518 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1371,(R Z6655 u44 44),Z1371,Z1371⟩,⟨Z2541,Z7354,Z2541,Z2541⟩,Z3708⟩,⟨⟨Z366,(R Z5832 u120 120),Z366,Z366⟩,⟨(R Z1762 u106 106),Z6820,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 Z2849 127),(R (R Z7818 u44 44) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R (R Z4042 u72 72) u124 124)⟩,⟨⟨Z669,Z6063,Z669,Z669⟩,⟨Z2016,(R Z7047 u82 82),Z2016,Z2016⟩,Z3177,(R (R Z4823 u72 72) u120 120)⟩,⟨⟨(R u52 (R u20 Z985 20) 52),Z6420,(R u52 (R u20 Z985 20) 52),(R u52 (R u20 Z985 20) 52)⟩,⟨Z2295,(R Z7215 u82 82),Z2295,Z2295⟩,Z3436,(R (R Z5052 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5585 u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u96 Z1421 96),(R Z6714 u82 82),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u52 (R u49 Z2598 49) 52),(R Z7578 u94 94),(R u52 (R u49 Z2598 49) 52),(R u52 (R u49 Z2598 49) 52)⟩,Z3758⟩,⟨⟨(R u65 Z447 65),(R (R Z5851 u106 106) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1815,(R Z6838 u94 94),Z1815,Z1815⟩,(R u113 Z2958 113),(R Z4409 u120 120)⟩,⟨⟨(R u15 Z726 15),Z6131,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2050,Z7095,Z2050,Z2050⟩,(R u63 Z3237 63),(R (R Z4880 u72 72) u120 120)⟩,⟨⟨Z1235,(R (R Z6508 u94 94) u104 104),Z1235,Z1235⟩,⟨Z2349,(R (R Z7238 u82 82) u94 94),Z2349,Z2349⟩,Z3517,(R Z5136 u124 124)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z5650 u120 120) u124 124),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R Z1499 u95 95),(R Z6748 u82 82),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2700,(R Z7662 u44 44),Z2700,Z2700⟩,Z3814⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5871 u124 124),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6889,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R Z3013 u124 124),(R Z4714 u124 124)⟩,⟨⟨(R u79 Z751 79),Z6168,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2135,(R (R Z7121 u94 94) u104 104),Z2135,Z2135⟩,(R u63 Z3266 63),(R (R Z4899 u72 72) u124 124)⟩,⟨⟨Z1291,Z6563,Z1291,Z1291⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7256 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3603,(R (R Z5176 u106 106) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5184 u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1296,(R Z6576 u104 104),Z1296,Z1296⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7272 u82 82) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3635⟩,⟨⟨(R u1 Z213 1),Z5763,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R Z1521 u22 22) u32 32),(R Z6754 u82 82),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨(R u49 Z2713 49),(R (R Z7678 u44 44) u110 110),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3831⟩,⟨⟨(R u15 Z519 15),Z5959,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1885,(R Z6905 u82 82),Z1885,Z1885⟩,Z3018,(R (R Z4738 u72 72) u76 76)⟩,⟨⟨(R u15 Z763 15),(R Z6199 u82 82),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2145,(R Z7133 u110 110),Z2145,Z2145⟩,(R u127 Z3293 127),(R Z4907 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5491 u87 87) u106 106) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1330,(R Z6616 u110 110),Z1330,Z1330⟩,⟨(R u49 Z2524 49),Z7331,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3686⟩,⟨⟨(R u86 Z290 86),(R (R Z5786 u120 120) u124 124),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6778,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z7740,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3880⟩,⟨⟨(R u15 Z621 15),(R Z6012 u44 44),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z7011 u44 44),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,(R u63 Z3128 63),(R Z4764 u72 72)⟩,⟨⟨(R u20 Z922 20),Z6248,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2230,(R (R Z7184 u82 82) u110 110),Z2230,Z2230⟩,Z3380,(R (R Z5018 u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5562,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1393 u95 95),(R (R Z6675 u44 44) u110 110),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2546 49),Z7361,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3722⟩,⟨⟨Z406,(R Z5838 u106 106),Z406,Z406⟩,⟨Z1789,(R Z6825 u110 110),Z1789,Z1789⟩,⟨(R u49 Z2920 49),(R (R Z7833 u44 44) u110 110),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4109 u76 76) u120 120)⟩,⟨⟨Z691,(R Z6083 u44 44),Z691,Z691⟩,⟨(R Z2027 u104 104),Z7055,(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z3200,(R (R Z4836 u72 72) u124 124)⟩,⟨⟨(R Z1046 u22 22),Z6443,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2316,(R (R Z7223 u82 82) u110 110),Z2316,Z2316⟩,Z3460,(R (R Z5099 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z5614 u120 120),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1456,(R Z6727 u110 110),Z1456,Z1456⟩,⟨(R u113 Z2635 113),Z7596,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3763⟩,⟨⟨Z470,(R Z5857 u120 120),Z470,Z470⟩,⟨(R u52 Z1824 52),(R Z6851 u44 44),(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2977,Z4498⟩,⟨⟨(R u15 Z734 15),Z6140,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2084,Z7105,Z2084,Z2084⟩,(R u127 Z3248 127),(R (R Z4885 u72 72) u106 106)⟩,⟨⟨Z1265,(R (R Z6520 u94 94) u110 110),Z1265,Z1265⟩,⟨Z2358,(R (R (R Z7243 u44 44) u82 82) u94 94),Z2358,Z2358⟩,Z3542,(R Z5154 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5189,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1300,(R Z6584 u44 44),Z1300,Z1300⟩,⟨(R Z2475 u44 44),(R (R Z7277 u82 82) u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3642⟩,⟨⟨(R u65 Z233 65),(R Z5769 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6759 u44 44) u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2732 113),(R (R Z7692 u44 44) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3849⟩,⟨⟨(R u79 Z550 79),Z5968,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1896 u38 38),(R (R Z6912 u44 44) u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3037 63),(R (R (R Z4744 u72 72) u76 76) u106 106)⟩,⟨⟨(R u79 Z788 79),(R (R Z6208 u82 82) u104 104),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2155,(R (R Z7154 u104 104) u110 110),Z2155,Z2155⟩,Z3319,(R (R (R Z4963 u76 76) u87 87) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5501 u87 87) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z6632 u104 104),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u113 Z2529 113),(R Z7338 u44 44),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3692⟩,⟨⟨(R u15 Z308 15),(R Z5818 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1734 u38 38),Z6806,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2806,Z7757,Z2806,Z2806⟩,(R Z3994 u72 72)⟩,⟨⟨(R u79 Z646 79),Z6027,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1977,(R Z7037 u82 82),Z1977,Z1977⟩,(R u127 Z3153 127),(R (R (R Z4810 u72 72) u87 87) u120 120)⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z6287,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2240,(R (R Z7191 u82 82) u94 94),Z2240,Z2240⟩,Z3397,(R (R (R Z5039 u76 76) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5571 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u20 Z1402 20),(R Z6687 u44 44),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2550 49),Z7387,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3741⟩,⟨⟨(R u1 Z415 1),(R (R Z5844 u106 106) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1799,(R Z6830 u94 94),Z1799,Z1799⟩,(R u113 Z2943 113),Z4170⟩,⟨⟨Z708,Z6099,Z708,Z708⟩,⟨Z2037,(R Z7061 u104 104),Z2037,Z2037⟩,(R Z3225 u94 94),(R Z4864 u72 72)⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),Z6487,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2339,(R Z7228 u82 82),Z2339,Z2339⟩,Z3467,(R Z5112 u120 120)⟩⟩,⟨⟨⟨Z159,(R (R Z5635 u106 106) u120 120),Z159,Z159⟩,⟨Z1491,Z6736,Z1491,Z1491⟩,⟨(R u52 (R u20 Z2657 20) 52),(R Z7629 u110 110),(R u52 (R u20 Z2657 20) 52),(R u52 (R u20 Z2657 20) 52)⟩,Z3773⟩,⟨⟨Z478,(R Z5863 u120 120),Z478,Z478⟩,⟨(R u52 Z1834 52),(R Z6867 u104 104),(R u52 Z1834 52),(R u52 Z1834 52)⟩,Z2986,(R Z4654 u106 106)⟩,⟨⟨(R u79 Z742 79),(R Z6151 u44 44),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2109,Z7110,Z2109,Z2109⟩,(R u127 Z3253 127),(R Z4890 u72 72)⟩,⟨⟨Z1282,(R Z6543 u104 104),Z1282,Z1282⟩,⟨Z2367,(R Z7248 u82 82),Z2367,Z2367⟩,Z3572,Z5168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5428 u87 87) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1304,Z6599,Z1304,Z1304⟩,⟨(R Z2479 u44 44),(R (R (R Z7283 u44 44) u82 82) u110 110),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3649⟩,⟨⟨Z244,(R Z5773 u106 106),Z244,Z244⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6764,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨Z2753,(R (R (R Z7713 u44 44) u94 94) u104 104),Z2753,Z2753⟩,Z3861⟩,⟨⟨(R u79 Z557 79),Z5995,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 Z1901 102),(R Z6927 u44 44),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z3062 127),(R (R (R Z4748 u72 72) u76 76) u120 120)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6216 u44 44) u82 82),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2162 u44 44),(R Z7166 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3325,(R Z4975 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5507 u87 87) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1366,(R (R Z6640 u104 104) u110 110),Z1366,Z1366⟩,⟨(R u113 Z2537 113),(R (R Z7348 u44 44) u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3699⟩,⟨⟨(R u79 Z341 79),Z5824,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u102 Z1750 102),Z6817,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u63 Z2824 63),Z7768,(R u63 Z2824 63),(R u63 Z2824 63)⟩,(R (R Z4037 u72 72) u120 120)⟩,⟨⟨(R u79 Z657 79),(R Z6036 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z2002,(R (R Z7042 u82 82) u94 94),Z2002,Z2002⟩,(R u127 Z3164 127),(R Z4818 u72 72)⟩,⟨⟨(R u52 (R u20 Z974 20) 52),(R Z6331 u44 44),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z7197 u44 44) u82 82),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3420,(R Z5047 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5582 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u20 Z1409 20),(R Z6700 u110 110),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2575 113),(R Z7482 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3747⟩,⟨⟨(R u65 Z440 65),(R (R Z5848 u106 106) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1812,(R (R Z6834 u44 44) u94 94),Z1812,Z1812⟩,(R u113 Z2953 113),(R (R Z4358 u87 87) u120 120)⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z6112,(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨Z2047,Z7069,Z2047,Z2047⟩,(R (R Z3229 u94 94) u110 110),(R Z4877 u72 72)⟩,⟨⟨(R Z1150 u24 24),(R Z6503 u94 94),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2344 u110 110),(R (R Z7234 u82 82) u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3495,(R Z5124 u120 120)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5643,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z6743 u44 44),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u52 (R u20 Z2666 20) 52),Z7643,(R u52 (R u20 Z2666 20) 52),(R u52 (R u20 Z2666 20) 52)⟩,Z3810⟩,⟨⟨(R Z506 u76 76),(R Z5867 u120 120),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1853,(R Z6880 u110 110),Z1853,Z1853⟩,Z2990,Z4694⟩,⟨⟨(R u79 Z747 79),Z6163,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2131 u106 106),Z7116,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3260 127),(R (R Z4896 u72 72) u124 124)⟩,⟨⟨Z1288,(R Z6552 u44 44),Z1288,Z1288⟩,⟨Z2401,(R (R Z7252 u44 44) u82 82),Z2401,Z2401⟩,Z3589,(R Z5173 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5470 u87 87) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1308,Z6608,Z1308,Z1308⟩,⟨(R u49 Z2510 49),(R (R Z7289 u82 82) u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3665⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z5782,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6772 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R (R Z7723 u44 44) u94 94) u110 110),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3874⟩,⟨⟨(R Z589 u44 44),(R Z6004 u104 104),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u102 Z1960 102),(R Z6977 u44 44),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R u52 Z3086 52),(R Z4756 u72 72)⟩,⟨⟨(R u20 Z878 20),(R Z6228 u82 82),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R Z2210 u44 44),(R (R Z7177 u82 82) u94 94),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3373,(R (R Z4999 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5529 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1375,(R Z6656 u44 44),Z1375,Z1375⟩,⟨(R u52 (R u49 Z2542 49) 52),(R Z7355 u104 104),(R u52 (R u49 Z2542 49) 52),(R u52 (R u49 Z2542 49) 52)⟩,Z3710⟩,⟨⟨(R Z374 u24 24),(R Z5833 u124 124),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1765,Z6821,Z1765,Z1765⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z7822 u104 104),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,(R Z4046 u72 72)⟩,⟨⟨Z671,Z6067,Z671,Z671⟩,⟨Z2019,(R (R Z7048 u44 44) u82 82),Z2019,Z2019⟩,Z3194,(R (R Z4824 u72 72) u124 124)⟩,⟨⟨(R u52 (R u20 Z986 20) 52),Z6428,(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z2300,(R (R Z7216 u82 82) u94 94),Z2300,Z2300⟩,Z3437,(R (R (R Z5054 u76 76) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5586 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z6715,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2610 49),(R (R Z7581 u94 94) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3759⟩,⟨⟨(R u65 Z449 65),(R (R Z5852 u106 106) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1817,(R Z6841 u104 104),Z1817,Z1817⟩,Z2965,(R Z4410 u120 120)⟩,⟨⟨(R u15 Z727 15),Z6132,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2051 u38 38),(R Z7096 u94 94),(R Z2051 u38 38),(R Z2051 u38 38)⟩,(R u63 Z3239 63),(R (R Z4881 u72 72) u124 124)⟩,⟨⟨Z1236,(R Z6511 u94 94),Z1236,Z1236⟩,⟨Z2351,(R (R Z7239 u82 82) u94 94),Z2351,Z2351⟩,Z3521,Z5149⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z5690 u106 106) u120 120),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1506,(R Z6749 u82 82),Z1506,Z1506⟩,⟨(R u49 Z2701 49),(R (R Z7668 u44 44) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3816⟩,⟨⟨(R Z510 u106 106),(R (R Z5872 u120 120) u124 124),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1868 u116 116),(R Z6890 u94 94),(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R (R Z3014 u106 106) u124 124),(R (R Z4722 u120 120) u124 124)⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z6176 u82 82),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z2141,(R (R Z7123 u44 44) u94 94),Z2141,Z2141⟩,(R u63 Z3267 63),(R Z4900 u72 72)⟩,⟨⟨Z1292,Z6567,Z1292,Z1292⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7258 u82 82) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3613,(R Z5177 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5186,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1297,Z6579,Z1297,Z1297⟩,⟨Z2454,(R (R (R Z7273 u44 44) u82 82) u104 104),Z2454,Z2454⟩,Z3637⟩,⟨⟨(R u65 Z221 65),Z5764,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1522 u22 22) u32 32),(R Z6755 u82 82),(R (R Z1522 u22 22) u32 32),(R (R Z1522 u22 22) u32 32)⟩,⟨(R u49 Z2719 49),(R Z7681 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3832⟩,⟨⟨(R u15 Z524 15),Z5960,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1892 u38 38),(R (R Z6906 u82 82) u94 94),(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u63 Z3024 63),(R (R Z4739 u72 72) u76 76)⟩,⟨⟨(R u15 Z765 15),(R Z6203 u82 82),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2146,Z7136,Z2146,Z2146⟩,(R u127 (R u96 Z3294 96) 127),(R (R Z4918 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5492 u87 87) u106 106) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1335 u82 82) u94 94),Z6623,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u113 Z2525 113),(R Z7332 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3689⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z5787 u120 120),(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6781,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u86 Z2797 86),(R (R Z7749 u44 44) u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3881⟩,⟨⟨(R u15 Z622 15),(R Z6015 u110 110),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R Z7018 u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,(R u63 Z3140 63),(R (R Z4765 u72 72) u120 120)⟩,⟨⟨Z963,Z6264,Z963,Z963⟩,⟨Z2236,(R Z7186 u82 82),Z2236,Z2236⟩,Z3392,(R (R Z5019 u76 76) u124 124)⟩⟩,⟨⟨⟨Z88,(R Z5563 u120 120),Z88,Z88⟩,⟨Z1394,(R (R Z6676 u44 44) u110 110),Z1394,Z1394⟩,⟨(R u49 Z2547 49),(R Z7365 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3733⟩,⟨⟨(R u1 Z408 1),(R Z5839 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1796,Z6827,Z1796,Z1796⟩,⟨(R u49 Z2921 49),(R Z7836 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z4110 u76 76) u120 120)⟩,⟨⟨Z694,(R Z6084 u44 44),Z694,Z694⟩,⟨(R Z2028 u104 104),Z7056,(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z3201,(R Z4860 u72 72)⟩,⟨⟨(R Z1048 u22 22),Z6464,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2318,(R Z7225 u82 82),Z2318,Z2318⟩,Z3463,(R (R Z5100 u87 87) u124 124)⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z5629 u120 120),(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1470,(R Z6731 u82 82),Z1470,Z1470⟩,⟨(R u113 Z2636 113),(R (R Z7613 u44 44) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3764⟩,⟨⟨Z471,(R Z5858 u124 124),Z471,Z471⟩,⟨(R u52 Z1828 52),Z6855,(R u52 Z1828 52),(R u52 Z1828 52)⟩,Z2978,(R Z4502 u120 120)⟩,⟨⟨(R u15 Z735 15),(R Z6143 u104 104),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2104,Z7106,Z2104,Z2104⟩,(R u127 Z3249 127),(R (R (R Z4886 u72 72) u106 106) u120 120)⟩,⟨⟨Z1268,(R Z6531 u94 94),Z1268,Z1268⟩,⟨Z2360,(R (R (R Z7244 u82 82) u94 94) u110 110),Z2360,Z2360⟩,Z3553,Z5156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5190 u120 120) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1301,(R Z6587 u110 110),Z1301,Z1301⟩,⟨(R Z2476 u44 44),(R (R Z7278 u44 44) u82 82),(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3644⟩,⟨⟨(R u65 Z237 65),(R Z5770 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6760 u82 82) u110 110),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2739 113),(R (R Z7693 u94 94) u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3854⟩,⟨⟨(R u79 Z551 79),Z5984,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1897,(R (R Z6913 u82 82) u110 110),Z1897,Z1897⟩,(R u127 Z3056 127),(R (R Z4745 u72 72) u76 76)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z6211 u82 82),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2156,(R Z7157 u104 104),Z2156,Z2156⟩,Z3320,(R (R (R Z4964 u76 76) u87 87) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5503 u87 87) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z6635 u44 44) u104 104),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u113 Z2530 113),(R Z7339 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3694⟩,⟨⟨(R u15 Z309 15),(R Z5819 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1735 u38 38),(R Z6807 u94 94),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u63 Z2814 63),(R (R Z7759 u44 44) u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z3998 u72 72)⟩,⟨⟨(R u79 Z647 79),Z6031,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1978,(R Z7038 u82 82),Z1978,Z1978⟩,(R u127 Z3154 127),(R (R (R Z4811 u72 72) u87 87) u124 124)⟩,⟨⟨(R Z967 u84 84),(R Z6308 u94 94),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2241,(R Z7192 u82 82),Z2241,Z2241⟩,Z3399,(R (R (R Z5040 u76 76) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5574 u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1403 20),(R Z6688 u44 44),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2551 49),(R Z7390 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3742⟩,⟨⟨(R u1 Z426 1),(R (R Z5845 u106 106) u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1800,(R Z6831 u94 94),Z1800,Z1800⟩,(R u113 Z2946 113),Z4174⟩,⟨⟨(R Z718 u94 94),(R Z6103 u82 82),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z2038,Z7062,Z2038,Z2038⟩,(R (R Z3226 u94 94) u110 110),(R (R Z4865 u72 72) u120 120)⟩,⟨⟨(R u86 Z1112 86),(R Z6495 u94 94),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2340,(R Z7229 u82 82),Z2340,Z2340⟩,Z3488,(R Z5113 u124 124)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5637 u106 106),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1492,(R Z6737 u94 94),Z1492,Z1492⟩,⟨(R u52 (R u20 Z2662 20) 52),(R (R Z7638 u44 44) u94 94),(R u52 (R u20 Z2662 20) 52),(R u52 (R u20 Z2662 20) 52)⟩,Z3774⟩,⟨⟨Z484,(R Z5864 u124 124),Z484,Z484⟩,⟨(R u52 Z1837 52),(R Z6868 u104 104),(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z2987,(R Z4658 u106 106)⟩,⟨⟨(R u79 Z743 79),(R Z6152 u44 44),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2121,(R Z7111 u104 104),Z2121,Z2121⟩,(R u127 Z3254 127),(R (R Z4891 u72 72) u120 120)⟩,⟨⟨Z1285,(R Z6544 u104 104),Z1285,Z1285⟩,⟨(R Z2369 u38 38),(R Z7249 u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3575,(R Z5169 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5429 u87 87) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1305,(R Z6603 u104 104),Z1305,Z1305⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R Z7285 u44 44) u82 82),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3651⟩,⟨⟨Z247,Z5779,Z247,Z247⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z6767,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R Z2774 u38 38),(R (R (R Z7714 u94 94) u104 104) u110 110),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3863⟩,⟨⟨Z586,Z5999,Z586,Z586⟩,⟨Z1923,(R Z6941 u44 44),Z1923,Z1923⟩,(R u127 Z3063 127),(R (R (R Z4749 u72 72) u76 76) u124 124)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z6219 u82 82) u110 110),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2189,(R Z7173 u82 82),Z2189,Z2189⟩,Z3326,(R (R Z4976 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5508 u87 87) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1369,(R Z6647 u104 104),Z1369,Z1369⟩,⟨(R u113 Z2538 113),(R Z7351 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3701⟩,⟨⟨(R u79 Z344 79),Z5828,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u102 Z1751 102),(R Z6818 u94 94),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u63 Z2826 63),(R (R Z7798 u44 44) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R u79 Z659 79),Z6043,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2003,(R Z7043 u82 82),Z2003,Z2003⟩,(R u127 Z3166 127),(R (R Z4819 u72 72) u106 106)⟩,⟨⟨(R u52 (R u20 Z979 20) 52),(R Z6336 u110 110),(R u52 (R u20 Z979 20) 52),(R u52 (R u20 Z979 20) 52)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z7198 u82 82) u110 110),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3432,(R (R Z5048 u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5583,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1410,Z6711,Z1410,Z1410⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z7567 u94 94),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,Z3749⟩,⟨⟨(R u65 Z441 65),(R Z5849 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1813,(R (R Z6835 u94 94) u110 110),Z1813,Z1813⟩,(R u113 Z2955 113),(R (R Z4362 u87 87) u124 124)⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z6120,(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨Z2048,Z7070,Z2048,Z2048⟩,(R u63 Z3234 63),(R Z4878 u72 72)⟩,⟨⟨(R Z1153 u24 24),(R Z6504 u94 94),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2345 u110 110),(R Z7236 u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3496,Z5134⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z5647 u120 120),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z6744 u110 110),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u52 (R u20 Z2667 20) 52),(R Z7645 u104 104),(R u52 (R u20 Z2667 20) 52),(R u52 (R u20 Z2667 20) 52)⟩,Z3811⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5869 u120 120) u124 124),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1859,(R Z6884 u82 82),Z1859,Z1859⟩,Z2991,(R Z4698 u120 120)⟩,⟨⟨(R u79 Z748 79),Z6164,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2133 u106 106),Z7117,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 (R Z3263 u95 95) 127),(R Z4897 u72 72)⟩,⟨⟨Z1289,(R Z6555 u110 110),Z1289,Z1289⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7253 u82 82) u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3595,(R Z5174 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5485 u87 87) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1317,(R Z6611 u44 44),Z1317,Z1317⟩,⟨(R u49 Z2511 49),(R Z7292 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3666⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z5783 u120 120),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6774 u44 44),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7726 u44 44) u94 94),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3875⟩,⟨⟨(R Z590 u44 44),Z6007,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u102 Z1969 102),(R Z6978 u110 110),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R Z3094 u44 44),(R Z4760 u72 72)⟩,⟨⟨(R u20 Z879 20),(R Z6231 u82 82),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z2212 u44 44),(R Z7178 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3375,(R (R Z5014 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5543,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1376,(R Z6659 u110 110),Z1376,Z1376⟩,⟨(R u52 (R u49 Z2543 49) 52),Z7356,(R u52 (R u49 Z2543 49) 52),(R u52 (R u49 Z2543 49) 52)⟩,Z3716⟩,⟨⟨(R Z377 u24 24),Z5834,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1786,(R Z6822 u104 104),Z1786,Z1786⟩,⟨(R u52 Z2871 52),(R (R (R Z7823 u44 44) u104 104) u110 110),(R u52 Z2871 52),(R u52 Z2871 52)⟩,(R Z4050 u76 76)⟩,⟨⟨Z688,Z6071,Z688,Z688⟩,⟨Z2022,(R (R Z7049 u82 82) u110 110),Z2022,Z2022⟩,Z3195,(R (R Z4831 u72 72) u106 106)⟩,⟨⟨(R u52 (R u20 Z990 20) 52),(R Z6431 u44 44),(R u52 (R u20 Z990 20) 52),(R u52 (R u20 Z990 20) 52)⟩,⟨Z2301,(R Z7217 u82 82),Z2301,Z2301⟩,Z3439,(R (R Z5055 u76 76) u120 120)⟩⟩,⟨⟨⟨Z139,(R Z5591 u106 106),Z139,Z139⟩,⟨Z1447,Z6719,Z1447,Z1447⟩,⟨(R u113 Z2632 113),(R (R Z7583 u44 44) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3760⟩,⟨⟨(R u65 Z450 65),Z5853,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1818,Z6842,Z1818,Z1818⟩,Z2966,(R Z4411 u120 120)⟩,⟨⟨(R u15 Z730 15),Z6135,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z2052 u38 38),Z7097,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u63 Z3241 63),(R Z4882 u72 72)⟩,⟨⟨Z1259,(R Z6512 u94 94),Z1259,Z1259⟩,⟨Z2352,(R (R Z7240 u82 82) u94 94),Z2352,Z2352⟩,Z3536,(R Z5150 u106 106)⟩⟩,⟨⟨⟨Z194,Z5694,Z194,Z194⟩,⟨Z1507,(R Z6751 u82 82),Z1507,Z1507⟩,⟨(R u49 Z2706 49),(R (R Z7669 u104 104) u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3817⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5882,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1869 u104 104) u116 116),Z6891,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,(R (R Z3015 u106 106) u124 124),(R Z4726 u120 120)⟩,⟨⟨(R u15 Z759 15),(R Z6184 u82 82),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2142,(R Z7126 u94 94),Z2142,Z2142⟩,(R u63 Z3269 63),(R (R (R Z4901 u72 72) u120 120) u124 124)⟩,⟨⟨Z1293,Z6571,Z1293,Z1293⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7265 u82 82) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3620,Z5178⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19155 ok19155)
