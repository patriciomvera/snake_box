import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s24575 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342691) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 8043645207327418089526) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556295) (lf 15570821224) (lf 61028197556295) (lf 61028197556295)) (lf 7986913395)) (node (node (lf 2885787659) (lf 1080959579020197934) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260750) (lf 1080987063388209228) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330671253) (lf 120955675049996) (lf 121510330671253) (lf 121510330671253)) (lf 136905641238713)) (node (node (lf 1220755) (lf 1117015863829921888) (lf 1220755) (lf 1220755)) (node (lf 66524816023577) (lf 909832137485139980) (lf 66524816023577) (lf 66524816023577)) (node (lf 1843297) (lf 801731996492890150) (lf 1843297) (lf 1843297)) (lf 8658034785)) (node (node (lf 14832377997) (lf 7600923341861002149928) (lf 14832377997) (lf 14832377997)) (node (lf 1630403) (lf 1564720) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 882803388868755506) (lf 1908841) (lf 1908841)) (lf 3309875))) (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 57728185999399) (lf 9150449853951027707962) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192783) (lf 9127100424) (lf 62128917192783) (lf 62128917192783)) (lf 68727597867093)) (node (node (lf 1155211) (lf 878307492936286266) (lf 1155211) (lf 1155211)) (node (lf 11289920815357227327522) (lf 9298167932724164952142) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1108007568553951382) (lf 107762072190996) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16846315739)) (node (node (lf 5838675991) (lf 7600842268271616311320) (lf 5838675991) (lf 5838675991)) (node (lf 106115288604825) (lf 909832138022010900) (lf 106115288604825) (lf 106115288604825)) (node (lf 942187) (lf 127554489745446) (lf 942187) (lf 942187)) (lf 3162371)) (node (node (lf 1564833) (lf 9150512894450206359592) (lf 1564833) (lf 1564833)) (node (lf 14430101703) (lf 882806688410271800) (lf 14430101703) (lf 14430101703)) (node (lf 16175145129) (lf 111056043720764) (lf 16175145129) (lf 16175145129)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 101166412513416) (lf 9150512907644345892928) (lf 101166412513416) (lf 101166412513416)) (node (lf 118211795902611) (lf 828737103596027912) (lf 118211795902611) (lf 118211795902611)) (lf 16443547861)) (node (node (lf 5436219401) (lf 963877535526600768) (lf 5436219401) (lf 5436219401)) (node (lf 12349489300) (lf 9298239994716249522262) (lf 12349489300) (lf 12349489300)) (node (lf 9224371956933029609626) (lf 11408850980) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17249050869)) (node (node (lf 31337759285257) (lf 8043645190834743672856) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 516132) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8929278100447367282850) (lf 11945787440) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522833)) (node (node (lf 794657) (lf 8855256906177794457646) (lf 794657) (lf 794657)) (node (lf 15570878600) (lf 13154902084) (lf 15570878600) (lf 15570878600)) (node (lf 2072811) (lf 13556645962) (lf 2072811) (lf 2072811)) (lf 3457357))) (node (node (node (lf 11208351879) (lf 92369916100648) (lf 11208351879) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 954876376337989708) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995624981) (lf 8560036924712169029644) (lf 51132995624981) (lf 51132995624981)) (lf 2039929)) (node (node (lf 12013707411) (lf 131952334995532) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 1004418174752014344) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853205) (lf 13153894436) (lf 14832853205) (lf 14832853205)) (lf 2105567)) (node (node (lf 828750302635262088) (lf 7600842277067709333544) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 96718788228421268288241712) (lf 909832139498405930) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7986815079) (lf 107757508788272) (lf 7986815079) (lf 7986815079)) (lf 3309861)) (node (node (lf 1315106069458231330) (lf 1080959575597350958) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 44535388921925) (lf 13557555274) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943823) (lf 134155988795496) (lf 16040943823) (lf 16040943823)) (lf 3490135)))) (node (node (node (node (lf 155655) (lf 3342697) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 9298023804341949300790) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405532717255) (lf 16375513183) (lf 131405532717255) (lf 131405532717255)) (lf 16577896691)) (node (node (lf 10403029131) (lf 1135002774548742190) (lf 10403029131) (lf 10403029131)) (node (lf 3288719401) (lf 7896161339924160348238) (lf 3288719401) (lf 3288719401)) (node (lf 990909030104334484) (lf 9932406804) (lf 990909030104334484) (lf 990909030104334484)) (lf 1153058410315284664)) (node (node (lf 1253525) (lf 1135043456478969976) (lf 1253525) (lf 1253525)) (node (lf 12416639145) (lf 14966423564) (lf 12416639145) (lf 12416639145)) (node (lf 106390194929471084095471648) (lf 91264834207782) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 8657838145)) (node (node (lf 120957017735308) (lf 8855301938875533361192) (lf 120957017735308) (lf 120957017735308)) (node (lf 11953940565911115702338) (lf 860288695843356722) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 13282160193960349040680) (lf 7453367412465659838520) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3277113))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 8265069188806141919290) (lf 57727649128485) (lf 57727649128485)) (node (lf 6510223437) (lf 91268592222216) (lf 6510223437) (lf 6510223437)) (lf 13724936101522781798484)) (node (node (lf 647183) (lf 963872585778118714) (lf 647183) (lf 647183)) (node (lf 12282388627) (lf 8265123246295321624660) (lf 12282388627) (lf 12282388627)) (node (lf 51133398278219) (lf 9932767252) (lf 51133398278219) (lf 51133398278219)) (lf 16846119099)) (node (node (lf 10268893319) (lf 8855220865286147522584) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 9932890132) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 882798990016774186) (lf 1990885) (lf 1990885)) (lf 3285391)) (node (node (lf 1564827) (lf 9298113868637915480104) (lf 1564827) (lf 1564827)) (node (lf 14430036103) (lf 14966784056) (lf 14430036103) (lf 14430036103)) (node (lf 7449960491) (lf 15570108476) (lf 7449960491) (lf 7449960491)) (lf 3293509))) (node (node (node (lf 13221601413) (lf 837759151089598488) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468488) (lf 8265105220901695832128) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605361377491) (lf 7748515291257270468616) (lf 133605361377491) (lf 133605361377491)) (lf 8121147447)) (node (node (lf 10035389090458612383756) (lf 1008913531800387648) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 16376070292) (lf 108864469721158) (lf 16376070292) (lf 16376070292)) (node (lf 53332555817037) (lf 107756703318052) (lf 53332555817037) (lf 53332555817037)) (lf 1153060609606975708)) (node (node (lf 10330428900450345598984) (lf 9298023787849274884120) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 173731159212093) (lf 120959097602084) (lf 173731159212093) (lf 173731159212093)) (node (lf 7047258149) (lf 945857082320945200) (lf 7047258149) (lf 7047258149)) (lf 3375385)) (node (node (lf 1843361) (lf 9150422825756193669166) (lf 1843361) (lf 1843361)) (node (lf 58829174317131) (lf 1044942878508122180) (lf 58829174317131) (lf 58829174317131)) (node (lf 2072805) (lf 120959835799626) (lf 2072805) (lf 2072805)) (lf 3211601))) (node (node (node (lf 13356032135) (lf 1008898686447255592) (lf 13356032135) (lf 13356032135)) (node (lf 26941189349415) (lf 1080977167783411788) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045637) (lf 7231952416195958210572) (lf 64327672045637) (lf 64327672045637)) (lf 70926621122665)) (node (node (lf 12013756563) (lf 1080977171206242382) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 990896930509520904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980386013) (lf 111056043720740) (lf 16980386013) (lf 16980386013)) (lf 2056383)) (node (node (lf 1532059) (lf 8855220874082240544808) (lf 1532059) (lf 1532059)) (node (lf 141300197695649) (lf 11409285162) (lf 141300197695649) (lf 141300197695649)) (node (lf 7986798663) (lf 13288128560) (lf 7986798663) (lf 7986798663)) (lf 3244331)) (node (node (lf 1368103) (lf 8855392014166615818286) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 1044946171204460618) (lf 42336231399437) (lf 42336231399437)) (lf 16040714415) (lf 3490139)))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 1138821) (lf 1138821)) (node (lf 26940786663461) (lf 8855392018564662329398) (lf 26940786663461) (lf 26940786663461)) (node (lf 1071978770998051014) (lf 630578717038575624) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 16577880275)) (node (node (lf 13624270987) (lf 864791188510081078) (lf 13624270987) (lf 13624270987)) (node (lf 7583703087) (lf 8265105228598277226574) (lf 7583703087) (lf 7583703087)) (node (lf 1098999269653250196) (lf 882786895388868628) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2056315)) (node (node (lf 14295441557) (lf 756688305382555672) (lf 14295441557) (lf 14295441557)) (node (lf 136901614297257) (lf 105013292859412) (lf 136901614297257) (lf 136901614297257)) (node (lf 1153045214564941984) (lf 101166210285606) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17249050817)) (node (node (lf 270351) (lf 954855485617045544) (lf 270351) (lf 270351)) (node (lf 97926681115943859833552900) (lf 1004411580500721714) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712016103) (lf 111063023042616) (lf 16712016103) (lf 16712016103)) (lf 3350935))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061833) (lf 9298167921729048674362) (lf 31339370061833) (lf 31339370061833)) (node (lf 1728595) (lf 801715503818473480) (lf 1728595) (lf 1728595)) (lf 16980549875)) (node (node (lf 11745222791) (lf 1116994973108994106) (lf 11745222791) (lf 11745222791)) (node (lf 16308920467) (lf 8265123247394833252438) (lf 16308920467) (lf 16308920467)) (node (lf 104576584825608357357895706) (lf 91262686642212) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 70926889558077)) (node (node (lf 14429642899) (lf 819738700165857304) (lf 14429642899) (lf 14429642899)) (node (lf 33539064422427) (lf 14965669924) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990887) (lf 101166478721066) (lf 1990887) (lf 1990887)) (lf 3482023)) (node (node (lf 1564815) (lf 9150593959243499175976) (lf 1564815) (lf 1564815)) (node (lf 15637995717) (lf 1564732) (lf 15637995717) (lf 15637995717)) (node (lf 2056427) (lf 13153992772) (lf 2056427) (lf 2056427)) (lf 3227975))) (node (node (node (lf 2617319431) (lf 1080953530968047640) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380318601250) (lf 8855419045659984740416) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8929206034056162730178) (lf 666609716033650700) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16712130775)) (node (node (lf 5570207763) (lf 1116999922857476160) (lf 5570207763) (lf 5570207763)) (node (lf 30239992635415) (lf 105012487553032) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057749) (lf 127550328537124) (lf 68725987057749) (lf 68725987057749)) (lf 1007711)) (node (node (lf 88520954912905) (lf 8043744270026546003992) (lf 88520954912905) (lf 88520954912905)) (node (lf 516151) (lf 1004418176765280294) (lf 516151) (lf 516151)) (node (lf 1908965) (lf 1098979471933243440) (lf 1908965) (lf 1908965)) (lf 3440927)) (node (node (lf 303139) (lf 7822284274044454305838) (lf 303139) (lf 303139)) (node (lf 99740291233317385788735498) (lf 945864786217418822) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 14764703824) (lf 7584211023) (lf 7584211023)) (lf 3227987))) (node (node (node (lf 9740061028098481635332) (lf 878301994572759086) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026049810471) (lf 981902372551442508) (lf 61026049810471) (lf 61026049810471)) (node (lf 12544308434414017740820) (lf 76971183144972) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 113643749955258445950943288)) (node (node (lf 1220629) (lf 1008923975214694486) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 105012755988492) (lf 35737953558569) (lf 35737953558569)) (node (lf 794719) (lf 655396) (lf 794719) (lf 794719)) (lf 1958079)) (node (node (lf 12550627467) (lf 819747496258879528) (lf 12550627467) (lf 12550627467)) (node (lf 140750441922720) (lf 6375833648) (lf 140750441922720) (lf 140750441922720)) (node (lf 15638257863) (lf 115454224498736) (lf 15638257863) (lf 15638257863)) (lf 3178801)) (node (node (lf 88859811120682653817520134) (lf 8855446057362144362542) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140365) (lf 14094426194) (lf 51132727140365) (lf 51132727140365)) (lf 13577380161132323209296) (lf 3408225)))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 1138823) (lf 1138823)) (node (lf 31339370061863) (lf 9150593966940080570422) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092016033906830) (lf 747672307484622856) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16309182643)) (node (node (lf 7453250302387237781643) (lf 1080963977066709046) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583834161) (lf 9150566958536455831630) (lf 7583834161) (lf 7583834161)) (node (lf 135804116164807) (lf 101165002326036) (lf 135804116164807) (lf 135804116164807)) (lf 16980599027)) (node (node (lf 1237015) (lf 9150341748868272947224) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 81370236190740) (lf 16711688377) (lf 16711688377)) (node (lf 942181) (lf 107763280150566) (lf 942181) (lf 942181)) (lf 17248952545)) (node (node (lf 86441664369572614215221262) (lf 1134999473396219944) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504854511682) (lf 12819251250) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16712016101) (lf 120958627840056) (lf 16712016101) (lf 16712016101)) (lf 3473729))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335497) (lf 1080969471202000960) (lf 101716168335497) (lf 101716168335497)) (node (lf 102158438020455122562727954) (lf 74772159791112) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 136905641205973)) (node (node (lf 5436219407) (lf 927847087293972544) (lf 5436219407) (lf 5436219407)) (node (lf 12416606357) (lf 8855446079352376918102) (lf 12416606357) (lf 12416606357)) (node (lf 120410684874907) (lf 11140382756) (lf 120410684874907) (lf 120410684874907)) (lf 114852675792889672658288700)) (node (node (lf 7896026202252887867526) (lf 9297996766251510611992) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 855786745484361882) (lf 108864469516324) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1925315) (lf 828760191729549360) (lf 1925315) (lf 1925315)) (lf 3293453)) (node (node (lf 270361) (lf 7084369475098456277038) (lf 270361) (lf 270361)) (node (lf 15570878660) (lf 909834883244310596) (lf 15570878660) (lf 15570878660)) (node (lf 16040943787) (lf 127556503011396) (lf 16040943787) (lf 16040943787)) (lf 3195211))) (node (node (node (lf 9597689991) (lf 878297596123529256) (lf 9597689991) (lf 9597689991)) (node (lf 11745452171) (lf 9298167925027583557696) (lf 11745452171) (lf 11745452171)) (node (lf 8929206034056095482002) (lf 9395535884) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16577781975)) (node (node (lf 5570256915) (lf 116559171977292) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123407757334) (lf 882810539452432392) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709890978005) (lf 12348489764) (lf 123709890978005) (lf 123709890978005)) (lf 115457138689183988937637950)) (node (node (lf 720660063086346376) (lf 9150666008041444212760) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564855) (lf 93464864096298) (lf 1564855) (lf 1564855)) (node (lf 1876165) (lf 5369200688) (lf 1876165) (lf 1876165)) (lf 3178789)) (node (node (lf 1368227) (lf 9150449847353957941294) (lf 1368227) (lf 1368227)) (node (lf 1053962173398212802) (lf 990900782491205702) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194347) (lf 127557442535506) (lf 16175194347) (lf 16175194347)) (lf 3375445))) (node (node (node (lf 11342520453) (lf 95668450983982) (lf 11342520453) (lf 11342520453)) (node (lf 96218744414351) (lf 1135024762163740748) (lf 96218744414351) (lf 96218744414351)) (node (lf 134704470319301) (lf 111060070252556) (lf 134704470319301) (lf 134704470319301)) (lf 13872528070710125199416)) (node (node (lf 1243039678052057092) (lf 1008926176385433690) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 66524279136297) (lf 828739303625916428) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843423) (lf 14764703780) (lf 1843423) (lf 1843423)) (lf 8658067569)) (node (node (lf 14832328853) (lf 837761894768394280) (lf 14832328853) (lf 14832328853)) (node (lf 581699) (lf 122609103093808) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 14093533232) (lf 16577781959) (lf 16577781959)) (lf 3326257)) (node (node (lf 100616656707719) (lf 9298239972726016966702) (lf 100616656707719) (lf 100616656707719)) (node (lf 12249052440094493409292) (lf 1098993770618060882) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 16175194345) (lf 3514795))))) (node (node (node (node (node (lf 90117) (lf 3178857) (lf 90117) (lf 90117)) (node (lf 127005875298439) (lf 8265006136212335362102) (lf 127005875298439) (lf 127005875298439)) (node (lf 100948774286038799349235726) (lf 15570108511) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 7852679251)) (node (node (lf 5033271307) (lf 1080971124630487086) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664227982) (lf 1117015860944044108) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206549) (lf 127552744914956) (lf 134705007206549) (lf 134705007206549)) (lf 141303956185273)) (node (node (lf 14295408787) (lf 1135030262339436640) (lf 14295408787) (lf 14295408787)) (node (lf 66524279021593) (lf 945860934504169484) (lf 66524279021593) (lf 66524279021593)) (node (lf 12987084341976450695248) (lf 828753594659766310) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 8658034753)) (node (node (lf 14832279693) (lf 7822284270745919422504) (lf 14832279693) (lf 14832279693)) (node (lf 1663171) (lf 778288) (lf 1663171) (lf 1663171)) (node (lf 66528037642341) (lf 107764085456946) (lf 66528037642341) (lf 66528037642341)) (lf 3424567))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 57727112241161) (lf 9298023806540972556346) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510223439) (lf 1044909887320260616) (lf 6510223439) (lf 6510223439)) (lf 66528306045013)) (node (node (lf 1155205) (lf 102265520750650) (lf 1155205) (lf 1155205)) (node (lf 11289920813158002606098) (lf 8043744303011894837332) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1108007568553853078) (lf 909808493958610964) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16846315707)) (node (node (lf 5838659603) (lf 7822203197156533583896) (lf 5838659603) (lf 5838659603)) (node (lf 136902151184553) (lf 909808494965243924) (lf 136902151184553) (lf 136902151184553)) (node (lf 106994141370981130044981282) (lf 801734195516145706) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3187075)) (node (node (lf 1826977) (lf 8043735271623384268840) (lf 1826977) (lf 1826977)) (node (lf 15503843527) (lf 909828286174543928) (lf 15503843527) (lf 15503843527)) (node (lf 16712016041) (lf 13556596796) (lf 16712016041) (lf 16712016041)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 107215269134371) (lf 10000343173) (lf 10000343173)) (node (lf 127555698237606) (lf 8265096213702441074752) (lf 127555698237606) (lf 127555698237606)) (node (lf 133605361361107) (lf 101164197019656) (lf 133605361361107) (lf 133605361361107)) (lf 9298276040563618513108)) (node (node (lf 5436219425) (lf 981890282822516800) (lf 5436219425) (lf 5436219425)) (node (lf 16376070322) (lf 8855446081551400173658) (lf 16376070322) (lf 16376070322)) (node (lf 9224371956382669815962) (lf 97859890708516) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304224719069)) (node (node (lf 10330320810210796666888) (lf 8265006119719660945432) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723839311931) (lf 1564708) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 101159096746032) (lf 1876069) (lf 1876069)) (lf 3277077)) (node (node (lf 6510092321) (lf 9297978763947629002798) (lf 6510092321) (lf 6510092321)) (node (lf 15570862216) (lf 13154115652) (lf 15570862216) (lf 15570862216)) (node (lf 16980517093) (lf 990902974870585418) (lf 16980517093) (lf 16980517093)) (lf 3359055))) (node (node (node (lf 13355835527) (lf 927833893154439208) (lf 13355835527) (lf 13355835527)) (node (lf 1400973) (lf 963883575726948428) (lf 1400973) (lf 1400973)) (node (lf 64327135158341) (lf 828739301008605196) (lf 64327135158341) (lf 64327135158341)) (lf 66528440393833)) (node (node (lf 14161191059) (lf 138549404860492) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 12818907144) (lf 135801968418983) (lf 135801968418983)) (node (lf 16980353243) (lf 1044942872669356068) (lf 16980353243) (lf 16980353243)) (lf 2105535)) (node (node (lf 6107389979) (lf 7822203205952626606120) (lf 6107389979) (lf 6107389979)) (node (lf 96718788228421268288241696) (lf 93464864358442) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 13153894448) (lf 7047274567) (lf 7047274567)) (lf 3326245)) (node (node (lf 10773348921001831055364) (lf 1116988373153185838) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 51132727140427) (lf 13556768842) (lf 51132727140427) (lf 51132727140427)) (lf 16040943791) (lf 3359067)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 8486322021408760414342) (lf 1080963973643862070) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 113813078204559) (lf 16376389748) (lf 113813078204559) (lf 113813078204559)) (lf 16846332147)) (node (node (lf 11476770955) (lf 837769597188259894) (lf 11476770955) (lf 11476770955)) (node (lf 62125695688745) (lf 8043735292514105196622) (lf 62125695688745) (lf 62125695688745)) (node (lf 1098999269653364884) (lf 91269397528596) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1121531563521933496)) (node (node (lf 14295441557) (lf 6420223625954293252120) (lf 14295441557) (lf 14295441557)) (node (lf 12416639129) (lf 1044940126306500620) (lf 12416639129) (lf 12416639129)) (node (lf 12987084341976450596896) (lf 11140464678) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 17249050873)) (node (node (lf 120956615032972) (lf 9150449844055423057960) (lf 120956615032972) (lf 120956615032972)) (node (lf 11953868503918561476612) (lf 105015306321970) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13282196222757368004648) (lf 882806687403638840) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3326265))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 8265096210403906191418) (lf 31338833158153) (lf 31338833158153)) (node (lf 7583965261) (lf 8560036922513145774088) (lf 7583965261) (lf 7583965261)) (lf 139104933028083)) (node (node (lf 5301985295) (lf 981886984287633466) (lf 5301985295) (lf 5301985295)) (node (lf 16308953267) (lf 8855419056655101018196) (lf 16308953267) (lf 16308953267)) (node (lf 67626206978123) (lf 1098959680724140052) (lf 67626206978123) (lf 67626206978123)) (lf 9298289549712696230074)) (node (node (lf 12282175639) (lf 9150368770466037219352) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487979) (lf 14966489108) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 93463857463338) (lf 1876163) (lf 1876163)) (lf 3293443)) (node (node (lf 1826971) (lf 8265105207707556298792) (lf 1826971) (lf 1826971)) (node (lf 15503777927) (lf 1098983324787834936) (lf 15503777927) (lf 15503777927)) (node (lf 8255266859) (lf 108864805060676) (lf 8255266859) (lf 8255266859)) (lf 3342661))) (node (node (node (lf 13221666949) (lf 864780748853870616) (lf 13221666949) (lf 13221666949)) (node (lf 127555698237576) (lf 8855401031261475225664) (lf 127555698237576) (lf 127555698237576)) (node (lf 120410953375891) (lf 891787498379329544) (lf 120410953375891) (lf 120410953375891)) (lf 7986667575)) (node (node (lf 10035389090458612383752) (lf 1080969474624847936) (lf 10035389090458612383752) (lf 10035389090458612383752)) (node (lf 1499191) (lf 1564767) (lf 1499191) (lf 1499191)) (node (lf 68725987057755) (lf 111055640854564) (lf 68725987057755) (lf 68725987057755)) (lf 1056887)) (node (node (lf 10330428900450345582600) (lf 1008889885857775640) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564735) (lf 120952655151140) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 12348489776) (lf 7852564549) (lf 7852564549)) (lf 3424537)) (node (node (lf 12953329817) (lf 9297996778346138517550) (lf 12953329817) (lf 12953329817)) (node (lf 43435877294091) (lf 1044942872669577284) (lf 43435877294091) (lf 43435877294091)) (node (lf 138554573144292) (lf 127556905664586) (lf 138554573144292) (lf 138554573144292)) (lf 3244369))) (node (node (node (lf 7305658333200028598407) (lf 1080956280485314600) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189349391) (lf 963886874261880908) (lf 26941189349391) (lf 26941189349391)) (node (lf 51132995510293) (lf 7453313345080875483148) (lf 51132995510293) (lf 51132995510293)) (lf 66528306077753)) (node (node (lf 14161240211) (lf 963886879429279828) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651826838) (lf 1098983321566609416) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353237) (lf 13556596772) (lf 16980353237) (lf 16980353237)) (lf 2023663)) (node (node (lf 1794203) (lf 9150368779262130241576) (lf 1794203) (lf 1794203)) (node (lf 106115624272032) (lf 990896932791222314) (lf 106115624272032) (lf 106115624272032)) (node (lf 6912794663) (lf 111056043720752) (lf 6912794663) (lf 6912794663)) (lf 3260715)) (node (node (lf 30239724216359) (lf 8265105211006091182126) (lf 30239724216359) (lf 30239724216359)) (node (lf 51132458688525) (lf 1099000918181838922) (lf 51132458688525) (lf 51132458688525)) (lf 8855513644349823500462) (lf 3244381)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (node (lf 31338833174565) (lf 8043744286519220420662) (lf 31338833174565) (lf 31338833174565)) (node (lf 999912930287337614) (lf 6789032397843495747592) (lf 999912930287337614) (lf 999912930287337614)) (lf 16577880243)) (node (node (lf 11476885643) (lf 878307492667850806) (lf 11476885643) (lf 11476885643)) (node (lf 4362477609) (lf 9150548944137946316878) (lf 4362477609) (lf 4362477609)) (node (lf 65426781003847) (lf 81369229557780) (lf 65426781003847) (lf 65426781003847)) (lf 8389615707)) (node (node (lf 1220741) (lf 8043537104443686584344) (lf 1220741) (lf 1220741)) (node (lf 136901614297241) (lf 81370236092436) (lf 136901614297241) (lf 136901614297241)) (node (lf 1153045214564941984) (lf 8560118003799113007142) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17249018097)) (node (node (lf 778273) (lf 1008898681950797864) (lf 778273) (lf 778273)) (node (lf 14295801989) (lf 909832140035276850) (lf 14295801989) (lf 14295801989)) (node (lf 15638257833) (lf 12348686392) (lf 15638257833) (lf 15638257833)) (lf 3375425))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 57728186064937) (lf 927847081589702720) (lf 57728186064937) (lf 57728186064937)) (node (lf 50033618231379) (lf 828737101985349640) (lf 50033618231379) (lf 50033618231379)) (lf 16443662549)) (node (node (lf 13892706439) (lf 1135009371618508858) (lf 13892706439) (lf 13892706439)) (node (lf 133602945163411) (lf 8855419057754612645974) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439179) (lf 828753594659684388) (lf 121510733439179) (lf 121510733439179)) (lf 68727329235005)) (node (node (lf 12282159239) (lf 8264961083723387158552) (lf 12282159239) (lf 12282159239)) (node (lf 67624059232299) (lf 122607492284452) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892547) (lf 107763548586026) (lf 1892547) (lf 1892547)) (lf 3424519)) (node (node (lf 1826959) (lf 9150666016837537234984) (lf 1826959) (lf 1826959)) (node (lf 13356277897) (lf 778300) (lf 13356277897) (lf 13356277897)) (node (lf 1925323) (lf 1098986069003206724) (lf 1925323) (lf 1925323)) (lf 3260743))) (node (node (node (lf 4764803079) (lf 1116982327987077144) (lf 4764803079) (lf 4764803079)) (node (lf 10994736874783047434250) (lf 9150566950839874437184) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8043744303020015894674) (lf 747674506507878412) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712130743)) (node (node (lf 3422740499) (lf 1135012670153392192) (lf 3422740499) (lf 3422740499)) (node (lf 65424633258023) (lf 860280996443275272) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725987057741) (lf 134148203610148) (lf 68725987057741) (lf 68725987057741)) (lf 974959)) (node (node (lf 101715094446217) (lf 8265105198911463276568) (lf 101715094446217) (lf 101715094446217)) (node (lf 516143) (lf 12819152934) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 107756703416368) (lf 16443580645) (lf 16443580645)) (lf 3473695)) (node (node (lf 319523) (lf 7896071250339426730030) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 1004418178912763974) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 15570108496) (lf 7584210991) (lf 7584210991)) (lf 3277139))) (node (node (node (lf 10268778631) (lf 837765199141748782) (lf 10268778631) (lf 10268778631)) (node (lf 91277957943850287122169870) (lf 1008923970718318668) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330785989) (lf 9395732492) (lf 121510330785989) (lf 121510330785989)) (lf 13872528070710259515448)) (node (node (lf 46730922074131) (lf 1008923977362178134) (lf 46730922074131) (lf 46730922074131)) (node (lf 35737953558553) (lf 76972189581324) (lf 35737953558553) (lf 35737953558553)) (node (lf 778331) (lf 127550328799268) (lf 778331) (lf 778331)) (lf 9445859000902036996286)) (node (node (lf 14698111115) (lf 8264961092519480180776) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231119008) (lf 107764957872176) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257831) (lf 655408) (lf 15638257831) (lf 15638257831)) (lf 3211569)) (node (node (lf 100617059377319) (lf 9150593962542034059310) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132458639373) (lf 14093639762) (lf 51132458639373) (lf 51132458639373)) (lf 13577380161132323209264) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3309941) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 9150666024534118629430) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750412365) (lf 74770012209160) (lf 53331750412365) (lf 53331750412365)) (lf 9224480056519836713138)) (node (node (lf 1155085) (lf 1116992774085738550) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333678120) (lf 9298140911126400680014) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 118211661586583) (lf 81369229656084) (lf 118211661586583) (lf 118211661586583)) (lf 16980599019)) (node (node (lf 1677910035) (lf 9297915701458217795608) (lf 1677910035) (lf 1677910035)) (node (lf 12416524441) (lf 882810540257738772) (lf 12416524441) (lf 12416524441)) (node (lf 876647) (lf 8560172046994641551398) (lf 876647) (lf 876647)) (lf 17248952513)) (node (node (lf 1319067) (lf 7822347321140702724136) (lf 1319067) (lf 1319067)) (node (lf 12027664488512300269574) (lf 14966734898) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638241449) (lf 127555697705016) (lf 15638241449) (lf 15638241449)) (lf 3506497))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160359) (lf 1116998268757835840) (lf 128105521160359) (lf 128105521160359)) (node (lf 102158438020456222074355730) (lf 9127198728) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 16712114405)) (node (node (lf 3288440841) (lf 927848738507571264) (lf 3288440841) (lf 3288440841)) (node (lf 16443187379) (lf 9150593984532266614870) (lf 16443187379) (lf 16443187379)) (node (lf 9224371956933029675210) (lf 1044926379994693668) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 14020102025499227422780)) (node (node (lf 1253401) (lf 864774696439644184) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078634) (lf 111063492804644) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925283) (lf 97860561813552) (lf 1925283) (lf 1925283)) (lf 3326221)) (node (node (lf 4362346521) (lf 819750794793762862) (lf 4362346521) (lf 4362346521)) (node (lf 13289160840) (lf 945863686705791044) (lf 13289160840) (lf 13289160840)) (node (lf 15772246187) (lf 134153572876356) (lf 15772246187) (lf 15772246187)) (lf 3244363))) (node (node (node (lf 10134560903) (lf 819747502097350696) (lf 10134560903) (lf 10134560903)) (node (lf 15772016811) (lf 9150666030031676768320) (lf 15772016811) (lf 15772016811)) (node (lf 1744981) (lf 1044912086343516172) (lf 1744981) (lf 1744981)) (lf 16577781943)) (node (node (lf 5570453523) (lf 117658683621452) (lf 5570453523) (lf 5570453523)) (node (lf 101717107957927) (lf 891817738707189768) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103322218715) (lf 1044936275599491108) (lf 139103322218715) (lf 139103322218715)) (lf 2105595)) (node (node (lf 828750302635278484) (lf 6715398561528040243240) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564847) (lf 1004400584847409194) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 491568) (lf 16443547845) (lf 16443547845)) (lf 3195173)) (node (node (lf 1400995) (lf 9298023799943902789678) (lf 1400995) (lf 1400995)) (node (lf 981897982089117834) (lf 1098987173548294214) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194343) (lf 134154512400466) (lf 16175194343) (lf 16175194343)) (lf 3359063))) (node (node (node (lf 11342651529) (lf 954858789453594670) (lf 11342651529) (lf 11342651529)) (node (lf 131403384971431) (lf 1008926169741606988) (lf 131403384971431) (lf 131403384971431)) (node (lf 117112149942421) (lf 945832893065330700) (lf 117112149942421) (lf 117112149942421)) (lf 136905775554793)) (node (node (lf 10268876947) (lf 1080983768276009050) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136281) (lf 76972189777932) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 15570108452) (lf 1827035) (lf 1827035)) (lf 8658067553)) (node (node (lf 14832328845) (lf 7822257249148155150376) (lf 14832328845) (lf 14832328845)) (node (lf 614467) (lf 12818448432) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 14764703792) (lf 16577781927) (lf 16577781927)) (lf 3162419)) (node (node (lf 127005875314855) (lf 9298276001523035996206) (lf 127005875314855) (lf 127005875314855)) (node (lf 1695823) (lf 14765514844) (lf 1695823) (lf 1695823)) (lf 17248952553) (lf 3539297))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 155653) (lf 155653)) (node (lf 6715398561535624495238) (lf 8855301946572114755638) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929465358) (lf 15571083368) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7852679219)) (node (node (lf 5033517067) (lf 1116988376039227438) (lf 5033517067) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 1117024657037197388) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470204565) (lf 134149814779916) (lf 134704470204565) (lf 134704470204565)) (lf 1153058410315284712)) (node (node (lf 14295408787) (lf 1117024659922944112) (lf 14295408787) (lf 14295408787)) (node (lf 11511056563710617518104) (lf 12818939916) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 12986944728738600452128) (lf 91263492030502) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 8657969249)) (node (node (lf 87971266199692) (lf 7896071247040891846696) (lf 87971266199692) (lf 87971266199692)) (node (lf 1728707) (lf 1826864) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 945853783786258482) (lf 66528037642281) (lf 66528037642281)) (lf 3506487))) (node (node (node (lf 1597579) (lf 3506553) (lf 1597579) (lf 1597579)) (node (lf 31339370061861) (lf 954865381221695546) (lf 31339370061861) (lf 31339370061861)) (node (lf 7583965263) (lf 6789149491433807593480) (lf 7583965263) (lf 7583965263)) (lf 68727329300565)) (node (node (lf 1171471) (lf 927843788759089210) (lf 1171471) (lf 1171471)) (node (lf 11289920815357025861650) (lf 8265105231896812109908) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798001593970114710) (lf 111060607123476) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846250203)) (node (node (lf 5838921751) (lf 8043564126041450856472) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184537) (lf 945837291984273428) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892581) (lf 828755793683021866) (lf 1892581) (lf 1892581)) (lf 3219847)) (node (node (lf 1269911) (lf 8265096200508301541416) (lf 1269911) (lf 1269911)) (node (lf 13893165191) (lf 12819300408) (lf 13893165191) (lf 13893165191)) (node (lf 9150666052579048063144) (lf 655420) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3227973))) (node (node (node (lf 13221568645) (lf 783715955561054232) (lf 13221568645) (lf 13221568645)) (node (lf 127554691580040) (lf 8855392024062220468288) (lf 127554691580040) (lf 127554691580040)) (node (lf 120410819158163) (lf 8560117987306438590472) (lf 120410819158163) (lf 120410819158163)) (lf 2023543)) (node (node (lf 10035244966473235529736) (lf 981891934036115520) (lf 10035244966473235529736) (lf 10035244966473235529736)) (node (lf 134152768077972) (lf 9150593986731289870426) (lf 134152768077972) (lf 134152768077972)) (node (lf 1810525) (lf 101158828245028) (lf 1810525) (lf 1810525)) (lf 17249050845)) (node (node (lf 10330428900450345598996) (lf 8855301930079440338968) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 173727132655674) (lf 778276) (lf 173727132655674) (lf 173727132655674)) (node (lf 7852597349) (lf 882806686598234160) (lf 7852597349) (lf 7852597349)) (lf 3293461)) (node (node (lf 1319065) (lf 7084387489496965791790) (lf 1319065) (lf 1319065)) (node (lf 1663051) (lf 14966882372) (lf 1663051) (lf 1663051)) (node (lf 1974501) (lf 1098989367538090058) (lf 1974501) (lf 1974501)) (lf 3457359))) (node (node (node (lf 11208417415) (lf 927848736896958504) (lf 11208417415) (lf 11208417415)) (node (lf 1392780) (lf 981897974504865868) (lf 1392780) (lf 1392780)) (node (lf 46734814781461) (lf 882782497342357516) (lf 46734814781461) (lf 46734814781461)) (lf 66528440393785)) (node (node (lf 12013723795) (lf 1008919577168183374) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 9127583752) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103322218709) (lf 1098986069003108388) (lf 139103322218709) (lf 139103322218709)) (lf 2056439)) (node (node (lf 1269907) (lf 7895990182247599030312) (lf 1269907) (lf 1269907)) (node (lf 96718788228421268288176160) (lf 1004418177033715754) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7047274535) (lf 990899676335603760) (lf 7047274535) (lf 7047274535)) (lf 3162407)) (node (node (lf 10773348921001831055364) (lf 8265069182209072152622) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388921869) (lf 14966931530) (lf 44535388921869) (lf 44535388921869)) (lf 16040911055) (lf 3391835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375473) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 1116992771199696950) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 131405532717199) (lf 1098999268176199772) (lf 131405532717199) (lf 131405532717199)) (lf 16443662547)) (node (node (lf 13624254603) (lf 864791188308672547) (lf 13624254603) (lf 13624254603)) (node (lf 4362477615) (lf 8265096221399022469198) (lf 4362477615) (lf 4362477615)) (node (lf 1098995421161226388) (lf 765693305882492948) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153058410315186360)) (node (node (lf 10268876933) (lf 6715371531134182948888) (lf 10268876933) (lf 10268876933)) (node (lf 16711622839) (lf 1044912086343999500) (lf 16711622839) (lf 16711622839)) (node (lf 140752589668572) (lf 1044926379994775590) (lf 140752589668572) (lf 140752589668572)) (lf 17249050865)) (node (node (lf 120957017686156) (lf 9298023796645367906344) (lf 120957017686156) (lf 120957017686156)) (node (lf 11953940561512599404548) (lf 882810542271004722) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136905372803303) (lf 107764488110136) (lf 136905372803303) (lf 136905372803303)) (lf 3277117))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 57728185999397) (lf 8043744288718243676218) (lf 57728185999397) (lf 57728185999397)) (node (lf 7584096337) (lf 765686706665242632) (lf 7584096337) (lf 7584096337)) (lf 136905641320661)) (node (node (lf 11745222795) (lf 1008908582051905594) (lf 11745222795) (lf 11745222795)) (node (lf 12550824083) (lf 8855446078252865290324) (lf 12550824083) (lf 12550824083)) (node (lf 51133398212635) (lf 115458653700116) (lf 51133398212635) (lf 51133398212635)) (lf 2072701)) (node (node (lf 14429659287) (lf 9297942723055982067736) (lf 14429659287) (lf 14429659287)) (node (lf 33539064487963) (lf 12818186276) (lf 33539064487963) (lf 33539064487963)) (node (lf 1876131) (lf 11408900138) (lf 1876131) (lf 1876131)) (lf 3318163)) (node (node (lf 1237135) (lf 8265123222106065813544) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 107764957872188) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 111063828348996) (lf 7181262891) (lf 7181262891)) (lf 3162439))) (node (node (node (lf 882786900221427845) (lf 878307490654584856) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1400875) (lf 9150548936441364922432) (lf 1400875) (lf 1400875)) (node (lf 133605092909203) (lf 9127460872) (lf 133605092909203) (lf 133605092909203)) (lf 16712130803)) (node (node (lf 1204243) (lf 1080971125838446656) (lf 1204243) (lf 1204243)) (node (lf 31339772796967) (lf 860264503768612872) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605901) (lf 5369102372) (lf 68725718605901) (lf 68725718605901)) (lf 1056879)) (node (node (lf 84122774184073) (lf 1116976278525280280) (lf 84122774184073) (lf 84122774184073)) (node (lf 532543) (lf 127556167467044) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 990893079265738800) (lf 7852564517) (lf 7852564517)) (lf 3490073)) (node (node (lf 15100813465) (lf 864786791067549742) (lf 15100813465) (lf 15100813465)) (node (lf 99739700883462732043010058) (lf 1098986074036666436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 134153975529546) (lf 1957999) (lf 1957999)) (lf 3162451))) (node (node (node (lf 1122313) (lf 1134999476013858856) (lf 1122313) (lf 1122313)) (node (lf 61026184060967) (lf 981901273039798348) (lf 61026184060967) (lf 61026184060967)) (node (lf 64327672045589) (lf 828739302619283468) (lf 64327672045589) (lf 64327672045589)) (lf 70926621024313)) (node (node (lf 14161436819) (lf 1008922875703066708) (lf 14161436819) (lf 14161436819)) (node (lf 9076653868811560468630) (lf 1099000913752653832) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232520916) (lf 1044946171204288548) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2023615)) (node (node (lf 12550627475) (lf 9297942731852075089960) (lf 12550627475) (lf 12550627475)) (node (lf 140750441922744) (lf 97862910623792) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040927463) (lf 13556596784) (lf 16040927463) (lf 16040927463)) (lf 3326251)) (node (node (lf 88859811120685952419553314) (lf 8855401021365870575662) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 51132727140421) (lf 1564752) (lf 51132727140421) (lf 51132727140421)) (lf 1974385) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3506545) (lf 1335429) (lf 1335429)) (node (lf 22542605918217) (lf 8265105215404137693238) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998050958) (lf 76974940848136) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16846315731)) (node (node (lf 13624369291) (lf 927841589735833654) (lf 13624369291) (lf 13624369291)) (node (lf 62126769446953) (lf 9298122896727891165262) (lf 62126769446953) (lf 62126769446953)) (node (lf 12618104422856248672278) (lf 9932505108) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8389615675)) (node (node (lf 1745045) (lf 8264898033328603856920) (lf 1745045) (lf 1745045)) (node (lf 12953526441) (lf 860280997248581652) (lf 12953526441) (lf 12953526441)) (node (lf 140752589668512) (lf 11140562982) (lf 140752589668512) (lf 140752589668512)) (lf 17249018081)) (node (node (lf 188431) (lf 1080956277062467624) (lf 188431) (lf 188431)) (node (lf 1026937276495052932) (lf 1004413779524010034) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136905372803301) (lf 115461069619256) (lf 136905372803301) (lf 136905372803301)) (lf 3408193))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 954868679756578880) (lf 57727649128457) (lf 57727649128457)) (node (lf 102158438020456222141603906) (lf 74770817613832) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 139104933028069)) (node (node (lf 13892968591) (lf 105564055633984) (lf 13892968591) (lf 13892968591)) (node (lf 133603213598867) (lf 9150566962934502342742) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733373595) (lf 882796790993436708) (lf 121510733373595) (lf 121510733373595)) (lf 14020102025499227619420)) (node (node (lf 14429642887) (lf 8855256894083166552088) (lf 14429642887) (lf 14429642887)) (node (lf 32439015923739) (lf 12818284580) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892515) (lf 945849385739747370) (lf 1892515) (lf 1892515)) (lf 3211529)) (node (node (lf 8191210140627507527822) (lf 9298275998224501112872) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15637995657) (lf 891820491177246788) (lf 15637995657) (lf 15637995657)) (node (lf 1925291) (lf 115461874925636) (lf 1925291) (lf 1925291)) (lf 3293511))) (node (node (node (lf 4765048839) (lf 1134996726496591896) (lf 4765048839) (lf 4765048839)) (node (lf 10994736881380117200906) (lf 8855446067257749012544) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929188018558074372242) (lf 76969035464716) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577880279)) (node (node (lf 5570224147) (lf 1135014321366990912) (lf 5570224147) (lf 5570224147)) (node (lf 65424633258007) (lf 860285394489851912) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725718556749) (lf 97861903990820) (lf 68725718556749) (lf 68725718556749)) (lf 974943)) (node (node (lf 101715631349897) (lf 8265123213309972791320) (lf 101715631349897) (lf 101715631349897)) (node (lf 1581247) (lf 11140849702) (lf 1581247) (lf 1581247)) (node (lf 15638241477) (lf 108856349261872) (lf 15638241477) (lf 15638241477)) (lf 3490079)) (node (node (lf 352291) (lf 8265006131814288850990) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 13288333382) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449960527) (lf 16375513168) (lf 7449960527) (lf 7449960527)) (lf 3293523))) (node (node (node (lf 11342520455) (lf 864786796906020910) (lf 11342520455) (lf 11342520455)) (node (lf 91277957943850287122137102) (lf 1080981565829988428) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134705007206611) (lf 882782498147827724) (lf 134705007206611) (lf 134705007206611)) (lf 13872496543863466164280)) (node (node (lf 1243006692703223812) (lf 1080981569252753494) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 66524816023607) (lf 860280996711710732) (lf 66524816023607) (lf 66524816023607)) (node (lf 778327) (lf 134148203872292) (lf 778327) (lf 778327)) (lf 2105473)) (node (node (lf 14698373275) (lf 8855256902879259574312) (lf 14698373275) (lf 14698373275)) (node (lf 1597507) (lf 108864469516336) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 120952453726256) (lf 16040911047) (lf 16040911047)) (lf 3244337)) (node (node (lf 96218610196615) (lf 9298167915131978907694) (lf 96218610196615) (lf 96218610196615)) (node (lf 12249052440094493458500) (lf 14966997074) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 13577380161132323012656) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3342709) (lf 1335431) (lf 1335431)) (node (lf 57727649128487) (lf 8265006138411358617658) (lf 57727649128487) (lf 57727649128487)) (node (lf 62127843434573) (lf 828737101985251336) (lf 62127843434573) (lf 62127843434573)) (lf 2007157)) (node (node (lf 5167489029) (lf 1135007172595253302) (lf 5167489029) (lf 5167489029)) (node (lf 1466419) (lf 8855446074954330406990) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 9932603412) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980599003)) (node (node (lf 1677910023) (lf 7084333434206809341976) (lf 1677910023) (lf 1677910023)) (node (lf 16711622825) (lf 882786897200971796) (lf 16711622825) (lf 16711622825)) (node (lf 942183) (lf 8560199068592405823526) (lf 942183) (lf 942183)) (lf 17248821441)) (node (node (lf 1319063) (lf 8265069178910537269288) (lf 1319063) (lf 1319063)) (node (lf 12027736546106338197510) (lf 990896933328093234) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712081641) (lf 134152767569976) (lf 16712081641) (lf 16712081641)) (lf 3522881))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 128104447402121) (lf 1135012667535753280) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410953392339) (lf 1044909887320358920) (lf 120410953392339) (lf 120410953392339)) (lf 16712114389)) (node (node (lf 5435924489) (lf 954868685058244672) (lf 5435924489) (lf 5435924489)) (node (lf 16443138197) (lf 9298167937122211463254) (lf 16443138197) (lf 16443138197)) (node (lf 8191345281055680184474) (lf 93461709930532) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 16980599029)) (node (node (lf 31337759301653) (lf 7600923333064909127704) (lf 31337759301653) (lf 31337759301653)) (node (lf 1126004372998078618) (lf 122609103093796) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990851) (lf 882803388063301680) (lf 1990851) (lf 1990851)) (lf 3457297)) (node (node (lf 6509830169) (lf 7600878309163263246382) (lf 6509830169) (lf 6509830169)) (node (lf 127556637982856) (lf 945863680263340100) (lf 127556637982856) (lf 127556637982856)) (node (lf 16980517099) (lf 9003056050843736145988) (lf 16980517099) (lf 16980517099)) (lf 3375437))) (node (node (node (lf 11208302727) (lf 837761900606865448) (lf 11208302727) (lf 11208302727)) (node (lf 12550758539) (lf 9298239982621621616704) (lf 12550758539) (lf 12550758539)) (node (lf 51132995625029) (lf 747674509326467084) (lf 51132995625029) (lf 51132995625029)) (lf 16577650871)) (node (node (lf 10134659219) (lf 119857706909772) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 909832137216704520) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 5369200676) (lf 15101305051) (lf 15101305051)) (lf 2105591)) (node (node (lf 828746454143238280) (lf 7084333443002902364200) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1581121) (lf 882810541734133802) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 127550328635440) (lf 1892455) (lf 1892455)) (lf 3227941)) (node (node (lf 1466531) (lf 927837185985052718) (lf 1466531) (lf 1466531)) (node (lf 1053955576127045770) (lf 111063492853834) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194319) (lf 127558113624156) (lf 16175194319) (lf 16175194319)) (lf 3424599))) (node (node (node (lf 756688309476966532) (lf 1008901984982138926) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 855780147877691534) (lf 1080983764853276748) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319253) (lf 9395896332) (lf 134704470319253) (lf 134704470319253)) (lf 136905775456441)) (node (node (lf 10268876947) (lf 1135026963804553306) (lf 10268876947) (lf 10268876947)) (node (lf 35737953443865) (lf 882810539720867852) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827031) (lf 16375513124) (lf 1827031) (lf 1827031)) (lf 8658067521)) (node (node (lf 10805747853) (lf 9150422822457658785832) (lf 10805747853) (lf 10805747853)) (node (lf 680003) (lf 115461539381296) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 15570108464) (lf 15503777959) (lf 15503777959)) (lf 3227955)) (node (node (lf 127004935774343) (lf 864791189114060854) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535523139655) (lf 14764728412) (lf 44535523139655) (lf 44535523139655)) (lf 140753663541480) (lf 3162467))))) (node (node (node (node (node (lf 286725) (lf 3309929) (lf 286725) (lf 286725)) (node (lf 8486322024707362447522) (lf 9150449851752004452406) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644900102929432590) (lf 16376127604) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 7718199347)) (node (node (lf 9597722763) (lf 1116999921649516590) (lf 9597722763) (lf 9597722763)) (node (lf 35737416622121) (lf 1135039055815114828) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098999269653364932) (lf 81369229459476) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9445854497302812360888)) (node (node (lf 10268876933) (lf 1135039058432458864) (lf 10268876933) (lf 10268876933)) (node (lf 12953526455) (lf 9396019212) (lf 12953526455) (lf 12953526455)) (node (lf 12987084341976450695200) (lf 909818389160394790) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8657969217)) (node (node (lf 120957017735316) (lf 8265006128515753967656) (lf 120957017735316) (lf 120957017735316)) (node (lf 1613893) (lf 134153237332016) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205487820840) (lf 11946033202) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3522871))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 1080966172667117626) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192781) (lf 747672310303211528) (lf 62128917192781) (lf 62128917192781)) (lf 13724918087124272316500)) (node (node (lf 385039) (lf 954865386523361338) (lf 385039) (lf 385039)) (node (lf 12550856883) (lf 8855401042256591503444) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 945837291111841812) (lf 1794139) (lf 1794139)) (lf 16846250171)) (node (node (lf 10268893331) (lf 8264925054926368129048) (lf 10268893331) (lf 10268893331)) (node (lf 9150449853405433495704) (lf 12819005460) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1925349) (lf 93462515286058) (lf 1925349) (lf 1925349)) (lf 3260675)) (node (node (lf 1269903) (lf 8855392010868080934952) (lf 1269903) (lf 1269903)) (node (lf 15503909063) (lf 12348809272) (lf 15503909063) (lf 15503909063)) (node (lf 1925227) (lf 14093533244) (lf 1925227) (lf 1925227)) (lf 3260741))) (node (node (node (lf 10000375941) (lf 878297595049787416) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468488) (lf 8043744292016778559552) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133604958691475) (lf 882780299124572168) (lf 133604958691475) (lf 133604958691475)) (lf 8121147479)) (node (node (lf 10035389081661311385608) (lf 1008911880586788928) (lf 10035389081661311385608) (lf 10035389081661311385608)) (node (lf 16376021140) (lf 12818571324) (lf 16376021140) (lf 16376021140)) (node (lf 53332555817045) (lf 4026925092) (lf 53332555817045) (lf 53332555817045)) (lf 16980549853)) (node (node (lf 10330428896601853558792) (lf 9150449835259330035736) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 173731159187514) (lf 1826852) (lf 173731159187514) (lf 173731159187514)) (node (lf 7047258181) (lf 101160438923312) (lf 7047258181) (lf 7047258181)) (lf 3326229)) (node (node (lf 1581217) (lf 8264979110216524578862) (lf 1581217) (lf 1581217)) (node (lf 50033081294923) (lf 990899676537126980) (lf 50033081294923) (lf 50033081294923)) (node (lf 2072817) (lf 115462277578826) (lf 2072817) (lf 2072817)) (lf 3490127))) (node (node (node (lf 13355901063) (lf 981877088682983464) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 1008919572671742028) (lf 1433647) (lf 1433647)) (node (lf 64327135158293) (lf 9395634188) (lf 64327135158293) (lf 64327135158293)) (lf 66528440295481)) (node (node (lf 14161207443) (lf 1008919579315667022) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 14966390792) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305045) (lf 13288128548) (lf 15101305045) (lf 15101305045)) (lf 2056431)) (node (node (lf 1269899) (lf 8264925063722461151272) (lf 1269899) (lf 1269899)) (node (lf 96718788228421268019740704) (lf 12819185706) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449927751) (lf 1098986069003108400) (lf 7449927751) (lf 7449927751)) (lf 3162411)) (node (node (lf 1315106069256880132) (lf 9150512897748741242926) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51132458688581) (lf 990902975072010314) (lf 51132458688581) (lf 51132458688581)) (lf 16040911023) (lf 3473755)))) (node (node (node (node (lf 1106053) (lf 3408241) (lf 1106053) (lf 1106053)) (node (lf 1384489) (lf 8265069186607118663734) (lf 1384489) (lf 1384489)) (node (lf 131405532684431) (lf 5460866824533992112136) (lf 131405532684431) (lf 131405532684431)) (lf 16443662515)) (node (node (lf 11476787339) (lf 864791194952532022) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446959) (lf 8855392031758801862734) (lf 62126769446959) (lf 62126769446959)) (node (lf 9003002017000365523092) (lf 828743699055116308) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153058410180968632)) (node (node (lf 117108257235077) (lf 7084306412609045069848) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107875993) (lf 1098983321835044876) (lf 101717107875993) (lf 101717107875993)) (node (lf 123709958095008) (lf 801731997163995174) (lf 123709958095008) (lf 123709958095008)) (lf 17249050849)) (node (node (lf 270359) (lf 927833887450169384) (lf 270359) (lf 270359)) (node (lf 11953940565910645915652) (lf 891817741525762098) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145191) (lf 108863999754296) (lf 16175145191) (lf 16175145191)) (lf 3326269))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 8265105217603160948794) (lf 57727112224777) (lf 57727112224777)) (node (lf 12396716473473078771788) (lf 8560054936911655288840) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 16712114419)) (node (node (lf 13892706443) (lf 1080966176089964602) (lf 13892706443) (lf 13892706443)) (node (lf 16308986035) (lf 9298167936022699835476) (lf 16308986035) (lf 16308986035)) (node (lf 104576584825608357357961290) (lf 134150351650836) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 68727732084797)) (node (node (lf 12282159251) (lf 7084369463003828371480) (lf 12282159251) (lf 12282159251)) (node (lf 67624059232307) (lf 6375735332) (lf 67624059232307) (lf 67624059232307)) (node (lf 1925351) (lf 801734196187250730) (lf 1925351) (lf 1925351)) (lf 3350935)) (node (node (lf 1564823) (lf 8855446054063609479208) (lf 1564823) (lf 1564823)) (node (lf 8486466157489704943750) (lf 108864469516348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958123) (lf 945863679390908484) (lf 1958123) (lf 1958123)) (lf 3211591))) (node (node (node (lf 1105927) (lf 1008895936929988632) (lf 1105927) (lf 1105927)) (node (lf 10994520702000933650442) (lf 8265123235300205346880) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 133605361344659) (lf 666609713080860684) (lf 133605361344659) (lf 133605361344659)) (lf 16712130791)) (node (node (lf 3422724115) (lf 1116998271643877440) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796951) (lf 860268901815189512) (lf 31339772796951) (lf 31339772796951)) (node (lf 53332555767885) (lf 393252) (lf 53332555767885) (lf 53332555767885)) (lf 1056863)) (node (node (lf 101715094462601) (lf 8265069170114444247064) (lf 101715094462601) (lf 101715094462601)) (node (lf 516155) (lf 134153237332004) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 1044936275599491120) (lf 6778560549) (lf 6778560549)) (lf 3359007)) (node (node (lf 15101075617) (lf 7600923345159537033262) (lf 15101075617) (lf 15101075617)) (node (lf 99740291179273090748661770) (lf 909835989198389318) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211051) (lf 14093533264) (lf 7584211051) (lf 7584211051)) (lf 3195219))) (node (node (node (lf 2751668233) (lf 819750800632234030) (lf 2751668233) (lf 2751668233)) (node (lf 25841409253391) (lf 1135023662652096588) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135043605) (lf 101164465455116) (lf 64327135043605) (lf 64327135043605)) (lf 13872528070710259515496)) (node (node (lf 7748434236364146507923) (lf 1080980469741125716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515577) (lf 860268902083624972) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 115454224498724) (lf 1826911) (lf 1826911)) (lf 1958111)) (node (node (lf 14698111123) (lf 7084369471799921393704) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231119008) (lf 105015708942384) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577798375) (lf 990902974870536240) (lf 16577798375) (lf 16577798375)) (lf 3359023)) (node (node (lf 88859811084653856798556166) (lf 8265123225404600696878) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 1826896) (lf 44535388872717) (lf 44535388872717)) (lf 62129454063665) (lf 3375457)))) (node (node (node (node (lf 1597573) (lf 3539313) (lf 1597573) (lf 1597573)) (node (lf 57727112241189) (lf 8265123229802647207990) (lf 57727112241189) (lf 57727112241189)) (node (lf 1071978770998018190) (lf 666607514057605128) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16846315699)) (node (node (lf 13624500363) (lf 1008906383028650038) (lf 13624500363) (lf 13624500363)) (node (lf 7583703081) (lf 8265123242996786741326) (lf 7583703081) (lf 7583703081)) (node (lf 12618104422856248573974) (lf 801722102901522452) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8255135803)) (node (node (lf 14295408773) (lf 8855193843688383250456) (lf 14295408773) (lf 14295408773)) (node (lf 12953526425) (lf 105013292957716) (lf 12953526425) (lf 12953526425)) (node (lf 876645) (lf 882796791798988838) (lf 876645) (lf 876645)) (lf 17249018049)) (node (node (lf 778263) (lf 1116985074618302504) (lf 778263) (lf 778263)) (node (lf 1630279) (lf 122607492530226) (lf 1630279) (lf 1630279)) (node (lf 16175145189) (lf 9002956965054864048184) (lf 16175145189) (lf 16175145189)) (lf 3440961))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 1008911876090331200) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438002440724053245970) (lf 909801896485978120) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16980582645)) (node (node (lf 927837190347636870) (lf 107215269232704) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8929061901273685835922) (lf 9298140915524447191126) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855819) (lf 909818389160312868) (lf 138003407855819) (lf 138003407855819)) (lf 14020102025499227619388)) (node (node (lf 14429905047) (lf 9150404799263056248856) (lf 14429905047) (lf 14429905047)) (node (lf 67623924949035) (lf 107764957872164) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 11409162282) (lf 1990891) (lf 1990891)) (lf 3293449)) (node (node (lf 1318945) (lf 6863008546213539004462) (lf 1318945) (lf 1318945)) (node (lf 15637979273) (lf 909834889686761540) (lf 15637979273) (lf 15637979273)) (node (lf 16040943819) (lf 120959433146436) (lf 16040943819) (lf 16040943819)) (lf 3162443))) (node (node (node (lf 79187223900077411688054791) (lf 783718705078321192) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 12550791339) (lf 9150593972437638709312) (lf 12550791339) (lf 12550791339)) (node (lf 8929206032956583854226) (lf 76971182948364) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 16577880247)) (node (node (lf 3422773267) (lf 113262784528460) (lf 3422773267) (lf 3422773267)) (node (lf 93696104730989123407855638) (lf 860288693024784392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 105181121531399715726983244) (lf 11945787428) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 909407)) (node (node (lf 6789122479188201341064) (lf 9150593950447406153752) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564859) (lf 14966636582) (lf 1564859) (lf 1564859)) (node (lf 2007269) (lf 111055640952880) (lf 2007269) (lf 2007269)) (lf 3522847)) (node (node (lf 417827) (lf 8855301942174068244526) (lf 417827) (lf 417827)) (node (lf 129207314768011) (lf 14966898758) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449731119) (lf 120960372670546) (lf 7449731119) (lf 7449731119)) (lf 3342675))) (node (node (node (lf 10268778629) (lf 878307492130979886) (lf 10268778629) (lf 10268778629)) (node (lf 91277957943849737030778894) (lf 1117010363385823308) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510330785941) (lf 107761535320076) (lf 121510330785941) (lf 121510330785941)) (lf 13872528070710259417144)) (node (node (lf 10182981044251920580612) (lf 1008926174237950042) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339772715033) (lf 860285394758287372) (lf 31339772715033) (lf 31339772715033)) (node (lf 778319) (lf 14093533220) (lf 778319) (lf 778319)) (lf 8658067577)) (node (node (lf 10403094669) (lf 9150404808059149271080) (lf 10403094669) (lf 10403094669)) (node (lf 565315) (lf 111057050353712) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 134148203872304) (lf 16040911015) (lf 16040911015)) (lf 3309873)) (node (node (lf 127005338443943) (lf 9150666020136072118318) (lf 127005338443943) (lf 127005338443943)) (node (lf 12249052440094493458444) (lf 990907379560972370) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 111225898279995991730552880) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 31338833174537) (lf 8855301948771138011194) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436465229) (lf 74772159692808) (lf 5436465229) (lf 5436465229)) (lf 66528306159701)) (node (node (lf 1207006482449645572) (lf 864793393975787578) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11289668611578869858322) (lf 9150593980134220103758) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 999917328870719638) (lf 882786896194338836) (lf 999917328870719638) (lf 999917328870719638)) (lf 16980598971)) (node (node (lf 3691192343) (lf 783709903146827800) (lf 3691192343) (lf 3691192343)) (node (lf 16711622809) (lf 891817739512496148) (lf 16711622809) (lf 16711622809)) (node (lf 843843) (lf 11140726822) (lf 843843) (lf 843843)) (lf 9482761497348356702400)) (node (node (lf 1319055) (lf 8855364989270316662824) (lf 1319055) (lf 1319055)) (node (lf 12027736550504384708614) (lf 882810542673657912) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803241) (lf 13153894460) (lf 136905372803241) (lf 136905372803241)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160329) (lf 8265069192104676802624) (lf 128105521160329) (lf 128105521160329)) (node (lf 133605092925651) (lf 8560090965708674318344) (lf 133605092925651) (lf 133605092925651)) (lf 16980549845)) (node (node (lf 5436219405) (lf 954870336271843392) (lf 5436219405) (lf 5436219405)) (node (lf 16443187349) (lf 9150666042126304673878) (lf 16443187349) (lf 16443187349)) (node (lf 9224371956933029675162) (lf 93463857414180) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980599005)) (node (node (lf 18143619751945) (lf 7822284261949826400280) (lf 18143619751945) (lf 18143619751945)) (node (lf 1126004372998013082) (lf 115455096930340) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990819) (lf 97861903990832) (lf 1990819) (lf 1990819)) (lf 3490065)) (node (node (lf 532513) (lf 8043600166933097791534) (lf 532513) (lf 532513)) (node (lf 127556637982856) (lf 13153894463) (lf 127556637982856) (lf 127556637982856)) (node (lf 1974507) (lf 945866977925791818) (lf 1974507) (lf 1974507)) (lf 3391821))) (node (node (node (lf 13355786375) (lf 864783498371137576) (lf 13355786375) (lf 13355786375)) (node (lf 15772115115) (lf 9298276011418640646208) (lf 15772115115) (lf 15772115115)) (node (lf 64327672045651) (lf 91268860657676) (lf 64327672045651) (lf 64327672045651)) (lf 9150697582724241866934)) (node (node (lf 10403094675) (lf 123156241842252) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 945860934235734024) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053766869) (lf 491556) (lf 139103053766869) (lf 139103053766869)) (lf 2105583)) (node (node (lf 828750302635278472) (lf 783718699239850024) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738222010417) (lf 891817740988891178) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449944167) (lf 909834881834975280) (lf 7449944167) (lf 7449944167)) (lf 3260709)) (node (node (lf 1315073083908046852) (lf 1008901980485681198) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1053962173196812426) (lf 1004418179181199434) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194287) (lf 134155183489116) (lf 16175194287) (lf 16175194287)) (lf 3473751))) (node (node (node (lf 1138699) (lf 1008913530592428078) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260774) (lf 1135026961187029068) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007206597) (lf 1098955282677628940) (lf 134705007206597) (lf 134705007206597)) (lf 141303956283625)) (node (node (lf 117108257235091) (lf 1080987066810892384) (lf 117108257235091) (lf 117108257235091)) (node (lf 66524816023593) (lf 891817738975625228) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827023) (lf 765703199339659302) (lf 1827023) (lf 1827023)) (lf 8658034801)) (node (node (lf 14832378005) (lf 864783492532666408) (lf 14832378005) (lf 14832378005)) (node (lf 1614019) (lf 115455096930352) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 16375513136) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277107)) (node (node (lf 100617059360903) (lf 7600923349557583544374) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535523139599) (lf 14967079004) (lf 44535523139599) (lf 44535523139599)) (lf 1990771) (lf 3309923))))))
set_option maxRecDepth 524288 in
private def p24575 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1442656ccad08ce118c6504cad995a11bc6da4e998d3a138c3644455870a1152645cd1908de322a74bc12d1d113a5634f833a8a1713c42854e938bb617642a04e9186b204ac172492f8fe620864118820921b24bc748890f05ea2432748c30105f625ba497c30305f20bfc4974e8f8ae61692746c05d12ef010c03e40f786ee00f407b8e51071d115630c8454926f25dc49b4e8b82ce02840c24e8989fa19641d384a288ab03b422a4e8789f207343878510867b0d5c19e4157833606940ab476d8f221db24bbce8705fa0bcc4bb4e8793160bdc5034937926e246417889469d0b038c22b4017802e007c03e4e839cf239ea740c01b00f939fe67b845d19c139f60b8833e9cf70174105445189f613f42284e798af615dc37942a383ae0a8a73bc1c502ad39d614889d89ce70e1407184549ce31a7c19e436f8e220dba737c38508a91cde3f68736901b07642b982068edf20343b74275814e09d219fc357067d39b61ab869f067d39ae0b4818885070d6c1414e6986aa071c1b54e678a8e162a732c1d50102093a731c27f0bc7179c2f1854087170ddc1c54e6183aa020412a45158e32145272fc547071d304e6098c33017a318a609c0bf0182304a53eca7d150e132c5404e5d825a128272dc3570c16183c1a04e59833606940ac4e5783aa021412a47a98fda1ea272ac19b034a057a729c0d10076119c7078e0701ed1d163f687449ca31eac3a3c7910e8d1aae29785310d5537a62be8de8839f0d5438e81cf06dd393e21687050ba61cc2726c5d306a60a440538272901f20bc418880e9c971c441b84e498dfa0d8a607c0a1181e01840144e478ece1d62722c38109fe13f41d741618e3a0582721c67d0d061bca720c08504a51dee414877a82c313e40e7851482bb05740ce81609c7f03b422c42d786a20b5a71ec7230f4538861a68e209c7700cc1c64e398702018c05a83ae9c6f02341ed4e3582d6059c1ed4e338f2638c641d876e8d371a6c34c85409c5f33346848215187108260ec82089c5b02341ee4de983b237a21b9c35506e538a62a986810b4937de27f80b51bed389e04683de882b0e04141841500d20eba712c4f1038638842848e238f361fde3fc87f69c43070c1b34e1b808e03740144e1586ae1a9c2ec86f29c1713e42738510831b13ec1ab86a90de5062e0c5819b03191eb623780cf01f107962a481e48e6b1d6c391c82b0e691a3e39185511b351a2e34786dd0d151c8e39187ac8ecb1f6c41d87488e471c8c1c3858107851cb611781e28e471c8c2ac8d8d0eca382c3968d989c170fcc1f38e208e5b150c7138cd91a96382c3b0872d0f5215646c683770e4600842ab8d9d1c36364470a838e9c371d942ac8d8d1c330f846c94e158a5614a422d84631c35382e11481e28ecb150c2ab8d9d0ab2363470c87a90e5a1d8466c81d11c4e388a391c7230f5907860e881e08e4738542ab8d9d0a56149c71287590e461f343b28041008631bc64c83e907e611bc6c88d991c160f7a3b2ce250ec21cb43d48cd9007e0ddc3b285571b3a150c296852b005238a464c846f071d38ae1f48d909c531d8439687a906ee155c6ce854301c63654231838e9c4b389466c4e1599b200fc1bb81d10aae36742a18e29008632647158e149c53336401f81d10eca155c6ce85430a5a14ac0148e291c571ea439687611c4538a61bb8e150722326423180e31b291d0e0e2815a8e531e9c394874301f11d963b28e2799b200fc3d6c5591b191d963b28cd900ba34440e98543042e07923b2ccd9009e017c6c787590e461d9402e8d1103a6158c10b81ef0f5a34c41348d4a8f5b017c6c785630eb21c8c02787610e5a1ea43d683790a8615641318d8d18de0e741c683fb07d2037c6c84e25807e150c7124e239c460792712c1e31c4708a46a54e219b2202346374e1f838a06d270ec65d026e0ba20f3c1d103cd386e6ca84b308ad1ede3db88290f4138661bb8e1519320e241c68469007236640c18c6e9c2f05440a681b49c2b152c01e846f0721384e2fd85f90de5384623380d101f1383e2a681e69c1b197409b84a09c17129c2598d9508730df430180d10871382607c8e078ebe19fe40587428cf719ec33f86f29c0b04843238e03829219dc700c74d0ff220926ffc5df050537f634e84be9bf713e428a40df8706037a6fcc57304760b74032820a81bf16ec04b83dc81bb037c06e81b49bef17a420a4df586b617a4141428186b60a02607c17702fa02840da80dd03b200a40bb817d181d37ce27f84148f6b1fb43da480d907620326f8c8290f6d1f0639187ac800f001c000856503dd1ebe40987c0890b0dfc242476790521d9a3c5c7af0f711cbe397878a8fa71ca43e948058ac60e72392c72510091dfe394877e8f5f1c943d744858ab612141ca427d86b609f23bec8290ec91da63be881f0ed137be3fa873d90261cf26f6c131026a00a2094c133025e00a2093c129024e00a21b8c35506e137ae34e816b097d37a6034820a86cb0d341b247318fea1cc440885f49bcf06740d281889bcb059c0b583de9b2f076400f85330419313e234845d1b2d078e0e881e2982f1b8c36d81690679220e44188cd052221da441c299051a220a608c061181f01940da402f80920e52016c02f181e00b40188c4e981f00bc60b8037181d00be0178035007630426f1c1c306c5) (q (ReplayFast.packedGroup 6 0x394a797c7250f453bc60e48ef09e5b072428a4f2b8092170a784c3571e113ca60218e3b00513c9e0a980431e4b38ec03e4f238e961e5c1b34f2182d613740c44eaf83863aba78fc17506793c761d284169e370e841dc4ef78a1237bc77b47e58fca1fc278ccee7071d3c5e2e880a91bc53c560cf8dfa9deb16842ee8eee9de73bd412b83710336067c77947db8fb61fbc28540fb81f60612760c70f1d8139b612b8e6c8e4f047408d82a30efe1c9a0b3c16502ce00a2789c12d09451d4639e87509e2305a47364ed58dfa0d0c76a4f0f8caa1bca786c3c71e17175c2024f098d460cf4309c6130de53c1e0e38f058e360dc2781c58b1e031c943ad4eff8dbe0a0a77ec79b0fee142a353c6a7067d057e0e2815e9df7029c2e98de29df3095c76981a71cd93bde053828d01913bd612b86db0dbe0cfc0d38ed29c9f0a447274ef39da61b9c19f4ef18e32144a777c71b0bf93bb64058794820f041c07d80288217042c0ae4eeb823203c40a14e639cc617d275bc50b1d6e0522774c06d03d20912773c7630f553b9634b83c709613b8e09482ea9dc31aa42614edf8b4217f2190c1cb06420dca76ec5c50a813b6e09284969db304ac1744ed7851a029c76ac3651d860322769c25705013b460cf81ad02b13b3e09582ea9c8339042844ecd8ae60822765c1c91bf53b260b584c09d8f0e8420b86eb09453b1638383649d871cfc3cd4ec189d21432759c70906c93abe38483651d47388c2844e838d3a130240bc79d102d398e28588158fee205272fc5df0501394e2f482809c9315cc73d474181961d042fb47a78fa61e9a720c6bb10161fc23b6c7a90ea51d563b687549c77016402d81b49c4b15442d24e0f83321ffa6f1c0c90bea1d063a08816981f006403e49378a963aba486c5511d1d21061d084a2907f02a4065483d8bbe09fa41dc35b1d6520e60238c0e882b0d6c20a483186b6398a417c1d91d0520ae0ec8ea28a0f1c042834829869a3892288c4f90a21208e0198e5e84eb0d4c13a481f921a24da40cc34d1c91204e0e88e52900b0ddc71d47f98b5a39023f6c37910091fa601d8e0e8f5b15340f341e583a207923cfc03d0f590a7e0eb829e83bf07440ef4367869a0d9a139c35304e509460ea825084ab075412a425383aa094a1e8c37b07a11426278850887330de41cc439f86f20e7a16cc35105b107c60e981f083db074c0f641ef83a607ba1e7c37b079d09de1a98276849f075412742a583ae0a92150c1d7054110de1a68de286c70d341b14361869a0d821c6c37707190e261bb838887230ddc1c8437d86fa10da1cdc37907350e761bc839c886b0df421a443b86fa10ea258c4f30961101627b8404895f13cc257474f8f3e1d3a3cec79f0f391e1e3cf87868e831e7c3a041998ff206623e3c7f90f8d1e463fc87e88e7f1fe439f474d8ff21d323c7c7910f1d1de63c887788ec71e443b1473b8f221cea006c7ed00191ce63f687388fab1fb43ea4811902620423e2c8130f89015e41180568fbb208c3ee480b906220ba3f2c8310fc91efe41887be8eaf20ec3ab472b90761caa3f1c83b0fc51f6e41d87da8f8720ec3e14801901620623c6c80b0f191e2640587888fd7207c3f547cb903e1f2a3ddc81f0f751dd640f87748f9320ac3e4477390561dca291c8290a451c8641487208f9b20a43e646d990821b623ffc83f0db11ff641e86d88eaf20e436c45238ffa148a3aac8010a451d4e3ff852283331d540cc47518ea606623a7c75703311cce3a881988e571d3c0cc40578e66015a006c72b00191c9e393800c8e431c840064ebf809612041ca449589ea125224bc4f5092d100e27b8402880f13dc20343cd86f60f3275ec4f10a0d140e27885028a0b13c428245c386fe170a74dc1c31d353a561ab8e949bfb13ec6fe451589f214521b7c35506dd39ee0ec8e7a805f0dfc0174e5d89fa3972738c3571ce13a161c28e849d771c247104e578b5a395a71ac3831c6938de1c18e369c7f186471f4e278706389a705c1c91c1538b61c18e2c9bff0d6c6ff4deb89c637aa13fc35b04fd0a161ad8284883313fc20c4ea1870600ba25dc4fb09750e561bf839487b70e0c1ed43d987060f62209c4ff0825104627f8410882f13fc20b42e786b20b9a175c35905d50bb61ac82ec86830d5c1a0433b86ae0cea19cc3570671082e0ec820a840f0764103420d83b2083222cc38508b1114e1c28452840b076410244a589fa1292251c4fd0945128627e84a085cb0d6417242e986b20ba215bc1dd056d09860ed8260875f0e041d743dd87060f721efc38307bd115e1c28456893b13f424e449f89fa127a1b6c35506d90dae1aa836a898713ec26144bf89f612fa25ec4fb0979130627d84c09bcb0e0c6f2450f89f2143a286c4f90a19144e27c85129d3b0e04750431386263a72228c38508a1392e0e38e4a9c1b13f47064e1d86b238726fcc1d91bf1121602584849d73177c2fe4eb78fe61d2e411874a9d6b09f4058807c9d67038c06e8e5d1c71394607c8e51071d1f863fc87e08f07208c3c14eb182d20612757c6271d5b0e3c3d4881a9d57071c1b84ea983960dc2753c16b09d93a963a2881a9d47018474f82088b8715641ca45bd8b7a170c2a04ea180d215f41d74e9f816202b4014438f86ee0e3a74ec3590ca604ac1744e9b89e21c24283451189ca) (ReplayFast.packedGroup 6 0xff413a400d96a6075c5a180f7001a20243f0c76303c103de1ac835b06aa083c116822f040e3ebc5858ad715d614942988ad915aa0afc1938643159e04ec36380cf15d211ac07b400d801a048a24ac5570c860f2e29b85ca8247075c5e0400d96a62d0c7f2803f03c61d843af87a90f1a0e3c1c6800d17b62f3c5af8123163e0af47fc8b8f175e2f6419584d5068d048e2ab846508d62f445ec860d1fe500365a98b43007e078c3b087a9071a0e3c3ac87c106ee07441ac835b0ac63ee42c485ed1e9e03c4232846b1f9e0bbc7f5800d009e014c1068aeb15d2149429786c70b95003637f839d073e174420e86471ee220943f087c7092a06540918405079600327e7c5ed16a60d641ad8ff70a4a14bc2e582c905821b1c7e48bf69e9f2d4c5a18fb90ac600fc0f187610f520e341c787370eb21f047a78b271f9e3fac15f8aea9f9f3f3c1ac835b00ba0834298900505863fe47f2900117f540161ab83592007038415b500188ba06bc37684a31ce62fc27e7caeb1ff22ba41f3824b07f53d3e37f80531fe20e741cf813b037210942e882751e9e0c047e74f4f82423dc43b7ce01028909d61488f4f0ede09d27ffc299052227427fec6b30c513fee2d98e2c9ff3155c1ac835b057e1b1c32185311fef081c106805d04953fd62ab8ff38d8e190a7dcc03f1f72078a7f8c05300e13fbe1af8348979f098c7ec8aff07d22f3a7f6c60d01c611f47374feb84723eba7dcc75b0e4a3ee25b0cf1903c51db63b6838e96170d5c1ac835b040a081c00d8b0a95bb022c13047ed96c2079a1fdcfe506b20d6c10282071f5e013c00c852f15b62b741ee83fb0fd93fa67f2835906b615742b1820d00ba2b6a7f3c03f1fbb079c7edc7610f520e327ecc35706b63d8e2dd809704c1075e2ac81d696c33c042c44a7d8b1620243b18acc83af2d840eb8a7d16a52fb62d683ce94fb1bc437181a115c63ebc02283b704722e041ca8c0100f637ec5f685fd1ec618fc2f7847f1fce29f45fd4f9d801e0e527b1c6e30dda1a141ac8355174a3f84781c94d16432c845064b9380260e525b0cbed01822e02590c2f305f628ea585c531056d075e0eb8b5296031f4c3d94aef8a923c0c0f24acd806207920ebcbed1fca0d5c37881b106b20d6c20b8f63072a003c00880130056012c0228049040a0834107852f0a62164c13083dd056e075c1f28b21179e2d8456e8b3b17260de40ea808100a6033c7ce8fa483af2c2c5778aff15ee2c045668af115ea0de40eb80cf00a602140f28f9d801a1d827b1cfe506ae0d641ad8fdb1fb23e747ee8fe71ec620342b9823b041a006400d83dd0a6e0adc1624fe78dd206a423c847f097d3e767ce8bfb07c62f827f2c35906b63f8e2be806904193e767ec8fdb035e0d64376835b08fe11cc2508e9d1ec620341db8573047608340278c0715c62c9c5d28b4302823e727b1c6e3034237ec7ed86ed0d0a0f047d782391ec63f865d28c070cd630027eccfdb0dd206a475f847b097e3f747ec8bfa9fbf16743424fd987e20f8c7ec8b009fbb0d641ad83d907b614bc00c820c9fb71bc40d8835906b6105c1d183a504193f661f181a90dd212fc5f08fd78b66389a7eac7610e72027a7e9cf1903cd0e662b183989fa312cc7134fcb8ab63f2a7e7c35906b60d544dc82fb12393f3630686429f9711fc0174fc986ae0d647e3c0ed0c320ada7e2c5b30b953f0e001800504aa1da41524fc18d5a172a7dfca5b05f628127dec081013d3eee6f983ae9f73158c733462783ce189c7dbc8010ebd3ed602283949f6718347424fb18dc61bb43424faf86b20d6c7d6c05d04093d3e2e98f4e869f0d3c34a87569f57076c0ec827e9f53113425246138c2e184a7d3c6950d753ce60148e9f1e713e9601d81de9e1702ac7854fa3825a05627d0c6470242125a7a5c1c101523d2c2854f9f83960daa7cec0310456153439ac0710e6a078a7cdc7150d113e6638a850c9d873b0c1b34f978cb60bb27cac6fb099614226e1c4c9078e106c6e14f938242191c24a4f918dba3e027c7c29d0c3a0b1a7c6c22b19a13e2e2a7838e9f130c647c3c71706e53e167c28f8719b6089c6a74f87846a08bc6624f85986631141148c1c9f071a547204f778a163ddc3c387fa9f0304a401482a905d13dfe14186df06e13df6156833c9ef737b42514e1b8116076c70d4f798c920bec3384f6f85f63dba7bbc2fb023e192416c4f75826e12927b9c1bd02913dc632386729edf047c75b40e781d6039c0da4f6d82423ada7b5c43d09393da608a81849d6f1c040de8eb69ecf0c5436f83729ecb0724273850e9ec710a420f8a9e9ec30d5c0b481b49e3b02cc2ee8f1c9ebf05a419f4f5d884629021b7c1c7062a0dba7adc5e9016a105a719c3b307620912139ce3304e53ace0e18eb29c9b06fc72687071c621e4c1b340c99bde0322736c1691cd93c5e38281c11e2d043e05881ff050503fe07f810f00513d6621e84a09eaf01440f84f3f8bd23cfa7aac27d1ea706b41764f518d261aea7a7c2910be93d360a4874d0f093d2e2028f498f8a1fd27a3c13709453d1605480a713cd390637d8e409e873a7c1414f41870a0e0c25e4f3f816a0a0a79ec6db0dbe130479dc1a71be53cce36e86df1e653ce612c82809e6f069c2604f3583e609fc13e86eb1e613cce0f982831e6306b41754e53816a))) (q (ReplayFast.packedGroup 6 0x170a59dc45117e92ce6394838a96373f2c0d181ab090a061202ac0550ad60e72587c60316363842497c92f0ced1e7e3a3879e89f313e427d8b0e966f156475f4b3589f613fc1ed83d90022149c1ca4b2d8d9a142258fc4fd09f62bf258dcea50c512c5e08a8186962b0ba417582ab162307ec2a042738e12388405585d704e5205640a85f6961f1b1c2764b0389fa13ec57f44518c1a114257fc0e308a52bf61c28e3e95ef13ec27f8af58b660f62578c6a902ea0cfa575c4d30ce624bc75e432583960c941b94ae983b2090a283c4f109a21884283892f0ce52b7e389868c95bb3cbc2c441ef80aa07ba56dc5ed1f8112a62548a6c95b338240f34ad78b660f7256ac1d10fd12b4e2dd83de95a33c040f14acd82d6130a564c22f159929f62b28f56904719747ba480d875e017c1e1477f84ba05c419c451981b60a9440681e680171dfc28c81e10eb21d9c3bd800a8eff0a847e1877f0ebe077a3b5c03b0656033c12a876b0ece1dfc3ac82a50a32079a14fc4b31d09002e150829f0a42002c12a480d8ef61d622c5c02104c10e462c583908eab153c56742518a9e00fc0f3424f97622c145a181d317822e6401f854f03ce1d643bd87671046093c3aa8b14849f0cac4068251049e148400582a4901b20340064823807e153c0f387590ef61d9c00680cf10460cac152852104a209a45c048238eaa2d9a406c269162d201638187df8ce61e3e1b3878b8f3a209a3c3c1bf1da9074e5a181d30a9e2f020e9c1d3164e1e1c5e08fc90f1611945f8478b801a00fc3ef4669819a19a23c3cbc103a61e1c5938ba51f920aec01f8c0717e2075c0f14787801a084458b800d04221e1c5c382bb16dd1e1e0068211007e3f240f38b7d03af1d843a28e1083a7003415e90050a6e14a415c81d715fa2e7c10981e10eb21d743b3877516e61e2c5ae8bad001a074c371826906be1fe43c78bb70bda3f5c74c85ca83af0ae415e8fc9053a1e1c0eb803f1e321eb20ebc03f001a075c3efc21316c11e3e134829a8f170d5c1ad8adc8f0f301c2318bf08eab0d5c1ad85b515b91cce01082b68db317bc2c445cf8f160f3a2c3c291053224720ebcbab057a2e22027c35706b6187a019cfdb03c500365a9835906b6075c006880d047a148c2c3804f1782173c01f803315a1173e1ac835b0ae6203411e83550b9e2cb45a78553166a0d7c36c81830e66273414885a114711cce1ac835b1b2e076437481a916920f9c59d8fd70b6612fc376c60d0a81173e5c0854f06b20d6c406820f03c61d7c3c687610f52173c1ac835b101a08f457145cf86b20d6c2b9820d0036203411d85cf071e02ec5878183181a0b0c22e86ec8b9f0af41c7880501761ccc2e78af71716060c1a484d517391cce1af8bb08b9f2ec41a28349065613542e78b6b03062bd22e7c35906b615cc106801906ae173a027c523009e2f02334c0d10dd9013e1ac835b101a08f42b9820d009e083c5a18b270cd2050457146ed86ae0d647e482b70c1e2fe2334c03f0a9e1bb22c3c52306b20d6c2b9820d009e2034107823d1fca161c334854b0e662ce45688b11006605042378ff11c7a0e3a399c73315c6050459347338a9600fc376c1e30ec21cdc0388ae28cd32cdc56c8b1b0a9a00c40a081e30ec21d1440980f51776033c7e48b8c8b0f148c5e0861d06b20d6c406820f047608f42c3866908d2118c5748bf68cd3152c3348033071e1eac3b1878f03c62cd45968b4906be1acc1a446698a96198c568458786b20d6c406820f047608f42c381830cd21b665968ad101762bc2334c54b0cc700fc5b045878c3a118c0c1858715d22b7a30fc2650b9f16d4130458785863f2458180bb16f9148e1ac835b101a08ec5d2439f8b5a1d5472b41238ece0952006c1d7001a048c2a48547166d048e5e4854f169900360068c0081ef0ccc1988e0e81a71e0c399400d96a62d0c37186ed001a198409186870aae18dc1cf80f7073e0d641ad803f03c63ee43ad87250a4601b4069855d0496081a291cfe506b20d6c7f48adb0b0e01742f6820d07f714bc2e5439f841e08b41178faf15ad048e5a981d7024619841ac835b1fd60c74103855d073e034c1178ae281a700fc069439f86b62d4c1ac831d040e14947f581d7179a2b6431b822f01ed048e33086e306b21bb41ad861d0d0e3fac18e82070aba048c56c822f14f9048e01f83fb01a7078c3ad87251ccd00365a98b4303a200340918377007e0fec0f187590ec21d6c3e0877b0e6e1ea43928ad3100a208c237846908c62b545758e670b12198c334861f0a46173c06980531fe20e741cf841d079202a47c984050f8a1f7a069c2ef16a63f941a58ac9179e2c7c5af82b90b562e3c5d786d906561e1c15282a101a60b62575cfe50ac62c7c5ec8b750176060c57f4ad58c3a3f9456a856317a22ba67e482c295ab18747f08e6695a718741ac835b15c601747f5820d0a6209d21fdc03f06ee07441ab835906b6083c1178205040e3ebc5858fe9003214bc56a82610c0a2b4c0f387590f82148c2d683fa84eb0b2480282c2801b2d0c006845b04ea2b3e01f8fd28b171eac3b181e684eb075c5a98bcd0aae18fc07b820f045e3ebc56c40f796a63f940eb8bb50ac607441ac835b03c21d643ad87670f821c942c585890bda1bfc2e5852f0b6616d41068bb716ba013c3fc839d0ba6) (q (ReplayFast.packedGroup 6 0x3ee60de8fb8a0fb00fc01d8ca0a0f72414467828f110941e63818362a0ef1bac81684a11d26113429e44df8dce1b7c26f90758c7e1b227dfc575075d2566380870314a924d63b28959126a0bd44a247658eca3efa82ac2b120a941ce032906683f307e47c0506f8b7209824acd06f12b141ae292906aa0e30914125830920cd41be4a3828f12553dee8168f7aa0c7183c831506d9b8236c46e784a91ba141ae29385eaa0cf1bc437386ef0dbe419a2dbc5b707b941a637886ef0113022404381b4a0cf39e41065065834a0ba2831d0290919111e22380eea0c3232445b841b1175417e0d38340a0bb40ec447505b8dee134c75e505982320bb23b7c76f0ced40263109008a0af0bec1808a04a0ab06740cd86e70dd6186c15f80ee9daf0abc76b503189c240c2829c6310c3524be8008647125d3d560ed81d903ba3d52406c80d0771414667882111a3d413e36f86eb1fbd41362698bc8821701ec085504b8616407a824c1c10846142a113c2271851411e29885370bd5402608f86492011411618490229e3f0abc78f413385d20b9c0998208887f10fc250504383360dc2085c31b02154106084815ca07f05a481ec2a7067940ee0ec81dd05cd3f0e09b8e891f8540e62b685a4a06f0e845fb4b878bca2e1a81ac61d091940ce157833ca063110c5db502f82d239c2816c38507021272815c13705da3834814c1dd070a18642a05027862a0dca812c31506d9408e15582e8a04313a4364501f85563b627a7c30d0d0d34861148cd88d973d3c11482111a4119e621f8e5c8ceb19e4365867497ef10fc24e423197ee08c47c2501d839a1452281c6fb0a05406e18d824a816f02dc0da450389a6140a7f4c4a31fd2127280cc4c3034a129280bc41b179140562ab86849e5f0c0479750138452084461550118cd6374a807c3090d1d08d60688722843708d410d8227197540363108dd4a017138c76450098ede19ca803c9e3083e279a802d00513be107c4f25005884610a44ee50018e02142a7fcc13705d93fde280842917b53ba67748f6e9fe707cc1214ff180be104a3a6c11f0dfe3dbc7b985ef0e9a20947804feb854e0b1a50dc73d018d1d9618082f3143505263b281489fd304c422b4fe58612090a7f0c2a71ce13f6e1538e71034a0bb27e9c11f05ad3f3e26084bb02de39ba751c7091d4610da7bbc1bd1eed037606e81388be31c142f8850a9f872f647e0c3a10bd53ee63808e01829238043394def823e3d323b9c13705d500ce01f803283df37bc063418f8ad607ba0a5c7730eb6078a0a3c14b031e051a71cce9d1c7209f27dbc233043232ea7d7c99f1f5e26ba7d9c06504153ebe20d89949f5301a41044f93983208746114f8d9842086c65c4f21815a3c82283c6490a0d3dd636f86eb0d193dc605f8c589eaf192408f8e0e9e9f33ec10e8cb89e97017402d82ec9e8f1c040de850a9e7307346fd4b8d823e2e32797c1bb1e313c86045827c9e331c2477e84369e2f1b7c37586849e1b24bc2854f018c9219da772c2b903093b5e0b4833c8be31fd440885f0961f09ec2f540078aca162440188070efa1ea4003838c9073076441c44159c72105228cc467161d0e7e303851886f70dec1cf4ed59f563ce2752c2911df514f632a853c83db08740f64ad9806e2b62283c6f70a0d399e2118f4a9c9b109478b4e47837e3b5a417cfaf105d2ebe2b68bae8723153c1c84e3f8532393271ec0ab1e1938de0b18ee49803153c6004e218e360dca0fcc13303f129f61118a7c9c13177420b4deb8caa3ea26cbc1c91e4110de3848436989b11f47d94c158e223aa2606c4fb1bd5300601f838c97f3153c23583908ff3119c3fc4bf79f0a08941198c2297b7263c21189928a7b14fc29e8ded00520ea42514b6b8a8e00fc5b54bd98cba3d1a5e8c56d0ade1bca5ddc4e117750b5e32482d6979f13747784bcd8116021c1404bc98a123d242034bbb887a2ede0b584be976b07242874baf8b5e15442a0406380c606d20fcc1f905d52eb611882371f192eae054842308052e765ce8b9f973e02f40608c66973f305405f8c3a973b35cc5c9cc4d017631f25c7c30d063a081a5c6c1bb02892e2e27884f515752e262dd809709c60f7a5c3c5e10a812df63738df290531c244144b3b815210942e88406966b183c3214391807e0e4258dc70b0d090c9638b832495db18f43454ae1863e056a4abc2f505e6255a3fcc03b161d1f6e38081bd0fb63e4a3f4ce3717c91cb630684588e4700ec70481e288a315242c4441d951e108c556437983a21fa472387f8805f10744ce402d805a00bc5e2846f181500be017845b167500be0168465178900b62ac845b005a01142e1402d88b62d3427e84fb08a200bc0168b9308a500b60168ae108ce2c6c576402d81e200b422d8b35168e014c1bc8549045e2df47f887230eb61cb25bec22f0a92074407981e30eb21c845f2808316111ed63da876088a3116c5be845117fe11b46054b7d97fe11845fa4b758a9208a456886d896e73edc0f14b6b845a078a5b0c2391cf512a622e83e709511cd602887348db3152411486d883db159413482cd03d92d7e23a84508ac715942b18b4c96bb3cbc1c6405587fa01525a9c77b05412d3e2a3838c8e93070c38483671c463a6a256c749029112ae25684ab1c1d2d3627e84ff16ae3a745eb4b498096) (ReplayFast.packedGroup 6 0x28843f786951c621f0c13b8e3d03d2294c7f28acd089227ea2f8c1b9027217142e386df1d5617742ed85d902be1b9c14690050be2251c43f8f5d0cca2954180854113be3b5c13289c701be0d0c6d08c7120f20fac3ca887190163e9a2f8c1390bba0a3480281b90b8a171c2fc86df1d56176c2ec815f0dce1bac13287fb0f160c045259001149a1fcc3a5887120de006401290710a8201b47b981190be20d0c82289b690e31b9c76b903f10e23a4a3c5c84d125e278c2a084d31dae27244ec8f828ceb1e2c33a492192420a3449e493598da02ec62045f18232047c82285f08ff7076c13246af93ce0a34520466594b20a344fa45f194120a344e1413982be1b7c75589290b0e04e47b081b90dbe3aac4f890010fe6208438086df1d56220c13281db1e3210c417d8a4d0a0f160478041398a0e072436f8eab1106057c37886ef1dca09942d781db1cea098483f80190042023c0da813913f226fa283c6df1d56057c4948587128a17c44f481b90dce1734132893520fe3d8c2838301143e199426284cb09822942332c6950e0213c475e87ef0fe20d3c40586650d69141e36f8eab02be24a42c381b9128a17c44f4893504ca41fc7b185070862403c4df45078e021b9c2e685070d5e3af426284cb0316130408a8aaa8d5f19241a8870109e21fcc3f787fb10421d5c1a7879d0ce6287c3578436926b057c13281db0dbe3aac2c389290372220c37381691dae40fc19e8baf086224d414e811f149a3f4c0608f4c8be31b7c75582990eca06e421690010fde0a4414c870109e21b7c75586e70b9a16bc2f88581149a10c481f89c5069e191c4e04f619d82251278cc6f10dce1bbc36f830921023c345d78e791fc93b960e4815f0b5e099437886e70dde0c2481f826120fe023c7b481b5137e12542a882c305c23f9273ac6e71dca3b5c5d78a5e940b04540c549f9a0d615442ac8f1a929318c4163415f8dbe3b2c0af492d925a0a344a4419589ba3b220afc15f014602840ca86df1d5621fc4fc83091ce927e60ca86df1d5621fc4fc85d90bba38b405080a302be1b9c50285c70b8a297c03a8f5d1d2600a4080816505623c64163860d0986415427681869ebb231c146887c9e333a4c014863305620b1a43fc87f051a2322502c15f048a28148334a558e06421a50dc6f10dde41a405b4a01883e2a724fcc1950dbe3aac4a286df1d95276e7ff89db148927a63b2828d13f1276e14689e8939f40446ea49bf8b5e172a0cac6df204a29540ca49bb838240020cac15f143617744de89bb0382276c380809b0a161fd439e80c700da092a063c1c1018e065405480a7139e0c0449049bd8852108c4ee828d146526ee18d89db1436057c04d85dd05de0704380850b0fea1cf40ca806d048a1fbc3e185d91c5a13c42e6830920e241cc03085c7137626f44dc83510c9229343ab89490d2625024dcc9fd137227fc71e8a00937b1bc437386ef02d613040c081b49377026c0e087010a161fd439e819500da091483987f310421fbc27885cd069a0a3478c89bb0c9229343ab86730d5e24b24ddc6e70dde17344dd89c3137a0d0c73389b7078e05a47b089bf030213020cac1c1018e065405480a712413cbe09690769437286c52ac15f140d286e36f902514a90656380850b1d6e1fd40ca8a1a94ab057c52a88830146028473a4f0d8b5e3ba62e485409ceb2ba437581f914bf092c121805d20cd29562c389db02be27c41848a4d086127067e189d2886310c414c89c0949b1c047748f7693b7057c4ed8a0780f6406a4f1ca3b051a278a4edc6df204a24ac36f9025125217744ed86df204a24a42e3892f0df617747a281bd02be026c28587f50e7a031c036824520e2281603483c093f70d4c1468757140e192c52649d993b20d0c4e449db9eba0a3480349d583de1422497c9fb051a297a443c701125d15b607684568863221c502415f8dbe40942b6843100f609040ec85a111061bac0af901f175d057e839815e8fb70424164466f8dce1bac1539065067910c633784308ecb297414889da8cdf16842cd85af1d82172a218c56d0b021bac2d088831252161c4a2876520762754180866f175e1bac81182ab026e10c44e9466f885a10a451c44318c8e1c040de86e70dd640043ed87f30862208430d861d0cdd275637585a1110640ec2c389450b0227544e9813720462eba525c28d200a3cba3b2c5a10b0e24a42b68a4b06020bec4438764949716842c389450b0227544e9820f19b2292c6c6854f006610a46c94a4b8dd60edc1d8824120e6128a443c29113712136468828d110d211e426828d108d270614689c08adb168436f8ecb0dbe3aac49480a101460bbc2c089450e0207042b689d30c8e19dc41287f70a1627c6214842d13db27841468a388adb15b437589f113da232c148887493e315b43758299051a22044f6cf7b074216bc2f545f1885a17c24e9c9d305220a3452549d58e0206f4702864701823c324a2c9d5053225124e9c9d3053227b24a3c9f3051a295a495c947051a24aa4eaca55051a27c2494c92914b60a344fb4929853239d22c3c5871251251614889d4925325141468928973f1bac81b8b8697272e7c5c950898202061280cc6e70dd64062843c6f714b1421619787569dcb05a4772833ca107155c2e550818c620aac161409984ba026283fc09320dd)))) (q (q (ReplayFast.packedGroup 6 0xe3c3d3843589e613d430184349c7b02340144e3189ea13c45da8ab911e238c256dc087011a37ca1ccc4f709ea0e623f5c08307991f4607180288f9f13dc27984f509e229ec5328a710a1e0e840ce849e89af13dc27984f10f9e1f443e487eb085e2b6c26b4e319e3a00a23d2c4f709e21e92703c607054537ae388836c872311741c84da18ec62b225a9c7050a11002e10982cd03be002c3ac852116a536060e18ea29abb0d6432986f29a2716fc76e4ad3812e2b4a686c1cd0a1d336e0cf84169823304410649c98d96272265dc6590945189e2a68626996702c410546118c2a184437947cb95ae037c05682808f4b30043d2842e8297052c14d47a58f961e92658c60b0c121bca5d4c10102263a7a517cabd068628ba5d2cba9174a06d2327c64f0c9a1502638c5c11dd131162d1831d0495310638b831906d9032e0df80ca987b06fc05487070ba210943a044e589ca1432612c3a11082308e0d68416983b06fc037829301973b0c0654c1b8532213260cc5911831142e382850a9833166434d496987423d6a285c1c1085a142a4aec02307bd1d262678748929b18ac58d49478ca2128a227c44f098508b64ae8969051a2622110c947129a08b41108cb097ef15e4379495d85320a444ae4bed9f5600a474f805d05052c564c5829913652c4610882251a250a160ec8284937306fc4dc472d89221cb42444b0f837e0d9207ac03b03c6381c07a49479a9e251c662473d83861cf2577c7151bf52bae2a8852f0b62390c2d24aab8ab2172a181c3810605297e04b8f631efa00a24e2c27b1389297638286fb14b926f623787548ff315343fc495984ba39f22dcc5b9137910fe32a843e8dff1bfc4ac4a598cae408a52ac2fb1fa5294e3548f1e94a319545fb4511839a1442526c6572095292e350903094831a8c76b4a218d3a402a33cc6550cf11dce32e8772943f15f47d44a1d826237aa255c4f30955286637b8aea941310ac77d494d9a1a084c6684947842e340a181c5750a810bfe4a382ff129a28ea17fc2ff060624ea503cdb719020fa46e4494d85fa25324ffc3ed07c6357a4fdcdb113f30fcc63e49f599e2347c10b8dd293d3053c0da49e798fa37041f48db093c733343aa8d6093bf025c13249d987c2354a4e4cccf1afa085c68549c789c63a124e2c05d1281270e37386eb094a069425f49c193823572210cfaf005f1084213802e9383331c10b8d0485f30be417882ff143124966cd821d1a21205e40b884c8d5f1c14357421b843624922fac5f5109926f62bb8b0e8843264c210898e902f205c2f949b98bea3b1217cca5705f2280a4dbc98712e60bd44d845f5902e17d24abc08517d9252e195839e8437086c8098f9285170a2c14a8874928f24444cb830112fd24fe40f8d4a846f09447738c00845f0b2416d82c68447088c1178c231832088460e422f845e08b41098c2a845f24fc6224223844608dc10f822b1975088e1178cb30446336a117c22f042a344a4a0c577041124fe10b8c24927b085c57749339ac635fc2378c94926330f41168c1a925f180c314492d8f6e0f3a495cc3b1a1608546674925987635f41118d0a92470f8466549219886336410a8d108adb18642b6491f8dd640b424e84490bc52476042876a91230c044a546758e0619d41b3488d838606ec427413992ae04e4180893290ff1b9c3759052909b1c1c1b3484798ce358c6b68ccf0fbf0fa4019c54f00651e2e17a8301126117d638385f48ecb35ec6b18d6d095235e239ecefd1d751cc66a58d7d0cd635fa393c7051cc51abe39885048be71c1c2f9466f8e06198432489570fbd1996184903b162904de184903b026e1dcc8118b108bcf0e041bf83ba8b870adc15c832181da1232187c5e70c623c320afc2571ebd04e64ab8a18818f031c2fc8138818f1b7c063832102be1bac187903b1106407c5d78a0682bf170c0af45f18aea3f020afc0c702be0c6c03d824120ce006483782648b87031c2e1830f0cdd170e36f80c70642220c0af86e70636170c3fd8baf00f60abc72a833c8b870c6c52f44ad8de21bbc2dc826120fe023c0da427793d20a643b24139940e031e36f8ecb0dbe3aac09c85dd0bb6176437385c70b8a031c496892b1242211c37b8277109624744a1893b0a8207044de84d30a121fbc3e18e3d1e1625041e28acd08861834806893e84ef1b7c7558921015224ac37b88470dce173414681bf108a249c802891f0a82134c28487ef0f8610141e283c7124a2b34221860d201a248a063c1390b8a171c2fc86df1d5617742ed85d902be06e42f880c7128e21fc7ae86650a821b7c7558a3f09ee295437386eb1dae099450e80df20fe41bc00c907100da09dc18482ab20460b0c6f386330c1a130c27642778b9a297c50182ef0c92047c1a784ac818f04e42ee86df1d5617e44de85f1037217142ed85d902be1bac13287fb01be09dc8008a4d0fe61fd43a5873d0d5e41bc008807f00320094838854100da031c2e183090556408c77582c08b8717fc0dc90010fde1f0c52687010dce173452f89b9111a22444fe89ff05de40c4566809d1cce3adc2e190290e4e0fa46c046af8dce3b5c81f88931d2509de09c85dd02be099406f824d0ff61b7c75585f9137a13c42f881b90b8a171c2ed85d90dce1734426892f0d5e3d144f1878b0a821bec2698ed70a12) (q (ReplayFast.packedGroup 6 0x168c54e899d123e253c4d58319147e0a5449949ab89ee13c43448717147e0bf45d3491f863e05723b7cc09089613dc278829f01220f5c1e183bb0ae210bc5468af3167e2ff2225c4f709e2239c1eb83bb078615c4472829f09ea2a44048846d0892302421786a50732112c0b984c10ede271c550476f89ee13c45468621153e16742d18a9d133a042436b84f7032613c44a78c41147e0bf424ec295102d112e27b84f111ce0f5c1dd88e509ea2a44048846d08960ea4089802888db13dc2788c09053e02441eb83c3077615c427a8a91085e2a3447288e70d4a12ec26181a50942194454f8621167e2a82217c4f109ee239447386a509ea2eec54843d789ee13c447388e509ea2a440488399053e2c941eb843d091a010c5338a51076a2f2c4d583ef1ff62c321ebcc09053e0e640488b2509ee13c447388e509ea2a442778a8d18060ed4591846d093e127454481a5033a06bc098842f09860f5c794446d89ea13c427b8a9101222a34604829f164a23942778bd90772283c591846d00ee01e40218041129e26747248af319160bdc5fe81eb0966279459f835b123e2a843108625153e16747218a9d17462e8457c842b0f6d11b6604829f012213dc2788a8d07322c941dc8b2309ea2a445ec8a0f0892239c4728b2f034a04b46f6894f169611b426083d70a8216443b78a9e964713dc27888e711ca1a743528aa10b222c8a5a5c4f509e213dc5488a8d165e04b409a8c09053e024459283b9167e2a843108a9f0b4601f259fc4e301212cbe604809109ea13c427b8a910946251c36e86e5153e188455084e309ee13c46048a9f0c421b245504b2589ee13c447388e509ea2a441d9804514a20e52591c621153d294621e8a511ed6127c3728659034a37b42a083d709852c4e5c38411082e0f4c0d68cbb0a812b0e0d281ad16fa130a545c1a70816130a4aec49f093a06b437584168edf0bec3b743cd92ba1502048c4f309ea02441e68a8b1d822ada545c09109ea13cc1e68c091d961c5455a86211eca2a8a1e6c09118122a2c1d08ac316260f3458ec1c915dd2c4e760809089cb1c3c2724ac39eca0242545cf6503922bbc6fd86dd0dbe1c3c2518c23079929ee1cc8c02879b13dc27983cd1515024627884f314f602442158ac281232dfc27b84f309e22a5c2ee8e09082202441efc5b307bd2a265448bbd08de2c92544c46315112c0620884130dd62b560d684a4954f104420986e7034e130a54dc4f509e22ae454cc4f509e22a4e2158a729513119c58e4a718822104c3738f36897b12ec25e86e71e7529960ba8ee08f7313dc27a87b894c72ee41f68be687c70f841f18bc693572fa41f08bca91bb10ac55348db94ee29e43108a6a879b13dc27983cc8faf406420846a58d421a942a047d38bba37ca3d3c54d08be1acc497467789ea13c433b8a490f4e0bbc71087cf88562ae23d3c4f509e219dc52487a7085601bc55c8ef5135519de36a81930d9e0c0433b87a7104e1e74060836688db11bc2368bc68edf1b540c981970d9e1dba3dcca891526188454a443580a610d4580839a8f6702541ef47a78daa064c0cb86cf1c05135e3758409094910be2b786550a810f3654c862115350e661e684d707323cac583439998120e64239845b085e2fcc21a83b30fae1e9c572439988b60dfc14f8c090f7201141d98bfd160e2f541cc87b30f621f4c3dd843517e61f3c1318b6907a22f8c7eb808d088a10f456a8e308f9f1f3c1f18ffb17c51f3e27b84f30f9e29923f5c0b300511ee61bf8581053e302427a84f117fa2c1c572804907821ee423d87eb07c62f8c7eb808d15ae111421e83a500523d9447847b988b61ee45f944d7879a2c4c1bf829f181201141ca83b308b6135c46d8bfd08e610be5ea842f17e5236e14f84f709e613d427884c507e2122c3e788dd14ca29c453d8b9f19b6143a3e7c4f709ea13c4221843d11b629cc531850f170e336a26bc29f008a0e5422d8c091d7e11ec5fe83f10f9e2c6426b843517e52c662d885b309752c4e05e8ae495e711b459447eb89ee13cc27a84f109161fac46d8a7314c629c428683a308863cf4567c5b30a811fae27b84f3074210f453247c98b020f023dcc4350fae1e9e6d08b44885f0e645808434879b2f0c6048545079a2f8c21783ef07da2c1c3d387b908de0f345f187a70b662ff40c18b228f731ee45678b4a8f7316cc7e88acf167d1e9e2a287a7007e00f45a58183162510be60483cd17c616cc3dc803f0072151427b84f1165e2bcc2f7842f0f921e8c1c48b1908c63f4459f47b99812151427b84f1071a1e8c3e48ad5085d0f362a284f709e20f843f58263079a0e343d087a31be21f241e8842f0bde2d621e6c3e109ee13cc2788003007e0f3459787b90bde1f2421747eb8a8a0f8458387b780721fac3db838c87a313dc27980850b5a0f425bfc4f709e613d42788ab107422a5a5bbc2671fc50a7e2ac829e8f4b13745da429f9786395414f87a507da2ff258ccc01071211a45a547a5968a1e9456ac5ef17050a7e5a28c0915aa2c641f08543007e1e9c2948527159e11bc583829f16452c662a18fe695ab150c01f87a70a520fbc1c687a10f5602fc6f887630fd62ddc56a8b7f1cc62c623f5c4f709e61faa591cb231fa22c9214fc45b08d22ff45f9829f17c5398e23b829e9cab154460147a788c6) (ReplayFast.packedGroup 6 0x23dc05e840d170e105c0d683ad009632ec1e8440d8ede012a1d6c09109e213cc1cd88f711f202f40258399075a2c04208860d170d0eb61d080bc873702f41cd83a114e10e6e05e809100a6012c27784f10736069c0d8840d1962121c3728659097e10f44768622873702f41d686e707350eb605e83ad0122014c02584ef09e2135c1d08417138610f447683d089af183425f81a50352135c65840bd812213d427880bd0cee014c04884f109ea2a9447888f309e62ac40258557149605ac34e8115030e1ec62ee819f0746105a34ec6a50a820f4c260467780a6024427884f5154a13cc2708ab081233d9433b805309ea29ac46e804b0bba13d4029867709e62a8c28684db11d613bc34e809119611a762ee85570c8614542ce819f07aa37cc1d183d08cef37ec0ce819f1d8d19be23a83d6896f12cc1eb446d89e613d4523830112a102460d08dfa80a73b2c048866100a6116c02584f309ea13c4558846d096e12f42ab8642897b182c3068bb6896f014c23680910cc2116c0258ff509e213d42778a41092a17746588ac706aa28bc524446d89e613c427a80531562012c27184f309e213d4558869d11e223cc22d84ef08da0f4c34e855702d630343068fed0a822e1c0c3819f03422fdc20b446d9f9e183425e419782ea1aa419e40919d9613c402984f5171623c4479804b0c6e18ec3178c41170e29240488bb2831b1ae426a8a72812313d427888f111e613cc5588a2f15e2097c327818c80a7014c0cf81ad0122065c6fd84f309e22b143288840832f13c4279804b00a6024423683a1016a27bc0d8819f034e13bc0cb8e9712ba2f646088a17189a2d547d181eb00f626b21eac3b91f6a0f020cbc45b0096187436a84f30326065c36784f112aa12dc50b82fb1c0201bc06089ad0cde0f5225bc61d104615b470e82ef0612380403789ac88db3c54029409180a611b424384b70932104425983d30cb2012c278867701221dbe2ad8553077119de22d84b88c470f4402544b980962ff41f683f117862c1c2ad8ea0896f11b4029848712ba126637284991515121e0d881ad09de1bcc1d084a5096e1042236c053035a1bac20784a2888714b429f8642886b10ac4d7442f8aa6190a1d6c5e5075a105a1ead025149d014e025805307360f5430683d7874225721eac6eb08b60e847f443d18706155c567405380a60e6e1d0841681230e0c30684b30a82143446f40538732012c048860d0dd640b42f085e500a615021ccc55700950246375895d09421024561405380a63b2c2ee84f1085623fa029c4f100a606746fd88de80a71bac420404b80a63b2c025805301220e6460484f70dba1b6c38c839b07a20f54287819b033a130425183d70ede11b21ebca8f085629821eac09109ba014a1e8c4d91eb20674287439b80960a7e36f86dd1849038e2988535075a2c4a025c05309ea012c07187150e322afc2158a7681c73b2c029404b80a6024414f8c0909ee13d41cd83d10c42038c2868dfb09b6067c54a804b1be5038e60483d10c42014c27a87190e1e038c53c404b809611b21e8c05301220f4426c8bb487a3014c27a8a6b1d961c6446e439b8cc2014c0488c0909ea1b7c28684db09b2236c3dc85dd11ba038e310842b1581014e0488c0909ea13c4029839b07a211b421783a107aa10d402980af09ea13c421783a111e20f5c1c283a501c600a420784ef03620f4422d829f01220e8c35284550732300c086895308862e2c72182c2888710d402980af09ea13c421783a111e20f5c1c283a501c600a4023819f181202441cd83d108da0e643118bc317c62c1c33b87b6886b0f4421783990736300c1da8ae5018224ca217c053181202441cd83d108da104420986eb0bba06b44208a9a87af3024048839b07a211b40298aa7181202441cd83d108da014c14f84f509e20e041d083a311e21a9454583d59be6177405e43d18736014c04884f509e20f441eb83a107aa2a921ebc3d100a613d4278895d154a02441cd83d589c2121a1e8c39b00a6024414f84ef09ea13c41c283d107760f5c4788aa5088a110c5c38411082e0f5425c84b3033e06c4794849087a30e140298091053e13d427883a1074623c455286a508862e1c2a083d31be6069c27084c08737014c048829f09ea13c41bf839b07a210bc1d083a511e22a942228443072600a45c383d5015e37ca217c37f09ea13c41eb88f1154a1114221839308e62e1c538841707aa1faa1ebc449087a23b458943d187360e6460484f709ea0f4460183b115ca2fcc21a8bd487a30edc601439b98120a7c048805300960e6460183b10822104c37581ad1082014c2ee8a9a817b2a4c55c404b88b60e540258af317fa12cc594846717e5014e1eb8a7b089610bc53d83b109ee13c414f8399012213d454888e511ce0f5c05e86a5123e11242a08bd515ca2f8c029839b0f621eec1e885b516d1247e26181a50ede127a05ec42f09ee13c447388e509ea2a440488399053e02f4546839314a21dbe1d88c0282df05bc014444b89ea13c427b8a911d2e164c4a7899d00de2b9205ec29f085e116c75083d715ca02f4583442f87ae13c427b8091053e30241e183bb0ae210bc546844b08db2f0c231846917e612cc5fe444b89ee13c4604829f01220f5c1e183bb0ae213d4548842f151a11b424c844b0ede2a843108a9f0b3a))) (q (ReplayFast.packedGroup 6 0xa7406b8bc1001a098c2da8b0504c22e04008821103be1d8439c808317f62cdc2ad82c68107020c1f5809e81af035c5a181d3173200fc2a7835706b62ec41c3834b03ce1d843d4839116ce3d8c5f083e907190e460f387590ef61d9c040832b04aa0e7c72b852117e22f84152860d08ea12cc0668456870f2d0c0e98b991762035c01f8387001a06bc0d881a103522c14127826316ce0cac00582bf17490d2e5fd8b4301ae00fc2a786e903520fcc0f3839117f21d845f88b270e7231347de84c11fb22d9a06bcb43180e14bc5d8803f0f5a1d8439c835706b6035c5b38f630b6a09845f0807f07d2027a06bc03f0f5a1d7c3c687590ef61d9c0e98b990c0a2b2c006834b0656188c7308e65054a0b4416985a90b5609bc06b84268a5f2d0c5828bb104c62d9c0e98b990c0a00fc2a787ad06561d643af839f0ece20045f88e5717c216cc7eb8fd10d863ff45fd41d39f922fc40e9852f180d074e7e48bf1070e074c2a7861d057a2c9c334846515b11b0e231846917e212cc5fd469789fa3c3a337c613056d06461e3869702c638dc33787e703221f14202455b88fe156c1ca46b99a4a34e41958d428d63010c3e846a586a2047c3a7469d834206bc0ac46778cae0aac176466f8a121f9425843238e2e0c8c1b646398e360db2316c6a32065188e302832b0541142e14885d30e0a142c2168814828f051c0dd8f228be7036c703452f88c61d5206ec0dd036914ae1f783e917b913d627a8c6918da0f8463544f59c56362c1f28d8889df110c16144db8ada313416144d78aa212dc2e544bd8a8e152c6f044b99b1a36542328c98896f14bc29385a487a70ff41e9449d8a6a14b42d244998a7614b42e544878a7214ac2e5428583b60a12236ce0d1bd1112e5ec8a1f0ee510f60b38184884f0d1c1a286b1037e383a206c035013d0f8e2b2858887af3f1c72e43d387c224b460043cb8a9a2dcc4974399884e2d4a1b9c5591f890d8e2858e2318350a7e0b581c909ba061a0c9c19d06e5063631c862d0a81014e74985fc8097014c0c6819303922bbc28a8f65092a012a0c9c6c7009506365da805282e71c3c26d850c82df05cc0b740bd808238f2029c4f509e213dc0298a91017a14c41d383ca817b063427b84f100a613cc54b80bd09c62a84262816b0732239c47284f51522012c30e86d10d9e1a942a0860d0c122b347068e5d0942037c507894f033a396c35a8a29106e420c3ce81931e0a28fa0c9c1930d9e0bcc1a18362831b13c402984f7031a13cc54b80bd09c62a8427084c50732012c30e86d70da21b3c29b8643188228fc1e5829f078616042ce85a3153a267414a86b5101e17ca1e5c4f709e2014c02584f3152e02f4271839909c2190c6208a3f09ea2a44328818d0dae064c1dc8f1317b216042ce85a3129e283c54e899d05e6127214fc3b50a6e13dc278805309e62a5c05e8a6709c20e64025842b153a17641cd85fc831b0e6402984f709e613c454b80bd09c20e54022801100963f2c2718aa111ce239414f86a515ae2b3430686430a82310451f85b515e2063451443ad825a07140ac429f89ee13c427a8a91074e112c1ea40bd817a0e6427b84f100a6239c47284f5152213cc54b829f00920e545dd8a51074e1a9214fc04b017a12140c540bd8096014c27b84f309e22a5c25e816b0732239c47284f5152202f40488de71d110636025861d0da2064c36783430d6e2bec41b80bf0f3a0d9205ec04b00a613dc27984f1152e12f40b5839909ee13c402988e711ca13cc54b804b14ce0f8c048852f1c5a298a048c6a507a21302029c053053e0e6427a818d09e20244029804b14e602f43e7839b8e261c3432140bd80a6063427a84f114e60e6c1cc809111e223cc05e8f3d07a6150454c8ab90f6205ac58b439b873213d40c684f111e223cc05e809100a61b7c36d804b08fe11d41cd83d30a82063427a84f107460ee42c787ce831b1e9405ec05309e613d427880bd053e2ac205ec04b0aae014c38780bd0cc202440258f650c8502f602980bd09e613d42788ab10e2a2ad205ec29f00a5024602980910e3a1c3c38c8715031a012c30786dd0c3a1b4427981930d9e13d405e8ab7148e2ad41d68d0d098a0f5c1e582ef05ea3b6450943d789e613d41a18c1714590f2e35c8eed20f10eb627a84f315662ad45238ab70096187436a81930d9e11b41d685810ce2209c3ce88190686290451643ad8096187436a81930d9e300c33985ef0f1d0246278818d09e6014c36e86df0096183427a809115610636025860d00a61b7c36d839b031a0eb425c83cb00a61b6c025860d031a12fc0d286dd09ea13c42508a728797014c36d804b0c1a063425f819b0a1d0eb6319804a831b012c319805300961b0c36881930d9e13d427880bd09ba038c55e8aa50c3a1c4c38d8abb14922904517818d106e1e7483c830105ea254c5268a14873710445458df281c714a41e540bd80a6012c30686df0dba02461d08ad5082d014e02580bd00a6183404883a11601014e05e804b00a6156c2a98f1a81230eb41cd84b70179014e05e83ad081a024402984ef09e2038c476843d07ad10361c2838307021f5a071cb8701c62c4c352854107a637cc0d884990de50eb61cd80bd0122014c02584f309e219bc554439b817a0e8405e804b073618344ae439b89e60244278839b11f2) (q (ReplayFast.packedGroup 6 0x36a41f18d14800b0ed46f48661103e4074002842901e7374c1f18d1e800b261c17a897280070e441af8001044a015c01f854f03c61d743ba814b04ce1d7c3c687890eb212cc22d842703a20ddc1da866100be0e5c1c0806d000601e45748243018e07a42be851f1fc62d3418281b9000a03cc09e800b08b6198401083490d5a188441c84950a42099404b8dcc81e703c457485fd0dea1b740fc807f06920d1431084d50d2a1ad4419874b0286046c08e8720800b090c57482c10592183c17182e1000a16f404540058aae12542e0866480070ed41c0800305820b240ee860f000a37ac045c557166900164c485c50736014a001c05f0086042403e400187220ccc1198cdf06be00042b28cb9000600140798a1e800b0ccc0008565197207640458c890086017c1c08005027b04040144005866619ac67e808b19120af466b80010aca32e433083910466337c1af80030536099c7f182cb0a3a38747f68cf701b60a8c3c087a91d3a031c0ec80570a8e017c1c0802108fa02bc1c68df3007202f462c4003866600042b28cb90abe147428d866b19fa022c64482bd19ae337c336866700ae151c3b887770ef61ea400282a3059e0b2c0018fe2800b0ccc0008565197207640458c890086015c2a3805f07020014066838d08fa00a2001c7710f9a1dec0ec8b41168a33c41d9805f072e0e04152832f065a0cac3fe87ff19821f743c882791db6000c67580970d6233dc1be843b1cfe12c2001c7770f521dc46f88b41168e2d1400583e1071a000c01c83cf18b20ffc70d81b703310006199866b19fa022c64482bd19be0d7c11980570a8e0e442c4880310121dec3bc8001027a0b2c230413d99ae0d7c14d82671fc638747f685f319ed000619982330722015c2a38589100e1ea4401877d0cd633f40458c89057a335c0218cdf06be0ed41c08cb904860b340f6826b03e23304172800103b604a423e838c8117337c02b8333011603c467882c11ee2077401e854700be0e040208029019a03b467b84651ca1022e1af8057007a0ccc33686670466151c1c8807f08fa0e343d087ab0f461d9c397873b0ef21c9420685890a3615942af8c59011633c40258b41198232e412a851f06620c14061813d04a511f602b847d19e20fbc62c452187c20fa463e45179b820fbc63c447d8046008402f8381017a33ac1f08cf088e302fc6414333876a33ea150c6dd0dd617f2135ce6912dd015e1d983b51b720ecc02b8d8c84a70ccc129826b1c1d079602f8381087a071403e40578766015c67040f794b2150202bc3b30cd636ec5e18bbf1b6219b433382330722017c1c0854900ae0a846c181dd057a367c83e8ca106be07945ba814b0eb21d7c3ae85650abe099c3b387890eea346450f8fe30a3e01e415480c3017e02e4182802918ee04f405e808b1b5a34cc07b8e56854315243358dbb1b6208cc1c0829d03c2145c3ac875d0eb636d43bd87750e4a183436c855d0a3a159468c81d90a3e0a8c0678ca108fa3fb470e8d131421015e1d9866b1b7636c433686670a42015c6c185490cd62f0c5df866d0cce08cc0f085170eb21d743ad877b0eea1c9436c851d0aca157c68c851f05420a8c06784710fb242146cf451f85960bd4230cfe301e7099c14d40578a9207441d98bc3177e36c4119805f072e0e0403681dd057a367c83e8ca106be07945ba814b08c21d643af851f0aca157c1338db50f121e3468c8a1f1fc603b41a2834900f20b2c014869501720c1403f87fd027a03cc02b87208a43116c2a483b30cd636ec1198db70cc2155c3638ff5166a18346c18db50a2f036c0f087590eba1dec3ba8e0705960bd4166829b16ee3462259c22508db153c3314427844a00ca1c8c3b3076a12cc2f6846d0722109c28b85ef1b7200cc2a7803f07da0f840f18ddd1b961d842d98fd10f5237641c784631bc21b1c841451788da17b43308dd31b62273c2c18b6b007e1d843af87a90f1a0e3c22d84950d5a3fbc6d24427872211b42f68661084e31f46d889cf00661d541f9845b092a1b1c6e844b39b2617bc6cd446d99e217bc67d44278bde320c6dc83db87de00ca1cfc5370a5218c42e543918466089467d4387860e3e7a1a5c71b1d710d1e09081491f41096e2ee8fbe83cf1944250412b82563eca0ebc65d1ff1074e12d8830835f11b474e40d78b2a193a069cad31ca60f6a04fc11f01a62952041c2f3051e17d2040c1871f960612005c00d035e06c40d081a900162e647e48bf101022fec5d88083164e0ae415e8b43174a301c10987a70a9a1f8440e40839686002c5cc8fc917e202045fd84611762034400681af036206840d4803b01f219fc3a2875f10361e9c60382bb174a084c7d240818106035c5e0800b17323f245f88c07166e0202041c00b1732035c5e0835706b2183c15b80130ab502065a18b270a9a00ec0eb81e680172d0c5d8829d01ae2f040418b670016027c59382c700763f2c58280810722145c3b5409f81ae2cdc5e0400b801606840d481868017035c5e08485001600c457180f117f6068437185131762020c5b3832b053a0034374835706b60d5460382c30d921acc17781531396288c518893904d21c240a3400b97f606845d8808316ce0cac00681af036206a40058ba5057e301c3d686b30ebe1e341a34083810600dc1318b0481070d6c1ab8f6317c2) (ReplayFast.packedGroup 6 0xe84148896112ce109459d8f491e8d00be0f280d305ea0e3405e83b300be01b40db81cb00fa0044020802f06d20002017c5ed02c20e5c1b682ef07220e840178ad713ce0cba1c8c391068e09e6148890a83cb02f406981e50e223cfc02f83810b92170460a807d07ae0dc400a8043033e0a0c37585751f7e3c3425090290c1a0b1a0f2c0bd01a6017c0f2830704f107960f283a7017a034c02f83811de60b3403e80150082010c13285b507ae0f6c25086dd0dd6015e02b837087b73f1c16385570dd90f5e0ce81ad1efd0e6e36f827e83cb034c79f85ed00be0ebc0a5c52507f502f6069839b05ea10fc05e814b04c609641d9842708fa10ac4f3414b80be3cfc1c0827d04fe02b47df84b30b0600a205ec39b03ca02f4193815300ee034c17a843f1e7e0ecc02f83810296098c79082a304fe00a42ab86eb0dce3efc7af83d70291052e2f682650b6a095c2e590830a520b1c2e18fc702960f6a0f2c5ed01a60bd4116841501a60bd402f85c9017a0c9c03b8153087e0a8c13181e4887f0a6442f40bd8bda02f2213c5ed0532023220ac05f01a60e6c13c8f3f06b217242e083131f7e0a0c13f81a7033e06cc1318f2703090e6e2f684b086270e9c32e902a84f33cfc3b98fbf075e0a0c2bc8f30823b177c08e414b995a321405f8dd481a7157c6f481d900be0e04069807706160c4c1718f8081a737a450f857d07023a34069830703b208bc1b582c10aae067c155855a81a737a40698e0d093609e41da8e8d0afa07641c0814b087e344a0a5cde91c1a287c2ef85fd073608ba069c279143e177c1da85fd0e321b6c37a87130e1a17b402f807d008200ac74684270abe099c2be8e451bd20764036839707021054689822f0c1a0aac069861d05822edc25a82ef030a13140db814b0a5e0c141cf8229131625f41a189b4829714bc182814b073f3dc4678414b8452077c2a4814b0eb61c942c485610ce620943fb8e9b145e0d1c48a42799d1a37a450f857d03b20e042ca8279045e155c1cf855a8b2b017c03e858380820992213cde9143e017c153831300fa01041c3c25704c90c4e2af8de903b20ed402f838100ee0c2c1c3831300023e0415084268abf017c2be8de9143e07641da8381002202b403e8a4d0616156c00085570d160e1c0ec8a4d1a26109a2adc5e30a8216d4140452f98e602fc6d2439b8aae18341cd43799baa32a46e08cf106f234da290c70b0d19147e6fb81ae8a3b0c2c03e447d9e7e16dc23e451b99e2145e6e983771a2e327c2b2803b0fd90236046897e8293040416341218c9604840a48eda8967075c0768e0c8963287c17a822c88fb037c13f40bd8002109a043c05f070200a405e808688e3338467b8465191111864878299122d079e09881e6889b18ac31a8540886b1b741b64427962a0a5c1498a5a82b7067c0ad43ed87da269a206cf3f01bd0ffe1418df50dd639747df43ed852629121f1c29707b70a644c143cf859a08b21c8c29112c90e36148896a86fb15945ba437781e600fc56843458af219441d7433387de00e41c6432f932a0a444af430588e2374a17ac3b513910b3e7568628859b0c5c7cf42a3870209fc729827d03a61bac7df811b1d3d0a6e389805284d70a2414989d084ab1b74176425384a632d410e8ce284a708a41088d1a846708cc11482111a3908ce676821d196d07e620f8a3e83a714dc0e941f1843a316a002c297051200120f1c381074e19e42a0412b852e232a046c2971471015e0cf8282800b0a4c4eb40018722015c0008005011903de20f899c800b01ec1da8d931b361a3c69080050b7e336401f8b750aba1594688812b01ed00166c9807b017e31bc4ca8d93000a04f62148434811b02340008057076a078c1078003027a364c34783e107da36446cc85b31f8a389c36286c71d31078e02f800100ae0ed403e8041027b364c6cd8cd918de08a41ed411b87020e9c098811a810f021c6f9411b894211342a0408d83e219841da805f070204f40f18ae903a2090c0468bcd17da046c08082c0811b0ed42fe86dd048615f4574805f07023f8c0fc808d010e37cc1d7811b1c39078e09e81f1076a000402b839100be08cc4928cd903c600ca119c38103b2287c6f485df1d722f347c841e39b36153c01f81e30eb61c941c085891b261a3c2b283e11a2236440ec8de9011a16cc09480f6827b07c402f807d0002015c107813c81ef0e040ec857d01ee37a20f8c3b50002015c00a8041008601e42df868f070204f4492857d1bd215040b9c2ab058104f60018d9307de31ba08ec70d0bf903d61148b10800b1a3c6c983e11b2216cc71381731f89000e0198cd88003015c000842700060474002800300ae00042138225072204f403d886b01e904f602080050006015c0008427044a0e441da805f00fa2ba407ac54f00be0e0407a80bd027903d60668101193a0b0473480f50552415a09ecda507c2368a002c0030002089402b803f0a9e078c3ad8725084e0e441da8661000a01e4574824303a204f20f6c5210a2d050e1f689f8827b047402f838102860b04050813c83a3177c063414380be046e2be83811a260aac1588ed51fc500161da86390a9e08941c08005023607642be8a1f0bbe17f436e81431c3a0aac689414380be15f47228a1f03b20e0474e84151ca6025c7c08041023b36941f78c728237))))) (q (q (q (ReplayFast.packedGroup 6 0x107c05483db09ce231445f83c71c6e1f9c3f187af0f8a20b420286cd07e902761cd88bb116e107c1c1838503820fc4262809d118a299445083fb11aa1bec34a85090fe2202c1b588d109c222fc31086b486d70c142ce830507ee0e6c45d83ff08021b4c1f884c5116e107c0e083fb11aa1bec28487f110161fcc3ee8385070602744628a651142100c4498edb06d5100e329840a87ff0fc4262839b117622dc20f81c107f6235437d85090fe2202c3f78385070602744628a6511420c1427b834f0c8a0ffc46884031182192c449859d08171c4c34a86b50c3a3d3a201c64520590ffe1c083850c92191c449882311810fee1c2809d181a23121fbc39b117602a445b841f03820fc426283fb013a23141c183851442138456688d5117e1a4437d85090fe2202c1fac383070a0fd435a84631b7d02761f884c5038214041cd88bb116e107c18280a910860dd425383c707f60fdc1fa809d0b8e235427686fb1f2a1a4c22d87ef0fe21f0c3f1880b1756101425786b50ace1754301854b0ed90fee3de87af0f861fd4596840487e30e6c45d88b707060d146e188c4860b23341cd88bb0ba2109445b830511921c14243839b11760e146068e6d118a22840c8c4c903210f6e26e834486d70dac46043d789d23a1a1e7cec111910e6e2f4839a873f22843498a6511890e6e1c08383016a10621c8c1a5033a061a1bbc293051a21621b5c65120590da66eb8db708c6377a1a5c5dd08210d160b58f40860b3b0424342f5838a04240c342a39bd23cfa114c427132907c636286bf0de5079631d868a83970a4c14489cc8287050c0c24171817a26ba0a1c1690c3d03ee15382ec81eb0a9c30f409982e20262079c3431f4d03ae07a8fb71249034e069821103e1034e630822918a5000607580d305ea00041da87130bfa177c7838087039503ae06982f501e6000407d8305076a017c0f2846100ee03ac79f834504fe050c1514305887e21aa075c0d300020bd407d80f303ca118403b805f076a0e040ed8259024e00a407580fd060903ae1ad805f07fe0a0c07586ef1eea05540da4305833e2b820f2c05f0002034c07d83b5027601f400a80410086072c0f1c12d0505072e37586df0b5e1a142ab862f0605050e36f901481f7034c17a822d01e7310400040bd8522259a017c5af0b621bca011c14313f60fc463b40078156175c80b4001876a008c1d980d305ea00bc0008043017a004479681cb000e099c07d8eef0bba16dc7fb89e701e503ee197842901f633c20e5cf07130e0a344b38dff025b069c0cf8184800f0c141cf854901f602fc2148c77000e317a07dc3050a92145a05ec0bd045a05844d78305073e152428b80bf085200cc63b40bd9e7e267c07d89af017a066c0d38eff1bf503ee21183051b620e7c2a38376817b07240c24023800200bc06982f500be0e0403e802310d602f44d78161039a08b46fd86df05063d0c0d380fa817b034c17a802f004626cc435805f00fa00041d98397070202f44ca800b13762fbc4f387ef078a1f0c5d581c502ce267c2058e17087903ce1828c7d1b62151c01c8b5d01e502f606982f5005e008c02f807d0846267c79f83ce8047017c03e800101a60bd41da8397203a008c2e3805f00fa034c17a83b3076a02f40968f3f0696177c41e87cb1fee095c4f3899912fe25e41a1852e825b1c040e085bf0b8e034c17a83b3076a017c1cb8381025a096c2fe8eef0dc21b8c04381e3065e10a426981cb0a1207943f983a30fba344c1b489650c8e3b6c526895a86d31c040e084290a121fcc3ee8397051a261432389e7092e379420581191c3d0cbe4bf828d12bd07964b0828d1301072e0e080a90395078e4b6828d1319072e38084d30a121fbc3e18403078a279a096c7010382171c1cb83a11fee04b4431886110ae21b405485d7209904b61d083a70b7e17142e3901d0702078c68986551cba112457a84ed025a26444cd8dc3134504b64f38dd109a2266205ed01d017a259c1468987023b1c6c75440bd93263cfc2ef87cb133a107c4f340239362265c0e0842900460d2c08e883d131626d438484d304ae14244be87f1068621c2011c429038225ac14680a70b8e262c4da8eef0df6134c2e685dd17922682000c0d305ea017c036809b008201f405e901d04c6171c41e8001136a25ac4d889970df6029c0e0842909a62752000c0d3017a098c41e804105ea0ed402f8381025a3bbc043816701a60bd405e8263107a0ed40968eef010e072c2fe86e30dc2017c020807d0702008c0f280010111079608381868047034c17a8263107a0ed477780870bfa1b8c37086db0b7e17142e3805f008201f480e83b3070207941d18023030600a40938d13036a102c22784ed20c6111a043c85f051a215a011c0410042008c04341e580be010403e80b70003053c00040b7811202da0e5c05f0082072c03e412d81a602f4131883d0b8a017c020807d05ea1b7c12d85dd1d523fec09681cb82aa0002096c12d0bba1bc4377901d14360224797817b02d63d7443188611b86219a05ec0d305ea00bc02f804100fa02f44d783b3076a098c1e7886b07023cfc790827d04fe0a8c4cf8029033e06cc37585750a86108c41d851a817b05840e6822d1bf6098c1cd402f83ca034c17a838d017a0584017836b05de0b3406982f500da0e5c13c81b90722) (q (ReplayFast.packedGroup 6 0xe5c3e44285859a0a1445287fb01363932145c28b01e60b3447280cb10d204ac47f85d109ee07740ec81db1f5609f417e86eb0dbe1b9c05281a7033e3d541a08897115a0b4c81388c685a70d440ee81d903b60a6438381bf1a7e34ac6848335052b0cdc16882d31c1d04ae0ec81db1079032e07981d903b620f407982cd0646032c17e842311d1032e07981db03b209f40cf820f13ea12747c4832301e63eac3758f5503b6076413e80a50256232c44c82930e120bc4717806d019504ae1918705060a0a54095430583b203cc0ed827d014a083c00a8e2f199a34240368eb50426351c0658304864703cc107828b059a07640ed801511ca23fc14b82fd1c5e333468489f500da3ad410b849d064a30f44634305851603cc16688b9118e1c140e0831f07e2233a17ec28b01e60b34216842511c90a160ee81db06720cec0d386e705090bde1a18b0e85cf0bf460e42cd816a17a4142428b81e607640ed883d1f561b7c28684e90931064e80e807c81e70a2c0c9887d01e61314778419381e60a2c43c84d30b8e2222079c0d910e60a2c0c98875037e3cb443e870910f210a428487f11016171c079888885170b9c166819310ea220414582f703ba0b1c084884503760d8a17bc1dd05ed0b9e14581dd05ce0bde17782c285cf222406c88730d2a064c43a83430516220438381dd058e042408a884510f606ec40c879510161aec26a88788517064c43a828b11120b9c1a180d910e50b9e440828b111218740c988750e0e036443986950d6e20dc3ce82e7037e2062173c19310ea07740ec82ef0582042408a884508860bcc0b4886e81b307740ed80d88517220430e819310ea1c1c0ee8637110a0b9c422810905820bbc185831b10de215c324828b0b0a19c4413879d037e2132173c19310ea06ec1808363059b3b0443e4193870a0f3c0e38f0511021be41cd830510e61a5435b8833059a21140dc82e7032621bc620814511090b9e0c9886f059a211417d82f7110a0c8c42b4193860e07740ec82e705ca1b740c943cf879e0c5442b8317108a0c64442830510e6077400e81db002a071c782807d110212740378585185e0cac61f43cf83ba0b0c1608deb079331041cfc11508850e6e30e81dd18822214163811510f618841c2ce4b11110c160ee81db0672066c182833a86bb070c184831d14162a140a287970fe60d9c7a3904906ba29a20a2c649023e1d2c3c18821028a295433980f11f1d0d760e1835d13e203047ad8969072e048453a43838ae608f473d43818a9e151c668437f9ae235dc6498813199908b611689ff1ade0f846b2422d9ad635d41f38d60800b0014116422987c60fb2046c08d052608a20a0c14118750dde2a885ca86eb10b4752435f8e263f7a1a5c7090e790d1637286c8854b06e435242278e1e1442112c8211ef1036e30380da8443044418b82c0843308541088c3083df07bc1128219197107be66782131a1505a632982e681b7036c19582a50ed2395a06cc169067102ae21481c103de141200fc1ed13ce36b41f28c76802f281c1108dad07d631da003c0070706007c3aa82510ec21ea460080d903da005c0c18dd107c2372200bc38501560f8400b8dce81570e0c1c28dc708ca329200fc38119ce0e0c6758cf107fa001c1f088d707020e0c1cd801f0822104c36f819f199e0dc4441401788ca32a2003c37f1ac60dfc67085e70156001c1668016800f0dfc003822706fe179c2998d8d068a084468c8b610616005a1a2c37f070636b41c08dab06960e6c1a2434b86ee001a1a2c86507fa36c2055c37f19c20e046d585e7041e02ac6c68239047e0c5468c8db9000e15ac2a481e10eb21d6c3be8725031e0a3c2c440ab85de02ac1bf822786be367a110c3e707e631e2075cf8d0422089a06cc383070a0f9c22e8dc681ab358c0198cce815739a4003409d995a36ec65784651bb500960758220800f001c46a83cf004a070404e8877015623342e988830e4d02ae00385c711a900962168423119a007c45d400787ee23341fa8007003e4182003c3f5119222dc1fb88cd000e0d144628383003e370c45d401f87020e0c1a540078d5a0fd400384a709da22dc0128115003d00961fa85031191007e1fa88c909a61bec1cf837f070a1fc440590350d69001e46284e1117e0e0c1c28acd0dce0fd446488b7073e027443b88430702104445d801f038202ac2eb84d30df613c41a9837506fe0e1428480070fde1fc43e18757101610142b486b50792180431287530faa00946d783e918f50096249843b01aa0364395401f813a21dc1c18385159a1b9c1c08411117602ac27088bf0dd2299445080250a7209840b584fb07ea232445b84d30df613c41cf8353003e026c0c08183016e070408c85091c821fbc3f8872b0f7e0cc41fc8d3508ca32321fbc3f511920fec26283f687f70fd44648345118a132c1fbc09d10ee174c2f68883038210b435743f5839214543568486873f0e0c1c28695073d0fc605484250ba20a5c2c2874086d70b7c105409d86d602721edc1c71f0d0dae7258f07090d0c1636d837082bf1c448218e70813b02742ef8304813b0e6c45d8305013a23241b588a11de222dc1c2838314ca23141e3841f07023b4c273815f035a22fc37284a5118210cc6df436b813a23241828ef1013a232445b8ec111aa1a54262839b1176) (ReplayFast.packedGroup 6 0x514458409f837e03640ee861d058e1bf404380a7013e226a053c8190f2e1d2c0ee861d058e03c40538b8d10a5029e0ee861d058e027e31087fb013602942968015022a0e5446c84d3014e0a343c388ed1aa60f84166408781e2212444588b1022a4024453404b80de032c025809f0196234c04386f701e6233a043c0cb11a6021c4618169024a223c0b184f31ea2031441b419186360b02062c0cb014a126406280a706360a944254169899a22d2092c1dd024a0c24160839f058504960ee81d902d1021e043812482d30c440b4412583ba0764065888f03ae0c2482e82e502d20b0416186e5034a110c7f68483097d021e04380f3863a03ca08cc0a503ba07640ed8d2f1a7609a468740f38a5a14ec574859f0b95021e06588d30d2a077446786f7010e2ba416082c30b02187422186b7022220cc112884a810f032c18d884b0196234c0438499023222d2043c6f70d2a077441a86b70c3a188416381151179012e0ed80cb11a601bc0528353010e036444f86950932031445a80a705de0c6c18e83091096233c447811f03721bdc32480f3118604643c282d905ae09b4134832d1eae012c5b1411983721fdc82d8bcf118d03ce324811f06a613cc0b181991eae1e1413682d8810f032c03780870192027e06c889e810f032c052835303ba029c04380d9113e0cac198849916da031418d831d0612212c467888f0372027a043c0d90196076c0ee8d2316b21fec04d81d9113e0cb424c80c5010e01b42d08244818b077457482c10586167c1cf4087814a029c1a9831b0612212c44781b905a21d44062406f819602940ee801d03b6005406c80f300de217c44f8087051203240f5888f024a0cac65e821504260464616412583ba00740ed80151986084c10c81198a3a1ae2064c1dd03b2076c67f832b1a01021e065885f014a0a24065885f03b2341466389c1042a30d445a83b713b23562037c08701e6036405282870ff6046424c806f05a622cc06484291e5a240a064c0a5050e0492037c0a5050e1bf41a188a3014e01bc064821f05ce0a7c084884880df228c0c88bcf00dd04660ed81d91a0a331c69389c1042a16b40428c35076e0ed46ac8d5307a63552043c0d9019602941a9826703ba07640ed886d10ba0a1437e80871a0a2dc46938d3b014e06fc17b8271066a1e6c3c98199069e046416a864505da216a0c9c88d118e06f4425406f87c20f1429f80270a5a005445583c70852229445685dd082240747b28193074221241ca8457114e22a403784331891087e05281dd0dfa0d0c45584cd014e0b9c424810905820bbc414901d1159064611188ac8193026c05286fd032203241788e468323029445680a70f0d03260648eae81e703640c8821f0196217c052828903b203ca10fc0cb03b20a2c17e828501e71fec24c8193179e03cc10f8ccb042a30da17ec0cb05160b363fd8d571fae2f3c24c42218c8a41620c8c0d901960644110828b059a240c1a188ac859b088414282cd05e3131438480a505a6132426988fd02d6029c21482e705ea2152169c8e30686228a166c22103b60994064c7090386029404d80c90686088c77b40c9814a238c05380c8850b21b41a1885c8443032c0ed885f11a6231c37d82cd04ca029414482208323032c052819110be234c46382cd05120a12166c4d311690a1606588d30df6076c1328221814a026c45a80a70382032621480c90a1106460c889030ff6026c38480a511c610a4723419181960a2c05281d90dfa06443cd87950e7e202c14282210ff6026c05381bf018a341410a8cc684430884434428b814a099c1438086832307740ec836506c23acc0dd82ef10d2064442742858dfa036435d80a50d2a217445682871d5e088e21488a2843f3f5c68340f3800e14fc296853b0a6a0f32065c0cb03ba0b0c1e482c081970c54079821f1e0e14b429a80cb18821692079cf0702c203cc052886b10da0a440e085d3085a1abc110c4d310c1087e00e8015043e01f20c9c01d002a064a079c869188203cc427806f1e0e240c620890110d2007400a88ff0df2087c03e884f037212740ec822305de02940ee85851c0a30ac47881eb03ae225a10fc32501e506461788e91112d04ae10f8cb881e7077418b8c15044213ba065c1d904350296079828b014a0bf42118322814b029406580f303b2076c7d5827d0dbe067c095837110bd04ae07980a51f561bac7aa81db03b209f40cf86df0256409c447412b81e60a2c05281db03b220f409588cb0e0a02a40ec824115d201ec036884b1ede168c46740a983b20bbc18d831d109602a4467412b9f56076c0ec827d033e3d9a054cf6f1e8e01b43f982451042141a052c28b038213c406580f3059a07640ed8709050a02a414c812b1d660c147d5827d0dd617340528f5505a62252095c0f301960a2c14280a9053204960ee81db1a7e0cac69540a98e120b34191812b10d602a41a189070ff63eac7fd88e10b9a28840c888fa815302a40e081d903b63eac13e86eb0b9a1b9c0d381ad1eaa226409282ef05e6090403d8850824b1c241a684371b021e6c26287c7080e10141cb83c50946130447a88fb0c960494255428581e60a2c14281dd03b2076c7d5883d04fa1b9c82f88ae86470b340ec81db107a23a2142c29905090c163cc88110f361f1c39f82990ba220fc59d85f700da))) (q (ReplayFast.packedGroup 6 0x244174129801204a210ec0091c85085e004867a836b002470941b3801238520d1c0090de501c600481b4807b0bbc5d68231126100e60f58688805b39c43214009968e0b942a78bef00120fbc01c8fdc80132c2400481a317fe060c595400995ee00b4605807101a20b94232803d00120cc43948f8a80132f94172807108ca00f41c587a10ef61f04004855306220ed45f781b317ae01545ab81d9070615cc11e82cb0be62e6c307826e80e30cd4016cbef05ca01c401683e115ee085c10e402d85ca152c01e846f071e1eac3b187a1005a085c1288b32805b37c43e084ff062200241da8bef09fa13ec0ee829d15fa2f4c57a8551043a0b6402a802d16a216d41c18573055603c216ccbef09fa13ec10e895705b20ff417b421785ca152c01e846f064a0e3a038c2e50a9600f4237838f0f561d1c708402d80e22d92004caf7066e3014196821717de0b9401e8c05061e2d3c3d087c10ac62d3401683fd073a00241784337967a30145f782e5007a0c3c5a787a30e4a158c36c8b78866b068c5ff8c0b16be2fd2198cbef05ca0f8427d84ff15ea2cf2187c2e517de0fbc187432d968e13fc27d81a317fe2bd41728bef08da00cc22d846f07c213e45f543258f3e1eaa191c039126d08f602e823d1d990b965f78b4703462ffc5e28311076e30142b18b3705ca2caa01fc603007d0c465738bef01822e12187cb0909f613fc1f087e8860b0eec2b885a4842b14a42d240318062085439a4071963e2d6a028c03100a2085403842fd806208ac1e542f795fa2f4a178c03d16710b9e01b8626843b13f427d8b9515fa2f7a10bc21d042e2cc2169c2d315190b9601d8b7517090b665ca8b9707fa2e420d5c03b1279068e26281a30356061c27d84ff022a2c0c57a8b49178a2fd42548be485af0b5c26884c714fd0b5e53784cb14d90b3e167868885ab004400c809300fa05544f442d38846109455642d180823c92167c63b0c5e03c2166c28d0526259a01fc54f007e118c16742a595e20ada14fc5dd1dbd019e08c815880c7019c031429b8b321644078417582ea1aa481e429589a60e62147c71120e9055e0e2815703090a2e0598028850f1bac36f8686850b15d45fb4007800e0a6a138c00714bd09be003855a84db001c2264269800e3d0a123c007061d035e00380d683a7001c0e94225800e1ac20c6c0070319024600380908447001c638416f800e05ba110c0070879014e0038052843f001c5f64167800e059a10cc007183107ae003864e83af001c5d441d5800e3b8a0e1c0071a2504de00381368383001c5c34199800e2eba0c9c0071da906460038f80820f001c08340ff800e03fa0b4c0070bc505960038f2882c7001c4154147800e3a4a0a2c007106104a60038838824f001c34d4125800e04a208cc007024d03ce0038dec8053001c01440f1800e150206cc6e70bf902a629480a881970bec3a640a78df2029a064c64d129903163848a5c814b001c13380a51d3d02a62989062814f0a44504409f83aa0dea043c165211101be7298e38809739bc6064015810e012c7258015014a0a3414888ca802b076c132804b002a07040df809e802b076400a8d0503b6349c08c8b710136012c03780a70e0a1c1c04f40a78096232c38480c480df029413780a7066e09c419a801500960d4c14a80a91196226403780c59d8223fa054c04b014a0dd46f1842b1d82237a053c1dd03b6012c74a88a3002a02942e388af1c96174c148842b1372227a00ac04b0b8e012c7258014813f3b044634015814e012c052826703b23b0400a8945000a2ba412280f3013e0bbc184806d0b0e41ec218874d051a232a04fc04b03ba18dc18e82c2803b3d1c17d81450fe50056062804b1d82029c0ee81db1d2a029400e81d9002a032c463889f013e032421680a910be07ac012821b0a3a223a054cae9061202a444740cb80963b040ee81db1d2a07640658ae9048a03cc177830900da064c42687970e9603640ee81d903b634b46a08d0b06560b444568f73109103661b188968197012c0ee81db1d2a07644e48d2d1a820cac42e40c580963b0405381d9119603144e4886a818b23fc384804b03ba07640798851018a091c16182c100da18dc07889050602051a062c0f310a2070c38482ef063a0c2475d8905018a2262053c1dd00960294133853f004e007400a80a70e1618dc74c82c705860454084831d08ae01f400281dd03b630ec6678d2d1a8235e46bf80310a9a252a053c581009602940ee849d1d8203cc0c980d905860bbc06580a70dfe04942e9828f102d04960ee82c305de0b1c08a80f3014a23fc4778851051a1d241ae40d980963b042c080cb00961874760849d01e6064c2c080a5051a0362079c1dd0212064206cc0a5014e19d4180884f0a162142065c0a5118e142c46540a7814a24042858904813f1c2438087051196310448240878b8e012a037c4f1014a0d4c0ee81d90e123acc3cd8793033208843ab404b809601bc0438ae90b421262043c2ef06120c6c18e809f019606fc1a186fd03ba036424c888b1162021c1698649058e18742218a19014e22b2065c0a5113a215448481bb0e060a340628366813f027c44e8855121206ec3819079018b05143cb40a78e32382a04fc6fd037e20643cb8795014e202c35b809f0d75029e0ee81db0d221a5419d88491116) (q (ReplayFast.packedGroup 6 0x5662d7831082a340ec0c840fb879228da003c0150b8a03ec020807d00be0544389859d000e17f42988158835715940d541cb83020b920a8c0fb008201f402e805f00b63c1c2e285bf002a054419383c70cee070c2c782ca82a316fc25380fb008201f478e83dd04c6016472f805d00be3c1c2e2801502a20a841ea802503aa3d9440f8d111b1e34c46c88d931a960ff42008ff7059905462df84a701f6010403e8f1d07ba098c02c8e5f00ba3c1c1db8337065e072c0a8432f9b1a38646c842e582f60b42165c5c5002a070c0a3857e81f717142df801501f6167400381eb0c5e0d7a0d9cd691a5a35cc6b683fd1a1503ee2e285bf094e005407d83550e360994782819b036617e42c782cb0386187c19280571d1a08bc1c141b39e0a066c38d80151dde014c2ef862d20dd05ce6338d7307ca35b207dc1730b8a16fc00a8327078e06cc07d80450772000417284a481f70c9c253801500fa10cc02c805d1bfe03ea172c3b9058b00046b18c6707de35ca0d9c5bf002a17141e38359094e17ec2fc858f036a070c0d986170732187c7468404840328ec51e8621146905ce2538173008a0edc03e80591e3a01746ff820084570a2480242018c720a8400a81d50456207c10081cb1a95080611582a1002a075440f85bf07ba06be6c98c6f07ca36420b9c639045617142df85ed02e60bfc19782c507720ccc02f8a1f0afa082c74e8201035d0b160b9822b05fe00542fd85f90b1e070c16281cb08863312162c35b00360c9417282c500f90cbe11582ff065e0ee40008d4a82e708ac2df84a702e60f7427a8337077200040f643378b7e00542e2881f078e0d642fd85f90b1e06d4213801b0386182c03e8617058b010c16241738456005478e807d00860cbc1dc84610746207c0b981c2865f3c7403e80430bba17142df80150bf6163c1da81c31c120cdc0d8842707f20cb440f84928397072c19742019c3a080481444a78022303a252cccf046e358a12fc02902db05b412f44a382ee05f45d242718b7605bc1384499814200a2249cd4b097209aa16ac08f05a9056e083815a82a3358c6678151006510f621e826b84d6124a24bc48d0922138422c449393060a344b142e985d240ec092448f9f2e195c0e144878032082207dc0fb0c3d120e81d81d4873f1684125413982720e7a167ccd90eaa363212fc01504be0cfa074c0e900e1035e2c685fb0b7e035c16744778e261a1a237c0110c3d0cce1f4833288c30ee400082539a8e35141f78c62846727d411983e104a5115e157833a867b2abc51583431485008e0118c811ba20fbc6db42b5849e0e6212fc25f056a0cf21f8c3f1058d03ce07984a08237024c1304027804e046a22ac63303850876005821c82b305641ea4003800636321e7c3cf03450e3e11d8239071d113e66a8cef19d232fc06d8cdc889b07ac58d43f383d60fcc35e81a281d703ac49541ef837a221a0a8c1ef02a1111e4998ccf0eaa358a221c2371a8908ae2ce837a842708ac1098c288883093c2958bc0887f07a4103823d801a08f206ec16701b910f6163843b88aa02720b7c16f0f65106e1638eb1056d10064c0841b130d00f601e8f84826304c420043cd8cb20f32199cc631a8e353c6a280250666340a21bc997122225c47b789928867049408c832687fb16b404283fd0b9e0152213c35901e20f1c172813284e725fc4c9898f04e6257a20fc56f0cbd105630b82c283db07b46b142f39e060bcc3c5893a85e70bcc590440b878e3b620adc1ad02b5101e0d68df9050510167a98dfe88070f1c17644018882127a1ffc53d023628721fdc2f11c510fe6192832d09190fde37586df0d110f4e2b88cba83670d5c0d181b307a50fd6082802887e707ac34243f19f8e123a1f6c1eb06bd063600580fe82b317640c6904e81b31b6c06c40ff878e068a00dc019003502c605880ff02b10fae62b846d18e90fa600083b887cf08f410543e38b620f4e35180f08037003c00d43cf8d2e196407843cd874e15fa1e4c42314650e7e501839f14ad0bee38c85fc81cf039c73742f385e60bec4fe43c78cb6195c07843c58b6a03c21cfc2fb128506160e2818486d715ec1b5439d83d2003417282e3005e03c200dc01b043d0e6e0d3819f030d0e6619282e5058d0ad615a80f0871f0e2c1e043338aca151c56e83328597154400a858f0e3617e4165438b86123f8a1c2d04703310dee3898f750bf90dd611e820c86cf2b7c345855703d50b2e16580f086cb0ab4014436382ce01c21b0c0e100510d7602c8ff086a70d5c156808900510d4608c8742869f05bc25f43019faa077a128c0f3093d08460c6803882a3352c66c82111a21027e2a68603013d05366e78d871a6e369406d8dc080cb05340a8806502ee0942179c2f306022832086caf10ad9041e07e810d0149019600a8089020d0186032806100e10d360d38e351bca178420b434188ee2bfa19ccf97025e116219bc0b51c11018e0e38eb080130024031433580123c92168c00905a10a16004828485ab002416a40b7801202da017c009005d07c600481f081bb002406e4331801219ba044c00901110cb60048610864b0024658431180122baa187c0091ab90bde0048e1685e300245e842e58012184a073c00901cd0596004816485b3002479342cb80123c22128c0091c7508f60048e788463) (ReplayFast.packedGroup 6 0x358c6bd8ccf08d61d5214accc708da354a147c4a7051e0f720cbc19719e109e613c8916851f00047ad8004846308c42554253934a10b44d34231885a108c534422b9ac233346bb89bd192506be18783e6819303240b482e6832f00cc6d8417581c20c820b9c22b084103fe20984111eb6067c0d684ac809f0c9c164404382ea010c2ac8007009e37ac0f2404f800e010c02284a702e601f402e804f07660edc2ac83d502ea2bb4002847d01fe06ba0bac043009e065c1d983b70ab20f5431e8f170632011400384a700fa110c02c817483cb0cdc2e5419782e6010c1d983b70ab20f540228007094e01f402e8197060e058413285b50b961ab431f81e50dce137c14783df166e11cc1ae86cb0842373c6ea8cf10ff232a20f2c04500fa016402e83b3076e01b400d84170347034c3658062832f01f402e805b002a0c9c33b844c82e7010c02783b3076e15641ea8045000e129c03e805904ca16d42e5817509be0f7c0b94175882e2b5c0b9408d89ce281202bc70b0d91010e021808d00ae001c6f583db09ae0fa2021c08d00ae001c6f5836d0dbe0f6c26b81cf008502f606f826480870ccc253804f000e0d7c164873100863a3410f802512d626cc4da89191362393c0dc8294811b129c00a8057009e001c05e8001000a3d6c56b84f504ca16d407f808d0b9218dc01cc70b00710236003835f06ee023207fc2650b6a001c002835b002a207c0ba80ff059105d6021826f01eb1bac22140bd894e005402b804f000e07b412985b307be02f430f817514a6207c14d80f50b9207ac29040f5894e0f7c52980150b660a6c0f28fc4817b013c25381ed15ae001c7ad847d05460ed474680f4815311f42494063884202f4230405780c60004054830706320ee413284a706aa001c712855109ae40e42b7871100ae0fe40d140638152013c0f68307094e2b5c15181970c3e0ae403140a981520ae40218007058a08c41e8801500020ee4254867d0d0616442cc82650b6a0a6c1bb81270d92186c27183408153001c02782c507a2000411882c7002a11040548619013a08a2220c3b9053605642d9844087a30b141e882b9009e0c340cbc26503da037c04b8ad30546065a259c5c905cd0f4600382c50462111a0cbc1970c3d0a8e1518f5a848f010c15c845c81ff155c1af86c10d7a091c07f42c5800e0b140028001064e2f6400a8359077212dc10a8e2506ee06642b7857303e2101c13782ed05760cbc248822881eb099400a81ed0772037c04b83a301ea0d7c31883d08963358c66784570ea90b16162832681eb08bc1638f3f01e90b16253804f03da2b5c1ef81750c3e0b147ad44af8ca60542255ca67084a2a02254c651094e3dea1c1c3831bd20ee2249cad3032e3d8a230c975135e3dbc48b445d800a0ccc253807d043e1bac7a542158a620852143c45d1bb5020e4af897f132a24440418970817f25ec4c183431351023614382c90086110a027c0bf08c2001c02783db0119118605f804f094a15641d983b715da0f5222bcd7f1ac611a46bd444d800a05a4221c4a70666087c00243f3846e11a467e43239b3e08dc66f404f809e02fc18c800701190b9e38583f285b3076c0768fc70513097401442318c6e0d7a027c0bf04621a0c3408591076e129c00a866105ce0864111804f0d9217fc144893302fe05e416c42e7800e08c414bc2650b6a0dda144c28918aa334c1918cc8851308dc63282e71acd08c600a80bf046218dc2e085c90899032e4e480ca8463001c13282310b6a2aac1dc4231876612920d9cdb7046e33e2069c2890461032e2108d728117022c16040bf836609942da80d31bd6001c05f9083059102fe0d9826501a60db436e84a700863a3424180be817b09e405e80cb05230a444ad4289852e0a244fb438d9b6208dc6784231871a26ca02bc7110462015a21dc1c1082d10de0b482828803333411b8d6081a706cc1838265017f06cc00381610b6a129c1aa806d0802034c3888371033e08c42e480bf1c4a40e4178828307f31a7c30f40d3800e01b42e584d70a4a39ec05fc3f907fa02fc0694401836616d42008231000e10dc1db84a4886f01b41fc89c907f908c6388833306aa3a347d689c504623bcc19886bd058d100600385cb0ab212921fec995085a264a1fcc9f5086d0fbe1fc83ef17b50fe621b83ef85120a5c4f043e5821e064a1e4ccc7046e354a1c2c6ab03a909ce7298a1e836706cc00382ff011a352a0d9c00703660c9c2a88e2506b215bc81c84d703e20c9c137818a836709cc003808d094a15641d9804507aa01f4272805d1f8a172c2da81b286bf420c19bc5b504c90cce0098e8084e70c9c1ac82ef000e0054199855704ca16d41e385b5049a155c84186c10d7a18c40d18247138a070404689c904e50cce00a83330b820c9c2e483c70d5a001c046826f1afe333c64a84a50ff201141ca8d7908e62812199c00704ca16d42e5855907d2099425285b515550cbe22d843a84df3a34137431399f61d546dc42a5891a0b1c07682a508b10c4600a84830cae196c0e1426f894e010c03e848305723d2a0ddc01504dd020e0dd80828443005411042e58bf20e12134cfab04d1091e00a824683a7149c0e941378cba04da054c5370151051600a8144859b1a8c22b423d80f201d400a802883ab07a411e40838ba6020a0c8c31317b1)))) (q (q (ReplayFast.packedGroup 6 0x2741ae44018202044c08a82b904d214f4229887e87fb0bbc18d863103de111c1fcc183096107be4a2892913a607bc2c343f5818e211a1f7c40f00e10fae0f6840087d310347b142cf818e276c143800b059d0a46047841884fb276c2234273827a032c139821a84f3029413e40db9936323464b8ca301b6329a0dcc1f5005105c6157861e8127024c13240d39a5211b465e401d81a60a4413c81b9003a05c2148c29112e9037608980dc848f091c1e740678142028c03343e78d8e3a1a083c1071da102fe0c1811508ae02fa1efc1891cd6046a1e8ccdf0eaa367a1b6cc8908da328219cc53115fa0ce21aec36d06b90e3605080a300510e2e6b1846d199d0e162198403064d0dee35e86c10c620cea0fcc1e9001a07e21b8c38b143d02ce209841101662502118ccd30066359a065c2310852032a1b6c0bb07d50da666680331ac10d96275818a835b001422340b1814a0a02056c27d033e06b405680b086bb307c3aa8c46869b021c20d434b9236244c2658914851702bc145434588da36c21a1c6dd06890d063248804867f3e5c193433b83aa088a0bcc17f02f201c219bc2c7021a027219ac2f11c490cce00a85c9024e1b22196c12505d90c8625e854d0a9236f2123c6e7048d08261c28208859f0cb4739428786d20a1c23482ce850f0a1c6dd431194de28d41a18a24861f0c7c003415982b20dda11bccfd046e36ea173c30b000d0b3e22f8db4821b04347e3415793ce0e3205bc18102f602da06bc0d702ad030682080c0858b1b8c2fe4119878e3b3a06bc0a30142046473b40c181ae0dec06040d78182005406b428f88c63522124c4150409030600a80c1051e092431c881f0b7e17141e380fb17390a3e06080150c72090440f858f0b2e17e42fd85bf0386109c1e3818d0c2e1012137c355061d06f60de801c846711240e140a9812e02a210fca3711222a0a07bc0f717b506964ac8365067501ae4ac833b055a0cfc01481a5034e01aa07dc0a301f5084e192842e840b0b0c80182c883f3040409440fb8142120a03ec07d01f503066218d4b0182364a07bcff701ed04f609e83fc8283352c0a08c948397304c49a8d46825704ac49041bf8aaa3a3a0d1ca1f0781024604883c082e73f1c2454117822e0fd2095c213025504d62258205143e081c09a8cba825704ac610416b83821042073ca2714720d0c54340cb8856280203ec42903f1018e5668a650d420ada017c02f06ed016e2e084b280b305a40f8404f85562522021c5e91f7d0106841801b8e3e00ba003c00b002a001c0df8042800f013c02d801b0aa6010c003804100b23104317844c80b3010c020807d00b2017400d8553000e0ed410a843b086e11340368043000e0104253807d00ba072c0b0806302e6414202dc05b0086006c1db81810589016e00d804300820edc19a817b0589013e021805b02fa0b3c021805b0666006c1da804f033a251c00383b704de039c04e8e6f08a6185429b81c703020a3c764405b808606fc00d83b5009e010c020807d00b6251c19a8333000e0edc0d182cf02d6114c04e8c410451013e021804f02fa032a0e5c3070465032e02783330036001c10a83b703960b3c0658e6f013a039e0e3822881970b3c02180410036001c25383b51ef61bac0e38442809f010c0df8043000e0104167804f02c237ec36f8442809f010c020833506660b3c0e580cb0036001c10a84a7076a0edc02780e7013a08a40208eab02f605ac1a686df20da104c10f8172859f006c1db84468397010c0e581bf0086006c1db826f830212420e5c04300820cd40bb81a38086006c1db81cb0921013e5ec804f06e20b1c36e86db056e25647bd40cb834e0b4200dc0cb1882006a065c0070086010403e805f003601641378b1d03463c5c22180ca834718ec0d142539306094c1a589a484df010c020805d00f9068e31e83d48123147c50f401b84de39a4048826f07660b3c021804100fa016402e800702c201b475586df0036105c18381a2859f0244137800702c2010c020807d00b201741d98eab0dbe032e20b80ca84df010c020807d00b201741378007000a098c13e426f81220b3c003830f0086010403e805900ba016c1d981cb176a24fc33b826e859f024419380070086010403e805b00ba19dc1d9835900b2072c5da826f802a032c20b8559038108ce21a848281d3039407440f589360ee2048c04301220d540df80f480c7018c06940f5812239a4048823301e9091e1e6812684670c1c021804100fa017402c800702c20d5402d805f00da3aac0e386df00e20d3400d841701a60fbc119806281eb02441aa82e681230b3c048824701ea207c021804100fa016402d84a2848f010c020807d00ba016c00a82b9064e091c247826e859f024402182cf037e0c3e1ac881f16dd0b3e0488043064e0d640dfc04102ee05f419a4091812206fc021809b049e03d440f81cb19320b3c6cc846b1b1903d6021804100fa017402d84a705d60c4407a41bf812224fc1ac82e6814f06fc05342e785ce010a048c30f0086010403e805b00ba0c9c33b8043008201f402e805f17b20d6402d8333002a072c19084970e5a0aec320816b1f2e0242190c043008201f402f8bd90642117411482bb065d0c8602e805900be2f6402d80151bfe10f415d8f9703850c3e021832706b20b9e0e582c5992a) (q (ReplayFast.packedGroup 6 0xf5c06540af9eb610ec0b581a7036202bc14581f1030e03b40b7411f800a08a40ba826881eb0c8425e8ce50a8a338a079c01500520b5413c40d384fe0a0c131812c818f0c7418740a98516105a044c5b50132162c15b402781520992000c0010771007e14c82008003013400f86df004e02240a98f3900f6000406383a10b5e420c065822a818f01340448077003e05540a780150de2017c7df840f06c50226026800700f208e400a801f0b5e1bac02f8027210602242f880c5004203cc0768225058d031603c823d04b209e2044c01f004e16bc8418f1701c60134003820f0aea017c02180c7018a211c1318089061204541524089804e007c0268007041e16bc8418f1700be010c0638575018a211c026800701d606f200fc01f063e0134069801f00ee05540a7815300be009c15d8015092a420c2da82650136093c044802902ce0bd423a80ee81a7007c026807b0002054c223401f809a001c18e801e810b0d14678401f809a001c18a83090472083c013806d05de007c15d82bf06be125422d826304fe155c8418fc50b4e03d406989e3052a047c1c0875506320e246658cc30f4202141958122823f33246af8c91123a34f207ac61d0b0e24a4218811f0c923ee47b28944803f01340038239003e098c13f809b062a0c24013806d05de038c0d6824f058e0a740de848d02ea0a9407a823d011206dc2238587125210c46f78a54837b01340038263062a0c2419b827c835b001c075c0a101cf040411e401f803e013400383090472009c0718265058e078c04c87330c3d026612e82ad0479007e0268027000e083c11c8315037a099412682b905de02a400f8101022a08f404780991be603ac1b48231079208040738e3f035903ae49480eb04ed06f600a81d70505065e2f480150dce179402b416d8a922b6202bc26500ae104c07f816d0515009e01383b8830f187c34f8f7c804f0134013830f063a009a093c01701bf2b4c13240279d8217242e08015024e0c0c2ba86f10dd6013406f805f030e001c0a7815500ee009c83483ff02ce0fbc4064027809a17242e0812701be061c003807704ca005418185750de21b9c02f82d5004e097c83741878b92170400a83030aea013402f820f047201e40c382630536031406a8d731ac60f846b641878aea099401380c5108d009e375804304b2009c29e41278016005402680df00be049c003815302aa01dc0b381870d8e111a093c04d0b92170406f81bd002a017c1078079032e049c06582371ff608b41b441bd84720b9c1c140df9d82037a0b7cfd702de37f206fc04d000201e411c85c10b92037c1318247001606f2123c5750536031a0dec263009a000400a807b047217042e4806d05de09fc09380cb050a064412386f50e2206f2142c0cb06de24a42c389451eda274a093c04d002a0e8c56d8223080a08f206fc04d0002005403d80790472083c02f85c10b9209941428127032e032c06f835506b60fd2142c6eb018e0c0c12c83ff0085065e13280150b82172409380cb01be08dc00b8196846f1afc36283cf050a2032093c26507463cfc09380571be602bc145816d0c3d06561b88244809b0f0c11b83770b6215444df821d078608dc1bb85b10b6a3d7c02685511f8a0654071801509ae08ec0e9835d1eca12521aec20f06120d74273811507e10d76132816106ba276c6ad83110752060c74287648753358c18c822a86bb0cdc0c18e85050d0d5e23a8fcc863311b4491429b84fe09e403786eb004d08de760804c83df1c3c1ad843703e2067c28941ad93ba10944f0404d85360f0c02681ef078601341bb85b10aa226fc10e83c3009a06b41bb80a30142005404d84d704760c240e9871f07760c6422d8115049e08da18cc71f002a125418c83a9074200a4065810100d208aa18cc00b005d0a6e02683c306360c7c26b41ef86aa07ba11bc21900d2278a10cc02f0742032a0f7c31502b106be00a85510b020ddc0718fc503a605ac06581ee805f038c20f802e820f041c14141ad8786013414b40eb894a08dc31089da818b10242f54069928a03140de404d809a1c441aa83c300d203ac35e83fa81d70f0c02680eb0e220fa419940eb80d20134388835507861afc17883191c4901a618a804c80af00547b1809704bd01362e083c3002a013434f8f5f205e098c02b8069055e0a6a034d02f06ae154471290390ade07c415c818a80af013400a83c30b262904111404d86ba00542e083c30aa20ff4340867d0432164414d8057009a098c05080a30306100c0d6404d878600541ae83fd04321a0402b86831d32170414d867d05de09945c483bb00d2013400280ea809b09945c484eb0b820f0c2a882591e7e032c00a840107d60134163822907fe0cba034c523143e01a413d81ae81d703ac42343fd9c4a0fa62b883ba85233cfc132861f07d20a420dec9451252161c0de843086bb10341ae83c3002a164c11185a30b020eec05180a1002a101429e802907fa0e94065440d86ba028c0508263078615442e080150b26088c11d827f0dd6100a202c63105620522201c3bb07fe01ba1aec3c3002a164c11185a304760d721fac30908050d7613283e906ba187c047831b06120fd46f980cb08070fac4a289290b0e10c437f81bc87eb083c1fa435d84ca0fa412c8f3f0196288410783090c620fac20082c71f8e) (ReplayFast.packedGroup 6 0x9942da837705861c7c08a8b490202083c03481070486022404782e102f2036c065801707d6033c00f89ec81b7045406d8b7d1d91036e10784db1c1a0a1c167838a801304545a48101022600540fc817d014205dc0b280290482002426b83be81a30b0c1648115169204047e2855101a209947b18097054e041c40f80b281a307e4121800507f1033e67a8c7f1b8a1f7c6d9403b889e036c01d8fa50ec21d1407c80d1019e361206bc1c501ad041e11e806881ff3a2c0a140d781ae3a2c03b835081e7023c132405f87720f0c02f897681db081430f848705d502ee15482ab0175032601e8e8f0255031618283c2817717240b483e4816700146a540af878e03c40e0859303f60e8c2bf405b80b63cd47f98f330dca1bac2da859b031900fe66c8d9d1b1a00fc6ca40ad81960212049c259037101a614b824a80bb0054039806505ee024c014405b9e6a07cc12c824105d601e409240599952373c0688cf118fa05b46e9403587360a02007c001001e0c7401a805b00d21a0c02e805880d315640ac81a107622bbc0268b7a80bb0004056812d058e1afc007805b006a0c3418e80150002099402e821d03320b940b882af0762025c07f405d854635cc58e80ca80b700540078fb11e2e016c0a580010ab20c741868013171e00d40638b1d00d100d60008559001e005418e830d000a004c2e0835b0192017401a80ad89d63caa02ec70b00b316441994035801e031c5c940138b96052c07181d3196606ea007c0010ab2003c02283951eca04b41638013061600042ac800f008a0e540398155029e01641d9813b002a00d402e826506a63f1c1bf848b09d6013202ec2c7002a098c2da82d90b960dfc24580cb0d7e0a8c0cb8271082100d609682c7000215640078045072a116c009807300b20edc02e8015000a0d6c0e98f3f01e6172c06580cd056203b435689f50069003e02e8059002604b40008559001e135c81c83b107ae3b440838417000a047a007c00f0026017402c812d002a00042ac869d1da239641e0806b04c602b40028069044e07341b989bf02963e8c0048fba80d739640c2405d80260c2c0008059037e003c0f4800d025a0b1c035805d16c23eb41b5857702963be40f8817280d70c2c6f483c080b30c6c009404f9bee287c0594043851607046f9401b9aee1acc6ba4013825a005400085590026006c19384b71c4a243481c82150762135c1ac83c71fb607c40c88043009e0e4c272848b06721114054811e809f00542ac8f2b072a0a441328011023e07bc13040438026006c25b832700021564486819109ae40e400a83c706b207c41d88215025a001421b81451eb6096423e840703de069c09180cb1d06010c1548459072602bc114401b802608ec1078001025a0ec40278373003601566b98c951ad2342c6678d6d1f4a1ed402a401b802608ec00a80010ab2013c2e585b50b62038c1d883b7025a0bbc00d839300b20c24163806b056d01660988f65035d013e0098593000204b42ac85c1009e000400983b700a33cac5ce404f80b20b1a00dcf2b1725004e0078001025a004c02783270036001400383c1143e3d94003806880370e4c2ac85cb0b6a052c4df835904fe0a0416d82df05ba069c0cf8163003603bc239850e809f01440098007001e1394034800f025a004c0038327009e068a034c21b027a35ca027c015009e0002028c00100260c9c00a800f025a0014027c5590726010e117804f058e05a4154826880270c240288013001e04b400a80010ab2091402283b300ea010c1b985cb01c605ac2d885b501760b1c0d28fc7056e122c0728f65016e01340348b7a817700042ac81e50087003c09682c706ca098c0214059a05213ac24540518612014200dc01b0b95014611c80131fc60f02021c4eb09163c447e34013801e04b400a80010ab20d6c00981f3048a074c06285cb078e04bc17680ed05660164245401380021564107800f08b604b400a8013048a074c79f80c50b9603343568e6d09ca0b1c7e380cb056200d60a282630086014401a803b18ad0146643803718a1010e02880f90cfe1d7c0ef804319ea151467940519956321c1e58ca68087010c0f08c57006a321a021c1df190e33bc28c8cf48027003c7b28267025a004c1318e5301963fec1bc401383ea04b400a816e801f06c418580010ab23cac0f281ad036204ec0008559072a004c0088f2b025a0054163800f000a05c41118e971cde00ae0c38cce801f15641ca8f2b058e04ec022802b0026003c1338e6d056e3f1c298820b04363cfc06983ad07ae010c07b837f045202ec0288c8719de119c67a405183be1d643b0877d0e6e063c0288c4a8177309c05d8c5c836306b40008f2b0ab204b40f283271fd615641ca80111e560054027822f0c3e05a406941ad800215641ca8045048a003c795812d002a0c240b7c001031609942da8aab0d7e1b140b74187992a35fc4098d7882eb15f41e0416f83d200341ba81d5044609ec1cc412d822a2d2400041239c4a243419f411f819635ca057cdd11baa117c6e7404d802a038c7e2816b019500060268001047e031c71280af09ae1af4360800b05e102be0268001047e001c0a780c71c4a0f4c2a89039121a01dc18b8153058e0cbc08f89e309ae0004026823f018e38942b782150aa240e424e84b7000e01dc03983b5015e))) (q (q (ReplayFast.packedGroup 6 0xac11c801b0042177c06940218032029401582c71f8e0c5411c807900ea006c2d085c5002a00841d983950542036422d82cb0a620ac411e80a104ca015c7b1820f00b200dc02a402180360064015820f0b420c5405282c71f8e17b400a848d01ea0274010818b014208f406682b1038615741e8831306da0c4419e85890e46200c67c8cfd19ee1f342648438804301d42d0801509da008404d80a1049e08f415880e5038602dc1d183b880433f1c132861f1ec60084031402b8032001c03b807300560b0c16480e1012600e6005807700ca03cc02e402b8032001c0398077002a05540a9814f058e00ac04382ad05120992015c019000e054c163815500e601dc00d80150056163c0e182b11d1600a2015c019014a001c0a982c71f8e055403980770036047480e813b0b7e00e4133835b0bbe064c0748021016a0f74110826306f201f407b8293005500e6052800702a60b1c7e38155023a00547d68e8b00520ac401c83b305420b2a01cc447013a12341354019803601241cf804905920b0c070801b0c7216fc2e2800f002a00e419482a7055e070c0a3855d0b1e0184131804715e20064713804315fa1f6c40f8cd91b3a34c46c8809f1b2901862c7863900c204440584061903e072a01cc2c9058603842e280610b1e17ec2fc803880c302ec16440498092019c035804980c2006c00a80950b4209140658263059a070c0fe857d077e3cac02480db05721dfc08b40db802a0b1c15684988197006c04a85a100c20e1c0ca83c080c301840658067821200540e2806681970184035c10900d5018600d80950b4209141848b9d03f2006c2d08245002a0b1c7e380611e560f0a030c0a301420b1c0f4800d091606040bd806100520f04158857d0385025600d85bf0b8a003c00a8095173a011c15c8f0703f202841c240bb822a02c65a483c2812b006c2df85c5001e00541638b9d1e0e0c9c1e382ab055208bc0e1858f05960eac1c64043826a0f3201fc4bf069e12ec04a8f1d07b900e616180c1161601c41984037a00a0a3403e401b8012003e00a8037007e003c2e085c90e1600e406d400f817616442d1855101c60ddc04680b1001e006c7cd8aef0ca6066c3538204803702ec2d180b10aa21644071808d1f8a26fc01b8043076e0ec4026801a81630d540ac83da803700dc1c985a3001e0b2422d847b0902006c00281050161006e6a38d591aee30e46668d7100360bf2021c26500020f6c164845b008e040c00a80b10086001406589e2817700e43454037802a00dc01fc5c50b7e0fb201bc037007331040074037802a00dc2e085c9007100de16480ed1f320fdc00a80f101760f6c16180e1020e011c79582630162001422b89e3006e00fc56d8092820f1a2c00a80f1052d03e6329813305d2008405840ed802a03b4078c5c50b7e16740f5847681db0b240a580e303061a2c2a8808d04c9037e2ac8b49072a01dc0ae40db83d61a342c8821081a3152439140bf88fe3fd205dc5a30d1502ce0ec837a815f0c3425740a9802a10da052c30905cd024e0ee8360811b076c1e2408783ba0d4a038c1dd073901a617c89b6806f00dc20e405b8aa2164c078401f83660fcc63b801f19c1013e1f18f5e807f0e940544037885a0b4a00fc0370601007611d82390785002600a80090002003c0968317062a0c1c2ac801f04c63cac16381611d56001c725845b0dea1b6c0a580e309ae004c7af8207056e086c066813d003a35fc6be8ccf192a1514391401f801204b400781c7060e0d3472580e280131f6c00481cf003e00fc40f804f04c6028c16482c3022a04045a481f90306043413c8005198a35146a68c4f0ea9013e00481cf003e00fc40f804f040a0924071870f2041013e13281cf04ae02ca01fc01f0012073c01f826301460b241618007022a04045a481f903060a9c13c812b01f600146ad8343017d00fe00481c9002a0b24161811304ca16d401f84e901760f7a01fc0091b2e007c164826515a602345a481130392021c0a5803f009e096403483e4809f365c56981cf000a352c0f682fe807f013c13282c305560a9c17085b905c60f94076401f8012072400a82c90202033c00f8ec104ca038c083825d0409007e13285b505860b241ac82a70556016c30f80af0236023c1bb807105c2090a00cc0a502d20a02004c0091bd61ab4164811516920b0c00c801f0556186440f803e803f0b2408a80190012172400380c91bd617045a48113002a088c06880050126288426d801f103e35446a2828f04a5007e32d801f108d024e6f2809281a30b0c73680bb0409024e08a8deb000a024c40f82051aa235141298f1108d22e246a640939fc2196c7b18265003f07e407d4019858600242e482c9022a2d240808113002a007c05785310556290434c80cf04ca006412c8093047a0902067c1f90142039c1204019802a187c00c820d048609041da80570196055a057c2c30202088c13a85930496090c0fd81f702520224132401f8586170400f8619181a389c06f401f858617242e08223003e164c78880990495012e17984290271007e10280af026e012c57a40099cd2038c16481010226005413a800904ca007c12c82570052081408781ff00d31bac241401f8592038c13a800904ca16d41bb81151692034400f8007000a00f4423401f81a20b2407182750012) (ReplayFast.packedGroup 6 0x141378335001e12140058007103e10fc6628d431a9e30cc6478d030a922b240d587590ebe00c43be878d027e29f41a08348801f1af436085c704de0cd400383c2801b00240018637000600242e38001002a00342e085570c7e02cc318839500b601e4122400d8006171c00080090b82155c00a800d00170f1c2ab863f01663f6c005400d8b8e00042ab8327057618fc0af800b9e5611bc1ca4003801a000c004855701c6052c24a808d002e003c132800b01d63112005c00d0012155c00180e30296023400b800f02120024001800b001a1254620855701c6052c0468017001e26fc1328047057a03e400a8013040e00147e280070256060c7cc813d045a020a00bcf2b04c9003e0068003001212542ab85cb0b62038c0a5808d137e002c00a82650582026c1278217001e3114121807500f206941dc8017021a0adc7f181e700dd005e05080ae801f000c0048557137e172c2d8800d092a038c0a5808d04ca026c12782170016003c0dd81a7033e056c16883c2801f099404d8c41002a035c003803d000e00140a089111236242c48780a7122d003608a8f650012155c319800302960234132801708fe26fc01a847900160b04007863d1cd20e44050871f001a0edc03a823d04860aa4106400d937e052c1258241076207a4038849f001a00ba00bcf650012155c319800302960234132809b049e002c16085cb0b623f1431e8015002e12247348ec9009e010457e865d1f8d005e00485570c66000c0a5808d04ca026c127800b0582003c107863d08b6005423a8e69008202840518017047a0aa432f8251074202b200bc0090aae18cc001814b011a0994007800b0582026c127863d1cd21c7c10789bf08b60f0c1dd824100e20864042400f801218f400184d7001e1214088805e801f3d9400485570c66000c0a5808d001618f44df85cb09ae003c23f803508f22c6400a8e6901ae0014003814107820324139834b1ae9003e00a80c501ae001a005c003000200240058f2b06bd002e00482bb057e000c00083730aae116c23c847f0c66052c4df808d006a002c107838f1c663d94026803a8017000c0008009057e155c319814b011a11fc31e847905760dcc26b800b000e0ecc686804d0299002e22d80910782086c00581611a1a143c2868327033a0952005c2730075000e0048019000616742fd85f90016084a001c017041e006400786390b7e00242ab80150496090c03d807903d20e5400683670c863f3459a860b05823cb400d803f01d6008c001821f05ae06ca00dc019001e00547538101003e05fc0b240178032003c2df80090aae00541b38b350036005c003807300ee007407e8039005100760048019001e00542df83670115006e5a482c08033002400a801b001e002400c80150b7e0d9c23f8ef1072611e4242845b0c7218cc0e18021041e042c1258243058201d40fb81fb01b202240d282b7019a00740258ca91ba603446784021802a00240078019090a035c004801908f2005431981c3001e16fc1b3847f0726121422d86390aae001c01e801d103e0f1c50280fb0142080c0a8401d99b2365464c8d9b0a9208d200cc0190b42003c00a8009048618cc0e1857d0771006e2c784548033003c00a8009002e001c08880d6802f03040f4800d002e070c304860b036a0f0a00bc58f0afa0efa007c009057e005c18e8019002e00242ab801505763f34007801b1e56062a00dc5a1078601d403c818b0722059c05080ef0479003e79684c50032002400b85a10aae0f54321860b1f9a13b4566800f1e560ecc5ce400f802e002400c831b062a16842ab83d50b7e003c1d085dd0c8629041cb83091f9a0aec10782ef0bda0f0c00e806d01a6009c04d801b0042367c6d38c9d08ca0f42010c02108e241f40ef875b0e4a00dc01580331a320df46dc40379afa342c2b284508057030c214802b051a27ac4f98347124d00ae501894302422922010c38b067a0c4405c80aa803732a40428db108ca373a00cc45b002e168410780090aae005418a86330386051c17d82a10032091416583b30746034c04280370715006611c8174802f002415f8009002a005c2c785fb0bf2070c192835b0352068407f808101360ad200bc0090576155c00a8017018e001c03b807302aa053c0b38e8b05ea00a41ab80ee802f002415d8557002a005c38c8161203a0bec15080530bbe18cc317832703922f3c5208e8b01fe0064051832c8033287c1048f9d0779005e00b80510785005e00482bb0b7e005422d863d0c660f040e183a30afa003c10d80f7078602fc23c8a0504c600ea007ce2d0179002600780170b8e002200bc02b0036005c164801900ea01e41618093003f168412185bf0b8a033c08a826516920f5412c8097011e15f47f187d3026e203200bc0190056006c01082b91e5a005c3bf80e6802f008415c802b062a0064052807900f601d400d85a1041e00540a48167022a08f45a4807f0142277c132808f00860ee402480170646007c1884049822a13b40bf8049074e08ca024c25b058a0372021c0d9098613b4093828706220c8a010c02b003201e403a801b0b4200541638021013203640d2402180560b1c00c8239014a01e403a801b0b42083c2df85c5001e3f1c01087191de2145417d829f054206742ed81d1094220341d7839509b20f6402a40218032)) (q (ReplayFast.packedGroup 3 0x67c13181888003000c2e080090aae0054000800f002a00240018007000200340058004801b1b0435e85c10aae102c08c860f067500160038001001a037c001800700121b0435e86c7002a18c4111800505e206a417a4005800e000c00486c10d7a10fc60a85c7000a00041f386c7004a352c1c580d51af6133c034400d801218fc0014001800e0c7c00180070012171c00084850aae0aec31f86311e560e5400880450c3e396401640078012000c2e08557002a0034003800f84da07ac2c88520800f00340018009002a001c005c5c1016618c402d8242800f000c0068deb00121b0435e85c10b8e1ab42ab861d002a) (ReplayFast.packedGroup 0 0x9000600043638557016618c40548145034e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24575 : (runProg 6 (evenMask 217) (s24575,get4 s24575 0) p24575).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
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
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h8 h44 h78 h82 h86 h88 h90 h94 h100 h102 h104 h108 h118
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24575 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3774,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z961,Z5603,Z961,Z961⟩,⟨Z1989,(R (R Z6678 u44 44) u108 108),Z1989,Z1989⟩,(R u49 Z2914 49)⟩,⟨⟨(R u1 Z200 1),Z4358,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1179 u88 88),(R Z5811 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2180,(R (R Z7027 u44 44) u108 108),Z2180,Z2180⟩,Z3112⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4714,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1413,Z6070,Z1413,Z1413⟩,⟨Z2454,(R Z7307 u88 88),Z2454,Z2454⟩,(R u63 Z3270 63)⟩,⟨⟨(R u78 Z712 78),Z5260,(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6382 u44 44) u88 88) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2647,(R Z7590 u104 104),Z2647,Z2647⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,Z5661,Z979,Z979⟩,⟨Z2038,(R (R (R Z6759 u44 44) u82 82) u108 108),Z2038,Z2038⟩,Z2977⟩,⟨⟨(R u86 (R u78 Z281 78) 86),Z4472,(R u86 (R u78 Z281 78) 86),(R u86 (R u78 Z281 78) 86)⟩,⟨(R Z1257 u26 26),Z5834,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2238 u108 108),(R (R Z7132 u44 44) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z519 15),Z4958,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1437,Z6138,Z1437,Z1437⟩,⟨(R u49 Z2518 49),(R (R Z7389 u44 44) u108 108),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3317⟩,⟨⟨(R u79 Z745 79),Z5290,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1796 100),Z6455,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u100 Z2692 100),(R (R Z7705 u94 94) u104 104),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5730,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2113,(R Z6822 u104 104),Z2113,Z2113⟩,(R u90 Z3011 90)⟩,⟨⟨(R u8 Z372 8),Z4532,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z5861,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2345,(R (R (R Z7197 u44 44) u82 82) u108 108),Z2345,Z2345⟩,(R u118 Z3214 118)⟩,⟨⟨Z579,Z5007,Z579,Z579⟩,⟨Z1499,(R (R (R Z6213 u44 44) u82 82) u108 108),Z1499,Z1499⟩,⟨(R u113 Z2540 113),(R (R (R Z7496 u44 44) u88 88) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3399⟩,⟨⟨(R u15 (R u8 Z767 8) 15),Z5440,(R u15 (R u8 Z767 8) 15),(R u15 (R u8 Z767 8) 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R Z6550 u44 44) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u118 (R u86 Z2788 86) 118),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4218 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1075,(R Z5789 u102 102),Z1075,Z1075⟩,⟨Z2143,Z6929,Z2143,Z2143⟩,Z3071⟩,⟨⟨(R u65 Z440 65),(R Z4610 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,Z6008,Z1381,Z1381⟩,⟨(R u78 Z2381 78),(R (R (R Z7252 u44 44) u82 82) u108 108),(R u78 Z2381 78),(R u78 Z2381 78)⟩,(R u127 Z3251 127)⟩,⟨⟨(R Z617 u108 108),Z5214,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1628,Z6318,Z1628,Z1628⟩,⟨(R u49 Z2596 49),(R (R Z7524 u88 88) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3495⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5478 u102 102),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1925,(R (R Z6610 u44 44) u108 108),Z1925,Z1925⟩,⟨(R u127 Z2846 127),(R (R Z7847 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3800,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z966,Z5607,Z966,Z966⟩,⟨Z2015,(R (R Z6687 u44 44) u108 108),Z2015,Z2015⟩,(R u113 Z2940 113)⟩,⟨⟨(R u65 Z225 65),Z4366,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u8 Z1188 8),Z5817,(R u8 Z1188 8),(R u8 Z1188 8)⟩,⟨(R Z2184 u108 108),(R (R (R Z7048 u44 44) u82 82) u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4730,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1422 90),(R (R Z6084 u44 44) u108 108),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2478,(R (R Z7313 u88 88) u104 104),Z2478,Z2478⟩,(R u63 Z3274 63)⟩,⟨⟨(R (R u78 Z721 78) u94 94),Z5265,(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨(R Z1733 u36 36),Z6402,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2670 u36 36),Z7644,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z983,Z5683,Z983,Z983⟩,⟨(R u8 Z2045 8),(R (R Z6774 u44 44) u108 108),(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R Z2990 u26 26)⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z4490,(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨(R u90 Z1264 90),Z5843,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2300,(R (R (R Z7153 u44 44) u104 104) u108 108),Z2300,Z2300⟩,(R u127 Z3166 127)⟩,⟨⟨(R u79 Z543 79),Z4963,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1447,(R (R Z6151 u44 44) u108 108),Z1447,Z1447⟩,⟨(R u113 Z2527 113),(R Z7401 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3324⟩,⟨⟨(R u79 Z749 79),Z5297,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1800 100),(R (R Z6476 u44 44) u108 108),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2713 49),(R (R (R Z7724 u44 44) u94 94) u108 108),(R u49 Z2713 49),(R u49 Z2713 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4074,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1021 u88 88),Z5739,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2121,Z6842,Z2121,Z2121⟩,(R u63 Z3025 63)⟩,⟨⟨(R u8 Z377 8),Z4540,(R u8 Z377 8),(R u8 Z377 8)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z5919,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2350,(R (R Z7205 u82 82) u88 88),Z2350,Z2350⟩,(R Z3226 u94 94)⟩,⟨⟨(R Z590 u44 44),Z5011,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R (R Z1526 u14 14) u22 22) u26 26),(R Z6218 u82 82),(R (R (R Z1526 u14 14) u22 22) u26 26),(R (R (R Z1526 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2545 49),(R Z7506 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3432⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z5452,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1874,Z6558,Z1874,Z1874⟩,⟨(R u118 (R u86 Z2797 86) 118),(R (R Z7808 u44 44) u108 108),(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4238,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1130,(R Z5793 u102 102),Z1130,Z1130⟩,⟨Z2153,Z6972,Z2153,Z2153⟩,Z3082⟩,⟨⟨(R u65 Z449 65),Z4638,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1390,Z6014,Z1390,Z1390⟩,⟨(R u78 Z2390 78),(R (R Z7265 u82 82) u104 104),(R u78 Z2390 78),(R u78 Z2390 78)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z5219,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1651,(R (R Z6331 u44 44) u108 108),Z1651,Z1651⟩,⟨(R u49 Z2608 49),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3521⟩,⟨⟨Z917,Z5491,Z917,Z917⟩,⟨Z1931,Z6619,Z1931,Z1931⟩,(R u127 Z2852 127),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z971,Z5635,Z971,Z971⟩,⟨(R Z2024 u104 104),(R Z6714 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u113 Z2952 113)⟩,⟨⟨(R u65 Z233 65),Z4427,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u8 Z1192 8),Z5824,(R u8 Z1192 8),(R u8 Z1192 8)⟩,⟨(R Z2188 u108 108),(R Z7085 u88 88),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3124⟩,⟨⟨(R u90 Z501 90),(R Z4928 u102 102),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1429,(R Z6102 u82 82),Z1429,Z1429⟩,⟨(R Z2503 u108 108),(R (R Z7338 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z728 15),(R Z5278 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1737,Z6416,Z1737,Z1737⟩,⟨(R u100 Z2681 100),(R (R Z7662 u44 44) u108 108),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z987,Z5704,Z987,Z987⟩,⟨Z2083,(R Z6793 u88 88),Z2083,Z2083⟩,(R u90 Z2998 90)⟩,⟨⟨(R u79 Z343 79),Z4506,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1271 90),Z5853,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2319,(R (R Z7174 u82 82) u88 88),Z2319,Z2319⟩,Z3190⟩,⟨⟨(R u79 Z551 79),(R Z4982 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1455,(R (R Z6180 u82 82) u88 88),Z1455,Z1455⟩,⟨(R u113 Z2531 113),(R (R Z7429 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3335⟩,⟨⟨(R u79 Z754 79),Z5308,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1847 100),(R (R (R Z6514 u44 44) u94 94) u108 108),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R (R (R Z7749 u44 44) u104 104) u108 108),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4110,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1045 u22 22),Z5744,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2130,(R Z6894 u104 104),Z2130,Z2130⟩,(R u127 Z3050 127)⟩,⟨⟨(R u1 Z415 1),Z4548,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1355,(R Z5962 u82 82),Z1355,Z1355⟩,⟨Z2360,(R (R Z7212 u82 82) u88 88),Z2360,Z2360⟩,(R u63 Z3239 63)⟩,⟨⟨Z602,Z5042,Z602,Z602⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6272,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z7511 u88 88),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3463⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5457,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,Z6578,Z1897,Z1897⟩,⟨(R u63 Z2814 63),(R (R (R Z7823 u44 44) u104 104) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3701⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4320,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1142,(R Z5802 u102 102),Z1142,Z1142⟩,⟨(R Z2160 u44 44),(R (R Z6985 u94 94) u104 104),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3093⟩,⟨⟨Z459,Z4678,Z459,Z459⟩,⟨Z1399,(R Z6034 u82 82),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R (R Z7273 u44 44) u82 82) u104 104) u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z658 79),(R Z5238 u102 102),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z6359 u88 88) u94 94),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2623 113),(R (R Z7546 u88 88) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3545⟩,⟨⟨Z941,Z5503,Z941,Z941⟩,⟨Z1939,(R (R Z6654 u44 44) u108 108),Z1939,Z1939⟩,(R Z2880 u54 54),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z975,Z5648,Z975,Z975⟩,⟨Z2029,(R Z6748 u82 82),Z2029,Z2029⟩,(R u113 Z2958 113)⟩,⟨⟨Z244,Z4458,Z244,Z244⟩,⟨(R u8 Z1202 8),Z5830,(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨Z2229,(R (R Z7113 u44 44) u108 108),Z2229,Z2229⟩,(R u127 Z3151 127)⟩,⟨⟨Z512,Z4935,Z512,Z512⟩,⟨(R u90 Z1433 90),(R Z6115 u88 88),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2511 49),(R (R Z7357 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z741 15),(R Z5284 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1786 u36 36),(R (R Z6430 u44 44) u108 108),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u100 Z2687 100),(R (R Z7678 u44 44) u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,(R Z5722 u102 102),Z1004,Z1004⟩,⟨Z2108,(R (R Z6799 u88 88) u104 104),Z2108,Z2108⟩,Z3005⟩,⟨⟨(R u8 Z363 8),Z4522,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u90 Z1317 90),Z5857,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2339,(R (R (R Z7183 u44 44) u82 82) u108 108),Z2339,Z2339⟩,Z3200⟩,⟨⟨Z562,Z5001,Z562,Z562⟩,⟨(R Z1494 u94 94),(R Z6198 u82 82),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2535 113),(R Z7489 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3378⟩,⟨⟨(R u15 (R u8 Z763 8) 15),Z5432,(R u15 (R u8 Z763 8) 15),(R u15 (R u8 Z763 8) 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z6539,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u113 Z2739 113),(R (R Z7760 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4196,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1052 86),Z5749,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2135,(R (R (R Z6912 u44 44) u82 82) u108 108),Z2135,Z2135⟩,(R u127 Z3061 127)⟩,⟨⟨(R u1 Z424 1),(R Z4594 u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1366,Z5990,Z1366,Z1366⟩,⟨Z2375,(R (R (R Z7233 u44 44) u82 82) u108 108),Z2375,Z2375⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z613 u108 108),Z5054,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6295 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R (R (R Z7515 u88 88) u94 94) u104 104),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5462,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1918 u102 102),Z6586,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2834 127),(R (R Z7834 u44 44) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3707⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4334 u102 102),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1167,(R Z5806 u102 102),Z1167,Z1167⟩,⟨Z2170,(R (R Z7011 u44 44) u108 108),Z2170,Z2170⟩,(R Z3097 u44 44)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4696,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1403,Z6055,Z1403,Z1403⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u78 Z704 78),(R Z5249 u102 102),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6372 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2634 113),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3551⟩,⟨⟨Z951,Z5507,Z951,Z951⟩,⟨(R Z1950 u54 54),Z6670,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u118 Z2886 118),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3793,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z963,Z5604,Z963,Z963⟩,⟨Z1999,(R (R Z6679 u44 44) u108 108),Z1999,Z1999⟩,(R u49 Z2920 49)⟩,⟨⟨(R u1 Z201 1),Z4360,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1180 u88 88),(R Z5812 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2181,(R (R Z7028 u44 44) u108 108),Z2181,Z2181⟩,Z3115⟩,⟨⟨(R u78 Z492 78),Z4718,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1414,Z6078,Z1414,Z1414⟩,⟨(R Z2475 u44 44),(R Z7308 u88 88),(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u78 Z715 78),Z5261,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2658,(R (R Z7592 u44 44) u108 108),Z2658,Z2658⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,Z5662,Z980,Z980⟩,⟨(R u8 Z2039 8),(R Z6761 u82 82),(R u8 Z2039 8),(R u8 Z2039 8)⟩,Z2979⟩,⟨⟨(R u86 (R u78 Z290 78) 86),(R Z4478 u102 102),(R u86 (R u78 Z290 78) 86),(R u86 (R u78 Z290 78) 86)⟩,⟨(R Z1259 u26 26),Z5838,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2240 u108 108),(R Z7145 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u15 Z525 15),Z4959,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1438,Z6139,Z1438,Z1438⟩,⟨(R u49 Z2524 49),(R Z7398 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3318⟩,⟨⟨(R u79 Z746 79),Z5293,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1797 100),Z6463,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2693 100),(R (R (R Z7707 u44 44) u94 94) u108 108),(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3930,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5734,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2115,(R (R Z6824 u44 44) u108 108),Z2115,Z2115⟩,Z3012⟩,⟨⟨(R u8 Z373 8),Z4534,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z5863,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2347,(R (R Z7202 u82 82) u88 88),Z2347,Z2347⟩,Z3215⟩,⟨⟨(R Z587 u44 44),Z5008,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1504,(R (R (R Z6214 u44 44) u82 82) u108 108),Z1504,Z1504⟩,⟨Z2541,(R (R Z7501 u88 88) u94 94),Z2541,Z2541⟩,Z3417⟩,⟨⟨(R u15 Z768 15),Z5442,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R Z6551 u44 44) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u118 Z2790 118),(R Z7799 u104 104),(R u118 Z2790 118),(R u118 Z2790 118)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4222,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u118 (R u86 Z1112 86) 118),(R Z5790 u102 102),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨Z2144,(R Z6947 u88 88),Z2144,Z2144⟩,Z3073⟩,⟨⟨(R u65 Z441 65),(R Z4618 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R (R Z6010 u44 44) u108 108),Z1382,Z1382⟩,⟨(R u78 Z2384 78),(R Z7254 u82 82),(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z634 15),Z5215,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1629,(R Z6323 u104 104),Z1629,Z1629⟩,⟨(R u49 Z2597 49),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3496⟩,⟨⟨(R Z887 u22 22),(R Z5479 u102 102),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1926,(R (R Z6611 u44 44) u108 108),Z1926,Z1926⟩,(R u127 Z2847 127),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z967,(R Z5622 u102 102),Z967,Z967⟩,⟨Z2016,(R (R Z6688 u44 44) u108 108),Z2016,Z2016⟩,(R u113 Z2943 113)⟩,⟨⟨(R u65 Z226 65),Z4422,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1189,Z5818,Z1189,Z1189⟩,⟨(R Z2185 u108 108),(R (R Z7063 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R Z3121 u108 108)⟩,⟨⟨(R u78 Z498 78),Z4922,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u90 Z1423 90),Z6090,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R Z2479 u44 44),(R (R (R Z7315 u44 44) u88 88) u108 108),(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u127 Z3291 127)⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z5266,(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨(R Z1734 u36 36),(R Z6406 u94 94),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2671 u36 36),(R Z7645 u104 104),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3587⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨Z984,Z5689,Z984,Z984⟩,⟨(R u8 Z2046 8),Z6776,(R u8 Z2046 8),(R u8 Z2046 8)⟩,Z2992⟩,⟨⟨(R u15 Z320 15),Z4494,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1265 90),Z5844,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2303,(R Z7157 u104 104),Z2303,Z2303⟩,Z3175⟩,⟨⟨(R u79 Z544 79),Z4964,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1452,(R (R Z6152 u44 44) u108 108),Z1452,Z1452⟩,⟨(R u113 Z2528 113),(R (R Z7404 u88 88) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3325⟩,⟨⟨(R u79 Z750 79),Z5299,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1801 100),Z6490,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u49 Z2718 49),(R (R Z7736 u44 44) u108 108),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4078,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5740,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2122,(R Z6849 u104 104),Z2122,Z2122⟩,(R u63 Z3037 63)⟩,⟨⟨(R u8 Z378 8),Z4542,(R u8 Z378 8),(R u8 Z378 8)⟩,⟨Z1341,(R (R Z5935 u44 44) u108 108),Z1341,Z1341⟩,⟨Z2351,(R (R Z7207 u82 82) u88 88),Z2351,Z2351⟩,(R u63 Z3233 63)⟩,⟨⟨(R Z591 u44 44),(R Z5025 u102 102),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1553,(R Z6219 u82 82),Z1553,Z1553⟩,⟨(R u49 Z2549 49),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3434⟩,⟨⟨(R u79 Z790 79),Z5453,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1875,Z6559,Z1875,Z1875⟩,⟨(R u118 (R Z2800 u102 102) 118),(R (R Z7809 u44 44) u108 108),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩,Z3691⟩⟩,⟨⟨⟨Z139,Z4242,Z139,Z139⟩,⟨Z1132,(R Z5796 u102 102),Z1132,Z1132⟩,⟨Z2154,Z6974,Z2154,Z2154⟩,Z3086⟩,⟨⟨(R u65 Z450 65),Z4650,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1392,Z6026,Z1392,Z1392⟩,⟨(R u78 Z2393 78),(R (R (R Z7267 u44 44) u82 82) u108 108),(R u78 Z2393 78),(R u78 Z2393 78)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z5220,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z1653 u88 88) u94 94),Z6334,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2610 49),(R (R Z7539 u88 88) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3522⟩,⟨⟨Z922,Z5495,Z922,Z922⟩,⟨Z1933,Z6628,Z1933,Z1933⟩,Z2855,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z972,Z5638,Z972,Z972⟩,⟨(R Z2025 u104 104),Z6719,(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u113 Z2953 113)⟩,⟨⟨(R u65 Z237 65),Z4428,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u8 Z1199 8),Z5826,(R u8 Z1199 8),(R u8 Z1199 8)⟩,⟨Z2203,(R (R Z7088 u88 88) u104 104),Z2203,Z2203⟩,(R u63 Z3127 63)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4932,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1430,(R Z6103 u82 82),Z1430,Z1430⟩,⟨(R Z2504 u104 104),Z7340,(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u15 Z730 15),(R Z5281 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1753 100),Z6418,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 Z2683 100),(R (R (R Z7668 u44 44) u104 104) u108 108),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z988,(R Z5717 u102 102),Z988,Z988⟩,⟨Z2084,(R Z6794 u88 88),Z2084,Z2084⟩,(R u90 Z3001 90)⟩,⟨⟨(R u79 Z344 79),Z4510,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1277,Z5854,Z1277,Z1277⟩,⟨Z2326,(R Z7176 u82 82),Z2326,Z2326⟩,Z3196⟩,⟨⟨(R u79 Z555 79),Z4987,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1456,(R Z6184 u82 82),Z1456,Z1456⟩,⟨(R u113 Z2532 113),(R (R Z7448 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3343⟩,⟨⟨(R u79 Z755 79),Z5310,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1848 100),(R (R (R Z6515 u44 44) u94 94) u108 108),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z7753 u104 104),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4114,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1046 u22 22),Z5745,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2131,(R Z6901 u82 82),Z2131,Z2131⟩,(R u127 Z3051 127)⟩,⟨⟨(R u1 Z420 1),Z4550,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1356,Z5970,Z1356,Z1356⟩,⟨Z2362,(R (R Z7214 u82 82) u88 88),Z2362,Z2362⟩,(R u63 Z3241 63)⟩,⟨⟨Z605,Z5043,Z605,Z605⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6274 u44 44) u108 108),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2569 113),(R (R Z7512 u88 88) u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3464⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5458,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,Z6580,Z1911,Z1911⟩,⟨(R u63 Z2815 63),(R (R (R Z7824 u44 44) u104 104) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3703⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4322,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1153,(R Z5803 u102 102),Z1153,Z1153⟩,⟨Z2167,(R (R (R Z6987 u44 44) u94 94) u108 108),Z2167,Z2167⟩,(R Z3094 u44 44)⟩,⟨⟨Z463,Z4680,Z463,Z463⟩,⟨Z1400,(R Z6035 u82 82),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7275 u82 82) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z659 79),Z5243,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1657 u88 88),(R Z6362 u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2624 113),(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3546⟩,⟨⟨Z948,Z5504,Z948,Z948⟩,⟨Z1942,(R (R Z6655 u44 44) u108 108),Z1942,Z1942⟩,(R Z2881 u54 54),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3848,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,Z5650,Z976,Z976⟩,⟨Z2032,(R (R Z6750 u82 82) u88 88),Z2032,Z2032⟩,Z2961⟩,⟨⟨Z247,Z4462,Z247,Z247⟩,⟨(R Z1204 u22 22),Z5831,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2230,(R (R Z7121 u94 94) u104 104),Z2230,Z2230⟩,(R u127 Z3152 127)⟩,⟨⟨(R u15 Z513 15),Z4936,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u90 Z1434 90),Z6130,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2514 49),Z7359,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z742 79),Z5285,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1787 u36 36),(R (R Z6432 u44 44) u108 108),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u100 Z2689 100),(R (R Z7679 u44 44) u108 108),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,(R Z5723 u102 102),Z1005,Z1005⟩,⟨Z2109,(R (R (R Z6801 u44 44) u88 88) u108 108),Z2109,Z2109⟩,(R u90 Z3006 90)⟩,⟨⟨(R u8 Z365 8),Z4524,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u90 Z1318 90),Z5858,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2342,(R Z7185 u82 82),Z2342,Z2342⟩,(R Z3201 u54 54)⟩,⟨⟨Z565,(R Z5003 u102 102),Z565,Z565⟩,⟨(R Z1495 u94 94),(R Z6202 u82 82),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2536 113),(R (R Z7490 u88 88) u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3380⟩,⟨⟨(R u15 Z764 15),(R Z5434 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6546,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u113 Z2745 113),(R (R Z7762 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4202,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1053 86),Z5750,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2136,(R Z6914 u82 82),Z2136,Z2136⟩,(R u127 Z3062 127)⟩,⟨⟨(R u1 Z426 1),(R Z4598 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1369,Z5994,Z1369,Z1369⟩,⟨Z2377,(R Z7235 u82 82),Z2377,Z2377⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z614 u108 108),Z5209,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6300,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5463,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1919 u102 102),Z6598,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2837 127),(R (R Z7836 u44 44) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3716⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4342,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1168,(R Z5807 u102 102),Z1168,Z1168⟩,⟨Z2171,(R Z7016 u104 104),Z2171,Z2171⟩,Z3099⟩,⟨⟨(R u78 Z486 78),Z4698,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1404,(R Z6059 u94 94),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u78 Z706 78),Z5251,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6374 u88 88) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3553⟩,⟨⟨Z952,Z5508,Z952,Z952⟩,⟨Z1977,(R (R Z6674 u44 44) u108 108),Z1977,Z1977⟩,(R u118 Z2896 118),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z964,Z5605,Z964,Z964⟩,⟨Z2001,(R (R Z6680 u44 44) u108 108),Z2001,Z2001⟩,(R u49 Z2921 49)⟩,⟨⟨(R u1 Z213 1),Z4362,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1181,(R Z5814 u102 102),Z1181,Z1181⟩,⟨Z2182,(R (R Z7030 u44 44) u108 108),Z2182,Z2182⟩,(R Z3118 u108 108)⟩,⟨⟨(R u90 Z495 90),Z4722,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1415 u26 26),(R (R Z6082 u44 44) u108 108),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R Z2476 u44 44),(R (R Z7309 u88 88) u94 94),(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R u78 Z718 78) u94 94),Z5262,(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z6384 u44 44) u88 88) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2665,(R Z7612 u104 104),Z2665,Z2665⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3863,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z981,(R Z5673 u102 102),Z981,Z981⟩,⟨(R u8 Z2040 8),Z6767,(R u8 Z2040 8),(R u8 Z2040 8)⟩,Z2982⟩,⟨⟨Z300,Z4482,Z300,Z300⟩,⟨(R Z1260 u26 26),Z5839,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2241,(R (R Z7147 u44 44) u108 108),Z2241,Z2241⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z531 15),Z4961,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1439,Z6147,Z1439,Z1439⟩,⟨(R u113 Z2525 113),(R Z7399 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3320⟩,⟨⟨(R u79 Z747 79),Z5294,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1798 100),(R (R Z6474 u44 44) u108 108),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2695,(R (R (R (R Z7713 u44 44) u94 94) u104 104) u108 108),Z2695,Z2695⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4062,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5735,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2116,Z6826,Z2116,Z2116⟩,Z3018⟩,⟨⟨(R u8 Z374 8),Z4536,(R u8 Z374 8),(R u8 Z374 8)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5864,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2348,(R (R Z7203 u82 82) u88 88),Z2348,Z2348⟩,(R u118 Z3217 118)⟩,⟨⟨(R Z588 u44 44),Z5009,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R (R Z1521 u14 14) u22 22) u26 26),(R (R (R Z6215 u44 44) u82 82) u108 108),(R (R (R Z1521 u14 14) u22 22) u26 26),(R (R (R Z1521 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2543 49),(R Z7502 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3418⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z5443,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1871,(R (R Z6552 u44 44) u108 108),Z1871,Z1871⟩,⟨(R u118 (R u86 Z2792 86) 118),(R Z7802 u104 104),(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4224,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R Z5791 u102 102),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1123 u82 82) 86) u88 88) u94 94)⟩,⟨Z2145,(R Z6949 u88 88),Z2145,Z2145⟩,Z3075⟩,⟨⟨(R u65 Z446 65),Z4634,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1388,(R (R Z6011 u44 44) u108 108),Z1388,Z1388⟩,⟨Z2386,(R Z7256 u82 82),Z2386,Z2386⟩,(R u127 Z3253 127)⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z5216,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1630,Z6328,Z1630,Z1630⟩,⟨(R u49 Z2598 49),(R Z7527 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3498⟩,⟨⟨(R Z888 u26 26),Z5484,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1928,(R (R Z6612 u44 44) u108 108),Z1928,Z1928⟩,(R u127 Z2849 127),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3826,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R Z5623 u102 102),Z969,Z969⟩,⟨Z2019,Z6698,Z2019,Z2019⟩,(R u113 Z2946 113)⟩,⟨⟨(R u65 Z227 65),Z4425,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u8 Z1190 8),Z5819,(R u8 Z1190 8),(R u8 Z1190 8)⟩,⟨(R Z2186 u108 108),(R Z7075 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R Z3122 u108 108)⟩,⟨⟨(R u90 Z499 90),Z4924,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1424 90),Z6091,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7317 u88 88),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,(R u127 Z3292 127)⟩,⟨⟨(R (R u78 Z723 78) u94 94),Z5267,(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨(R Z1735 u36 36),Z6410,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2678,(R (R Z7647 u44 44) u108 108),Z2678,Z2678⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z985,Z5693,Z985,Z985⟩,⟨(R u8 Z2050 8),(R Z6779 u88 88),(R u8 Z2050 8),(R u8 Z2050 8)⟩,Z2994⟩,⟨⟨(R u79 Z340 79),Z4498,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1267 90),Z5847,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2304,(R (R Z7158 u44 44) u108 108),Z2304,Z2304⟩,Z3177⟩,⟨⟨(R u79 Z545 79),Z4965,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1453,(R (R Z6178 u82 82) u88 88),Z1453,Z1453⟩,⟨(R u113 Z2529 113),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3326⟩,⟨⟨(R u79 Z751 79),Z5303,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,(R Z6494 u94 94),Z1808,Z1808⟩,⟨(R u49 Z2719 49),(R (R Z7743 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3642⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4080,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1023,Z5741,Z1023,Z1023⟩,⟨Z2125,(R (R (R Z6864 u44 44) u104 104) u108 108),Z2125,Z2125⟩,(R u127 Z3045 127)⟩,⟨⟨Z406,Z4544,Z406,Z406⟩,⟨Z1343,Z5954,Z1343,Z1343⟩,⟨Z2356,(R (R (R Z7208 u82 82) u88 88) u104 104),Z2356,Z2356⟩,(R u63 Z3234 63)⟩,⟨⟨Z593,(R Z5027 u102 102),Z593,Z593⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6222 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),(R Z7508 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3437⟩,⟨⟨(R u79 Z791 79),(R Z5455 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1893,Z6566,Z1893,Z1893⟩,⟨Z2806,(R (R Z7811 u44 44) u108 108),Z2806,Z2806⟩,Z3697⟩⟩,⟨⟨⟨Z141,Z4250,Z141,Z141⟩,⟨Z1136,(R Z5797 u102 102),Z1136,Z1136⟩,⟨Z2155,(R Z6975 u104 104),Z2155,Z2155⟩,Z3089⟩,⟨⟨(R u65 Z452 65),Z4658,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,Z6028,Z1393,Z1393⟩,⟨(R Z2395 u102 102),(R Z7269 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z656 79),Z5221,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z6351 u88 88),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2621 113),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3525⟩,⟨⟨Z939,Z5496,Z939,Z939⟩,⟨Z1935,(R (R (R Z6634 u44 44) u104 104) u108 108),Z1935,Z1935⟩,Z2859,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3831,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,Z5639,Z973,Z973⟩,⟨(R Z2027 u104 104),(R (R Z6726 u44 44) u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u113 Z2955 113)⟩,⟨⟨(R u65 Z238 65),Z4438,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1200,Z5827,Z1200,Z1200⟩,⟨(R Z2212 u44 44),(R (R (R Z7090 u44 44) u88 88) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4933,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1431 90),Z6110,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R (R Z2505 u104 104) u108 108),(R (R (R Z7348 u44 44) u94 94) u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u15 Z735 15),(R Z5282 u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1763 u102 102),Z6420,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2684,(R (R Z7673 u44 44) u108 108),Z2684,Z2684⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,(R Z5718 u102 102),Z989,Z989⟩,⟨Z2104,(R (R Z6795 u88 88) u94 94),Z2104,Z2104⟩,Z3002⟩,⟨⟨(R u79 Z346 79),(R Z4518 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1280,Z5855,Z1280,Z1280⟩,⟨Z2330,(R Z7178 u82 82),Z2330,Z2330⟩,(R Z3198 u54 54)⟩,⟨⟨(R u79 Z556 79),Z4988,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1464,(R (R Z6190 u82 82) u94 94),Z1464,Z1464⟩,⟨(R u113 Z2533 113),(R Z7468 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3352⟩,⟨⟨(R u79 Z757 79),Z5312,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1854 100),Z6534,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u118 (R u113 Z2733 113) 118),(R (R Z7754 u44 44) u108 108),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4118,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1048 u22 22),Z5747,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2133,(R (R Z6903 u82 82) u88 88),Z2133,Z2133⟩,(R u127 Z3056 127)⟩,⟨⟨(R u1 Z421 1),Z4552,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1357,Z5978,Z1357,Z1357⟩,⟨Z2365,(R (R Z7220 u82 82) u104 104),Z2365,Z2365⟩,(R u63 Z3242 63)⟩,⟨⟨Z608,Z5047,Z608,Z608⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6275 u44 44) u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2570 113),(R (R Z7513 u88 88) u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3465⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5460,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,(R (R Z6583 u44 44) u108 108),Z1912,Z1912⟩,⟨(R u63 Z2820 63),(R (R (R Z7826 u44 44) u104 104) u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3704⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4326,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1154,(R Z5804 u102 102),Z1154,Z1154⟩,⟨Z2168,(R Z6994 u104 104),Z2168,Z2168⟩,(R Z3095 u44 44)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4682,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1401,Z6042,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7277 u82 82) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3264⟩,⟨⟨(R u79 Z660 79),Z5244,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1659,(R Z6366 u88 88),Z1659,Z1659⟩,⟨(R u113 Z2632 113),(R (R Z7548 u88 88) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3547⟩,⟨⟨Z949,Z5505,Z949,Z949⟩,⟨(R Z1945 u54 54),(R (R Z6656 u44 44) u108 108),(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R Z2883 u54 54),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3849,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,Z5659,Z977,Z977⟩,⟨Z2033,(R Z6752 u82 82),Z2033,Z2033⟩,Z2965⟩,⟨⟨(R u8 Z260 8),Z4466,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1235,Z5832,Z1235,Z1235⟩,⟨(R Z2236 u108 108),(R (R (R Z7123 u44 44) u94 94) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u15 Z517 15),Z4955,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u90 Z1435 90),Z6131,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2515 49),Z7374,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z743 79),Z5288,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1788 u36 36),Z6434,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2690 100),(R (R Z7681 u44 44) u108 108),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1006,(R Z5724 u102 102),Z1006,Z1006⟩,⟨Z2110,(R Z6803 u88 88),Z2110,Z2110⟩,(R u90 Z3007 90)⟩,⟨⟨(R u8 Z366 8),Z4526,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u90 Z1324 90),Z5859,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2343,(R (R Z7188 u82 82) u88 88),Z2343,Z2343⟩,(R u118 Z3208 118)⟩,⟨⟨Z568,Z5004,Z568,Z568⟩,⟨(R Z1496 u94 94),(R Z6204 u82 82),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2537 113),(R Z7491 u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3395⟩,⟨⟨(R u15 Z765 15),Z5435,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6547,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u118 Z2781 118),Z7767,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4206,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1057 86),Z5751,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2141,(R Z6925 u104 104),Z2141,Z2141⟩,(R u127 Z3063 127)⟩,⟨⟨(R u65 Z434 65),(R Z4602 u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,Z5998,Z1375,Z1375⟩,⟨(R u78 Z2378 78),(R (R (R Z7241 u82 82) u94 94) u104 104),(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z615 u108 108),Z5211,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1606,Z6310,Z1606,Z1606⟩,⟨Z2594,(R (R Z7519 u88 88) u94 94),Z2594,Z2594⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5473 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1920 u102 102),(R Z6602 u104 104),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2840 127),(R (R Z7843 u44 44) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3719⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4354,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1176 u88 88),(R Z5808 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2172,(R (R (R Z7017 u44 44) u104 104) u108 108),Z2172,Z2172⟩,Z3106⟩,⟨⟨(R u90 Z488 90),Z4706,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1411,Z6062,Z1411,Z1411⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u78 Z708 78),Z5256,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6378 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3557⟩,⟨⟨Z953,(R Z5599 u102 102),Z953,Z953⟩,⟨Z1978,(R (R Z6675 u44 44) u108 108),Z1978,Z1978⟩,(R (R Z2910 u88 88) u104 104),Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3799,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z965,Z5606,Z965,Z965⟩,⟨Z2002,(R (R Z6686 u44 44) u108 108),Z2002,Z2002⟩,(R u49 Z2932 49)⟩,⟨⟨(R u65 Z221 65),Z4364,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1187,(R Z5815 u102 102),Z1187,Z1187⟩,⟨(R Z2183 u108 108),(R (R Z7046 u82 82) u104 104),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3119⟩,⟨⟨(R u78 Z496 78),Z4726,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 Z1421 90),(R (R Z6083 u44 44) u108 108),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2477 u44 44),(R Z7312 u88 88),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z5264,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1712,(R Z6398 u88 88),Z1712,Z1712⟩,⟨Z2669,(R (R (R Z7613 u44 44) u104 104) u108 108),Z2669,Z2669⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,(R Z5677 u102 102),Z982,Z982⟩,⟨Z2044,(R Z6772 u104 104),Z2044,Z2044⟩,(R Z2989 u26 26)⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z4486,(R u15 (R u8 Z308 8) 15),(R u15 (R u8 Z308 8) 15)⟩,⟨(R u90 Z1262 90),Z5840,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2295,(R Z7152 u104 104),Z2295,Z2295⟩,(R u127 Z3165 127)⟩,⟨⟨(R u79 Z539 79),Z4962,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1445,(R (R Z6150 u44 44) u108 108),Z1445,Z1445⟩,⟨(R u113 Z2526 113),(R (R Z7400 u88 88) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3323⟩,⟨⟨(R u79 Z748 79),Z5295,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1799 100),(R (R Z6475 u44 44) u108 108),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2700,(R (R (R Z7718 u44 44) u94 94) u108 108),Z2700,Z2700⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4064,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1020 u82 82),Z5738,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2119,(R Z6841 u104 104),Z2119,Z2119⟩,(R u63 Z3024 63)⟩,⟨⟨(R u8 Z375 8),Z4538,(R u8 Z375 8),(R u8 Z375 8)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R Z5911 u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2349,(R (R (R Z7204 u82 82) u88 88) u94 94),Z2349,Z2349⟩,(R u118 Z3220 118)⟩,⟨⟨(R Z589 u44 44),Z5010,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R (R Z1525 u14 14) u22 22) u26 26),(R (R (R Z6216 u44 44) u82 82) u108 108),(R (R (R Z1525 u14 14) u22 22) u26 26),(R (R (R Z1525 u14 14) u22 22) u26 26)⟩,⟨(R u49 Z2544 49),(R (R Z7505 u88 88) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3420⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z5450,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1873,Z6555,Z1873,Z1873⟩,⟨(R u118 (R u86 Z2794 86) 118),(R (R Z7803 u44 44) u108 108),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4234,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1129,(R Z5792 u102 102),Z1129,Z1129⟩,⟨Z2146,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2146,Z2146⟩,Z3080⟩,⟨⟨(R u65 Z447 65),Z4636,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,(R (R Z6012 u44 44) u108 108),Z1389,Z1389⟩,⟨(R u78 Z2387 78),(R (R (R Z7260 u44 44) u82 82) u108 108),(R u78 Z2387 78),(R u78 Z2387 78)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z5218,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1631,(R (R Z6330 u44 44) u108 108),Z1631,Z1631⟩,⟨(R u49 Z2606 49),(R Z7530 u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3517⟩,⟨⟨(R (R Z889 u22 22) u26 26),Z5486,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1929,Z6615,Z1929,Z1929⟩,(R u127 Z2850 127),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3827,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z970,Z5628,Z970,Z970⟩,⟨Z2022,Z6713,Z2022,Z2022⟩,(R u113 Z2947 113)⟩,⟨⟨(R u65 Z232 65),Z4426,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1191,Z5820,Z1191,Z1191⟩,⟨Z2187,(R Z7083 u88 88),Z2187,Z2187⟩,(R Z3123 u108 108)⟩,⟨⟨Z500,Z4926,Z500,Z500⟩,⟨Z1428,Z6098,Z1428,Z1428⟩,⟨(R (R Z2502 u104 104) u108 108),(R Z7321 u94 94),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z727 15),(R Z5277 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1736 u36 36),Z6414,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2679 100),(R (R Z7655 u44 44) u108 108),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3604⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,Z5694,Z986,Z986⟩,⟨(R Z2051 u36 36),Z6790,(R Z2051 u36 36),(R Z2051 u36 36)⟩,(R u90 Z2995 90)⟩,⟨⟨(R u79 Z341 79),Z4502,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1268 90),Z5849,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2316,(R (R Z7166 u44 44) u108 108),Z2316,Z2316⟩,Z3184⟩,⟨⟨(R u79 Z550 79),Z4980,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1454,(R (R Z6179 u82 82) u88 88),Z1454,Z1454⟩,⟨(R u113 Z2530 113),(R Z7412 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3328⟩,⟨⟨(R u79 Z752 79),Z5307,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1817,(R Z6498 u94 94),Z1817,Z1817⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z7748 u104 104),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3644⟩⟩,⟨⟨⟨Z88,Z4106,Z88,Z88⟩,⟨(R Z1044 u22 22),Z5743,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2128,(R Z6884 u82 82),Z2128,Z2128⟩,(R u127 Z3049 127)⟩,⟨⟨(R u1 Z414 1),Z4546,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1344,Z5958,Z1344,Z1344⟩,⟨Z2359,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),Z2359,Z2359⟩,(R u63 Z3235 63)⟩,⟨⟨Z599,Z5032,Z599,Z599⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6230 u82 82),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),(R Z7509 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3460⟩,⟨⟨(R u79 Z794 79),Z5456,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1894,Z6570,Z1894,Z1894⟩,⟨(R u63 Z2808 63),(R (R (R Z7818 u44 44) u104 104) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3699⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4318,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1141,(R Z5801 u102 102),Z1141,Z1141⟩,⟨Z2156,(R (R Z6977 u44 44) u108 108),Z2156,Z2156⟩,(R Z3092 u44 44)⟩,⟨⟨Z455,Z4662,Z455,Z455⟩,⟨Z1394,Z6030,Z1394,Z1394⟩,⟨Z2401,(R (R Z7272 u82 82) u104 104),Z2401,Z2401⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z657 79),Z5236,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1655 u94 94),(R Z6354 u88 88),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2622 113),(R Z7542 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3536⟩,⟨⟨Z940,Z5499,Z940,Z940⟩,⟨Z1937,(R (R (R Z6636 u44 44) u104 104) u108 108),Z1937,Z1937⟩,Z2878,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3832,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z974,Z5643,Z974,Z974⟩,⟨(R Z2028 u104 104),(R Z6731 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u113 Z2956 113)⟩,⟨⟨(R u65 Z239 65),Z4454,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u8 Z1201 8),Z5828,(R u8 Z1201 8),(R u8 Z1201 8)⟩,⟨(R Z2214 u44 44),(R Z7100 u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u90 Z505 90),Z4934,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u90 Z1432 90),(R Z6114 u88 88),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2510 49),(R Z7355 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u15 Z737 15),(R Z5283 u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1765,(R Z6424 u104 104),Z1765,Z1765⟩,⟨(R u100 Z2685 100),Z7677,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,(R Z5721 u102 102),Z990,Z990⟩,⟨Z2107,(R Z6798 u88 88),Z2107,Z2107⟩,(R u90 Z3004 90)⟩,⟨⟨(R Z349 u72 72),(R Z4520 u102 102),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1287,Z5856,Z1287,Z1287⟩,⟨Z2338,(R Z7180 u82 82),Z2338,Z2338⟩,(R Z3199 u54 54)⟩,⟨⟨(R u79 Z557 79),Z4989,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1465,(R Z6194 u82 82),Z1465,Z1465⟩,⟨(R u113 Z2534 113),(R (R (R Z7469 u44 44) u104 104) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3357⟩,⟨⟨Z758,Z5431,Z758,Z758⟩,⟨(R u100 Z1860 100),Z6538,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2738 113),(R (R Z7759 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3661⟩⟩,⟨⟨⟨Z113,Z4194,Z113,Z113⟩,⟨(R u86 Z1051 86),Z5748,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2134,(R (R Z6910 u82 82) u104 104),Z2134,Z2134⟩,(R u127 Z3057 127)⟩,⟨⟨(R u1 Z423 1),(R Z4592 u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1364,Z5982,Z1364,Z1364⟩,⟨Z2369,(R (R (R Z7222 u44 44) u82 82) u108 108),Z2369,Z2369⟩,(R u63 Z3244 63)⟩,⟨⟨Z612,Z5052,Z612,Z612⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6276 u44 44) u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R (R Z7514 u88 88) u94 94),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5461,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1917,(R (R Z6584 u44 44) u108 108),Z1917,Z1917⟩,⟨(R u63 Z2826 63),(R (R Z7833 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3706⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4328,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1155,(R Z5805 u102 102),Z1155,Z1155⟩,⟨Z2169,(R (R Z6996 u44 44) u108 108),Z2169,Z2169⟩,(R Z3096 u44 44)⟩,⟨⟨(R Z483 u26 26),Z4694,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1402,Z6050,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u78 Z702 78),Z5245,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6371 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2633 113),(R (R Z7551 u88 88) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3550⟩,⟨⟨Z950,Z5506,Z950,Z950⟩,⟨(R Z1948 u54 54),Z6658,(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z2884,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,Z5660,Z978,Z978⟩,⟨(R u8 Z2034 8),(R (R Z6757 u82 82) u104 104),(R u8 Z2034 8),(R u8 Z2034 8)⟩,Z2968⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z4470,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1256 u26 26),Z5833,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2237 u108 108),(R Z7130 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z518 15),(R Z4957 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1436 90),Z6134,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2516 49),(R (R (R Z7378 u44 44) u104 104) u108 108),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3316⟩,⟨⟨(R u79 Z744 79),Z5289,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1789 u36 36),Z6454,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2691,(R (R (R Z7692 u44 44) u94 94) u108 108),Z2691,Z2691⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1016,Z5728,Z1016,Z1016⟩,⟨Z2112,Z6815,Z2112,Z2112⟩,(R u90 Z3010 90)⟩,⟨⟨(R u8 Z369 8),Z4528,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u90 Z1330 90),Z5860,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2344,(R (R Z7195 u82 82) u104 104),Z2344,Z2344⟩,(R u118 Z3211 118)⟩,⟨⟨Z576,Z5005,Z576,Z576⟩,⟨(R Z1497 u94 94),(R Z6211 u82 82),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2538 113),(R (R Z7494 u88 88) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3397⟩,⟨⟨(R u15 (R u8 Z766 8) 15),Z5438,(R u15 (R u8 Z766 8) 15),(R u15 (R u8 Z766 8) 15)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z6549 u44 44) u108 108),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z7797 u104 104),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4210,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1058 86),Z5752,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2142,(R (R Z6927 u44 44) u108 108),Z2142,Z2142⟩,Z3068⟩,⟨⟨(R u65 Z437 65),(R Z4606 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1376,Z6006,Z1376,Z1376⟩,⟨Z2380,(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),Z2380,Z2380⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z616 u108 108),(R Z5213 u102 102),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1617,Z6314,Z1617,Z1617⟩,⟨(R u49 Z2595 49),(R Z7523 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3493⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5477 u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R Z1922 u102 102),Z6608,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2841 127),(R (R Z7845 u44 44) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3721⟩⟩,⟨⟨⟨Z194,Z4356,Z194,Z194⟩,⟨(R Z1177 u88 88),(R Z5810 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2179,(R Z7021 u104 104),Z2179,Z2179⟩,Z3108⟩,⟨⟨Z489,Z4710,Z489,Z489⟩,⟨Z1412,Z6066,Z1412,Z1412⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7293 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u78 Z710 78),(R Z5259 u102 102),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6379 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2645,(R (R (R Z7560 u44 44) u88 88) u108 108),Z2645,Z2645⟩,Z3559⟩,⟨⟨Z960,Z5600,Z960,Z960⟩,⟨Z1981,(R (R Z6676 u44 44) u108 108),Z1981,Z1981⟩,Z2912,Z3773⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24575 ok24575)
