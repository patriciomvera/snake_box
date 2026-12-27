import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s36625 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1958079) (lf 1044936275599491108) (lf 90117)) (node (lf 30239724216359) (lf 819749701120606252) (lf 9002902928456405270596) (lf 30239724216359)) (node (lf 103916399599773) (lf 7084387486198430908456) (lf 103916399599773) (lf 103916399599773)) (node (lf 14832803997) (lf 127550328922192) (lf 14832803997) (lf 14832803997))) (node (node (lf 11476885643) (lf 3244337) (lf 9003056034351061729318) (lf 11476885643)) (node (lf 1417261) (lf 1080980466318344227) (lf 1417261) (lf 1417261)) (node (lf 860231) (lf 7896134305132256542774) (lf 860231) (lf 860231)) (node (lf 9076870068535266164902) (lf 6789203536828359393292) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14161207443) (lf 3514795) (lf 972885277557686320) (lf 14161207443)) (node (lf 62125695672337) (lf 7822284257551779889168) (lf 62125695672337) (lf 62125695672337)) (node (lf 102158438020455122562727954) (lf 1044940126843371540) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040714415) (lf 801722100888240148) (lf 16040714415) (lf 16040714415))) (node (node (lf 85837127663780156267462668) (lf 981891930814890000) (lf 8707709980683172020280) (lf 85837127663780156267462668)) (node (lf 9076653869361651925158) (lf 1135023662652096536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 860288695843356722) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443449529) (lf 8117513229723985657876) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 1335435) (lf 3195149) (lf 972885277557686308) (lf 1335435)) (node (lf 8486322021408760414342) (lf 927837191689322542) (lf 8707908145663846449220) (lf 8486322021408760414342)) (node (lf 516143) (lf 7600842279266732589100) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 1062977062656868447) (lf 1892581) (lf 1892581))) (node (node (lf 11610988683) (lf 3350935) (lf 7231970447087142141994) (lf 11610988683)) (node (lf 59926672416781) (lf 927820693310210064) (lf 59926672416781) (lf 59926672416781)) (node (lf 12175328519691862294538) (lf 9298239982621621616704) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742795) (lf 882782498147827724) (lf 7315742795) (lf 7315742795))) (node (node (lf 85771907383428) (lf 3482023) (lf 129749620490288) (lf 85771907383428)) (node (lf 133603213598867) (lf 9298140877041540218896) (lf 133603213598867) (lf 133603213598867)) (node (lf 48933972369477) (lf 111063492804644) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175169768) (lf 801722102901522452) (lf 16175169768) (lf 16175169768))) (node (node (lf 8117414157133615939732) (lf 107214866432024) (lf 9002902921859335503928) (lf 8117414157133615939732)) (node (lf 12953526455) (lf 7084324429206577840156) (lf 12953526455) (lf 12953526455)) (node (lf 1108004270018969750) (lf 972882535221231672) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16980599003) (lf 828753594659684388) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 10000375941) (lf 3473693) (lf 990907372917112868) (lf 10000375941)) (node (lf 3825606697) (lf 1135007172595253302) (lf 1098989367538090058) (lf 3825606697)) (node (lf 1597507) (lf 9298023798844391161900) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 9002677717688710758412) (lf 1876069) (lf 1876069))) (node (node (lf 5301985295) (lf 3293515) (lf 1044928579018293290) (lf 5301985295)) (node (lf 129754989961356) (lf 6420223621556246741008) (lf 129754989961356) (lf 129754989961356)) (node (lf 15906611341) (lf 860278797688422412) (lf 15906611341) (lf 15906611341)) (node (lf 68727060930605) (lf 8707836057283482812428) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 963870385950048390) (lf 3408255) (lf 6936804531906789441586) (lf 963870385950048390)) (node (lf 4094107685) (lf 1080956277062172696) (lf 4094107685) (lf 4094107685)) (node (lf 51132995510293) (lf 909832139229970470) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007157) (lf 7231970434992514236436) (lf 2007157) (lf 2007157))) (node (node (lf 1564833) (lf 819744752848519196) (lf 7305793462074738245692) (lf 1564833)) (node (lf 138001394393259) (lf 9297996768450533867548) (lf 138001394393259) (lf 138001394393259)) (node (lf 104576584825608357357895706) (lf 107764957970500) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672121417788) (lf 1044928579017981988) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2751668241) (lf 3424553) (lf 972868784883105830) (lf 2751668241)) (node (lf 90068884532267570048622626) (lf 963877535526600768) (lf 9003056058540317540434) (lf 90068884532267570048622626)) (node (lf 5839118407) (lf 8855274920576303972398) (lf 5839118407) (lf 5839118407)) (node (lf 16443547845) (lf 6936741460621285212172) (lf 16443547845) (lf 16443547845))) (node (node (lf 5436219409) (lf 3424599) (lf 972878680487821360) (lf 5436219409)) (node (lf 1071961176664227982) (lf 8855211853688846254096) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130855776895174) (lf 1062954524816015372) (lf 130855776895174) (lf 130855776895174)) (node (lf 16980484325) (lf 972858889278357524) (lf 16980484325) (lf 16980484325))) (node (node (lf 14698111123) (lf 878287698908119056) (lf 9002893911361545863218) (lf 14698111123)) (node (lf 65424767508503) (lf 864791188308672536) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510599237781) (lf 1062954526829281322) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023655) (lf 8707745989688981749780) (lf 2023655) (lf 2023655))) (node (node (lf 12953329821) (lf 837761900606865448) (lf 990895278289190972) (lf 12953329821)) (node (lf 33539064438813) (lf 7600833269868454576168) (lf 33539064438813) (lf 33539064438813)) (node (lf 1567303803656110108) (lf 1062958376529264710) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1139548160517701820) (lf 846774590507466788) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 155659) (lf 8657969217) (lf 891816085010481188) (lf 155659)) (node (lf 56628003266567) (lf 927836092177694764) (lf 1044942872669454404) (lf 56628003266567)) (node (lf 139101174472877) (lf 7822284270745919422504) (lf 139101174472877) (lf 139101174472877)) (node (lf 778327) (lf 134148203995216) (lf 778327) (lf 778327))) (node (node (lf 15944059559941) (lf 3424565) (lf 891806189405732906) (lf 15944059559941)) (node (lf 59926672416811) (lf 1080981569252753494) (lf 59926672416811) (lf 59926672416811)) (node (lf 7047159877) (lf 7822347331036307374138) (lf 7047159877) (lf 7047159877)) (node (lf 13282160193960349040680) (lf 7305739392490930634764) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 7748434236364146507923) (lf 3342691) (lf 1098986069003108400) (lf 7748434236364146507923)) (node (lf 62126769446929) (lf 9298023783451228373008) (lf 62126769446929) (lf 62126769446929)) (node (lf 118211795902611) (lf 1098983322371915796) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129722695729) (lf 891794094777827348) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 103914386186381) (lf 1135014318145765392) (lf 7748515317645549535288) (lf 103914386186381)) (node (lf 1515577) (lf 6346436651858344083484) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 891817741525762098) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135256306548920) (lf 8560262109091584475156) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 7158066364012550996100) (lf 3375377) (lf 108857020432420) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 1135002774548742190) (lf 945864778902536262) (lf 31338833174565)) (node (lf 1564847) (lf 9297942734051098345516) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 6124985642184786214924) (lf 1876131) (lf 1876131))) (node (node (lf 95118293082253) (lf 3473729) (lf 8707709972986590625834) (lf 95118293082253)) (node (lf 59927477723149) (lf 1080943082922508304) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893197963) (lf 9298113889528636407886) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 9002893890470824935436) (lf 16846266603) (lf 16846266603))) (node (node (lf 954848892909928580) (lf 3309943) (lf 1062964968028782640) (lf 954848892909928580)) (node (lf 1089973376418857106) (lf 783712100156669976) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327672045651) (lf 118760074313764) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896979) (lf 9002812830075578630164) (lf 7986896979) (lf 7986896979))) (node (node (lf 270363) (lf 113262784528408) (lf 1062950674377605176) (lf 270363)) (node (lf 1531963) (lf 8043555121041219354652) (lf 1531963) (lf 1531963)) (node (lf 48934106603545) (lf 882808887433527356) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846250203) (lf 972868784883023908) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1105927) (lf 3408159) (lf 1098997064119549988) (lf 1105927)) (node (lf 89464347826477860678582308) (lf 927848738104918074) (lf 1098993765584617552) (lf 89464347826477860678582308)) (node (lf 680003) (lf 7896161321232462676012) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 828739301008506892) (lf 7047258149) (lf 7047258149))) (node (node (lf 13892722831) (lf 3440975) (lf 8560280135584721895466) (lf 13892722831)) (node (lf 25841409253391) (lf 7600815242275805528080) (lf 25841409253391) (lf 25841409253391)) (node (lf 129757137682572) (lf 860288693293219852) (lf 129757137682572) (lf 129757137682572)) (node (lf 13429788193594314407980) (lf 8707908114877520871436) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 5973155865) (lf 89619861889040) (lf 7969822200036403380274) (lf 5973155865)) (node (lf 7852204069) (lf 837764092583575576) (lf 7852204069) (lf 7852204069)) (node (lf 102762974726248130400518164) (lf 1098983323579875366) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980549875) (lf 7748479269057321205780) (lf 16980549875) (lf 16980549875))) (node (node (lf 1237135) (lf 927831143905607708) (lf 8560172059089269456956) (lf 1237135)) (node (lf 9224227824150620029098) (lf 7822347314543632957468) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407855819) (lf 972885278027612228) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245789) (lf 101158828245028) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 9740061028098951397380) (lf 3326251) (lf 9002812839971183280166) (lf 9740061028098951397380)) (node (lf 96218878664843) (lf 1080971125838446656) (lf 9003074076237361938520) (lf 96218878664843)) (node (lf 1035941177349128326) (lf 9298023799943902789678) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986798663) (lf 8560054939110678544396) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731948684) (lf 3277145) (lf 1098979471933243440) (lf 9731948684)) (node (lf 62125695688749) (lf 7084333429808762830864) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071970524325265550) (lf 860280997248581652) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1957999) (lf 1098959680723779604) (lf 1957999) (lf 1957999))) (node (node (lf 8043618171440365453450) (lf 878296495001272336) (lf 9002920932959310135346) (lf 8043618171440365453450)) (node (lf 65424633159703) (lf 864793387331960856) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 101161445556272) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880247) (lf 8117459186528457113620) (lf 16577880247) (lf 16577880247))) (node (node (lf 1581217) (lf 927848736896958504) (lf 9002956967253887303740) (lf 1581217)) (node (lf 4362575901) (lf 8855211866882985787432) (lf 4362575901) (lf 4362575901)) (node (lf 16980353243) (lf 972888583004946506) (lf 16980353243) (lf 16980353243)) (node (lf 1056879) (lf 972875381952888868) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 1204357) (lf 3227907) (lf 972880879511109668) (lf 1204357)) (node (lf 96218610196615) (lf 1080958476085461027) (lf 8117513256112264724548) (lf 96218610196615)) (node (lf 1135012671898730668) (lf 7822347321140702724136) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 14765719712) (lf 990910678095855704) (lf 14765719712) (lf 14765719712))) (node (node (lf 9887652990688889487364) (lf 3506487) (lf 1062942977795948586) (lf 9887652990688889487364)) (node (lf 33538124898317) (lf 1135039058432458864) (lf 33538124898317) (lf 33538124898317)) (node (lf 729169) (lf 7896134310629814681664) (lf 729169) (lf 729169)) (node (lf 16175145189) (lf 8707691942095406694412) (lf 16175145189) (lf 16175145189))) (node (node (lf 46730922074131) (lf 3244397) (lf 1044943972181000240) (lf 46730922074131)) (node (lf 91882494649641645356941328) (lf 8855364976076177129488) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 133605092909203) (lf 12818186276) (lf 133605092909203) (lf 133605092909203)) (node (lf 111225898279995991999184944) (lf 990873288056373268) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 103914654638221) (lf 107213658325016) (lf 8707746009480191049784) (lf 103914654638221)) (node (lf 35737953558569) (lf 7600815248872875294748) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804250415303) (lf 990896933328093234) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615731) (lf 8707854076080038838292) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 303109) (lf 3522833) (lf 1098987168514752548) (lf 303109)) (node (lf 3288670247) (lf 878307492667850806) (lf 1098987168514834502) (lf 3288670247)) (node (lf 96718788228421268288241696) (lf 7084387488397454164012) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892515) (lf 6789068428839538032652) (lf 1892515) (lf 1892515))) (node (node (lf 10537246853) (lf 3178821) (lf 7969876238833885413418) (lf 10537246853)) (node (lf 103915460059277) (lf 6420169578360718196752) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906463941) (lf 9298239990318203011150) (lf 15906463941) (lf 15906463941)) (node (lf 16040943787) (lf 972854491232206860) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691192343) (lf 3375485) (lf 1062968266563715120) (lf 3691192343)) (node (lf 3825623061) (lf 1080949679992307736) (lf 3825623061) (lf 3825623061)) (node (lf 64327135158293) (lf 129755190755364) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443662547) (lf 7453313349478921994260) (lf 16443662547) (lf 16443662547))) (node (node (lf 221199) (lf 131952334995480) (lf 8117540271112959230008) (lf 221199)) (node (lf 94902964506261946789871642) (lf 7822203199355556839452) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564384981) (lf 972882535489667132) (lf 14564384981) (lf 14564384981)) (node (lf 2072701) (lf 93461709930532) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208351879) (lf 3178789) (lf 1099005860212703268) (lf 11208351879)) (node (lf 15570641062) (lf 981891933633462330) (lf 1062970465587003472) (lf 15570641062)) (node (lf 1728707) (lf 8855401020266358947884) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 76971182948364) (lf 7852564549) (lf 7852564549))) (node (node (lf 13892706439) (lf 3293521) (lf 846774590507466800) (lf 13892706439)) (node (lf 91277957943849737030778894) (lf 9297915697060171284496) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523139655) (lf 891817738975625228) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175177963) (lf 81367081975828) (lf 16175177963) (lf 16175177963))) (node (node (lf 3959660571) (lf 113260637044803) (lf 7231970451485188653106) (lf 3959660571)) (node (lf 7852236821) (lf 963864884028997656) (lf 7852236821) (lf 7852236821)) (node (lf 119311307530389) (lf 882810541734133802) (lf 119311307530389) (lf 119311307530389)) (node (lf 16980549845) (lf 8707709960891962720276) (lf 16980549845) (lf 16980549845))) (node (node (lf 1318945) (lf 981874339434151964) (lf 7748524327043827548220) (lf 1318945)) (node (lf 1548349) (lf 8855392004271011168284) (lf 1548349) (lf 1548349)) (node (lf 1126020867820175514) (lf 1062957271447494724) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 139105067049149) (lf 111055640854564) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2885787659) (lf 3457325) (lf 7969822193439333613606) (lf 2885787659)) (node (lf 102816082649227) (lf 963883580894396494) (lf 102816082649227) (lf 102816082649227)) (node (lf 5973270597) (lf 8043735274921919152174) (lf 5973270597) (lf 5973270597)) (node (lf 16577798375) (lf 828739301008605196) (lf 16577798375) (lf 16577798375))) (node (node (lf 1204243) (lf 3490139) (lf 972880879511109680) (lf 1204243)) (node (lf 35737416622097) (lf 8855220860888101011472) (lf 35737416622097) (lf 35737416622097)) (node (lf 7583965201) (lf 860290892853379092) (lf 7583965201) (lf 7583965201)) (node (lf 16175194347) (lf 8560036929110215540756) (lf 16175194347) (lf 16175194347))) (node (node (lf 33537050976269) (lf 878304191582781456) (lf 9002983983354093436978) (lf 33537050976269)) (node (lf 93696104730989123407757334) (lf 954868679756480536) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 108864469516336) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577896681) (lf 9002920916466635718676) (lf 16577896681) (lf 16577896681))) (node (node (lf 352291) (lf 981877088682983464) (lf 8707854098070271393852) (lf 352291)) (node (lf 68723839311901) (lf 7084333443002902364200) (lf 68723839311901) (lf 68723839311901)) (node (lf 14832853149) (lf 1098989372571549770) (lf 14832853149) (lf 14832853149)) (node (lf 1007711) (lf 1098976173398310948) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1098981670956531748) (lf 1204359)) (node (lf 127005875364007) (lf 819750800632234030) (lf 8560262135479863541828) (lf 127005875364007)) (node (lf 1135012671898615964) (lf 9298239969427482083368) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 876645) (lf 1044956072647655516) (lf 876645) (lf 876645))) (node (node (lf 86321394720907) (lf 3440955) (lf 7305739408983605051434) (lf 86321394720907)) (node (lf 26941055082509) (lf 783705503086870544) (lf 26941055082509) (lf 26941055082509)) (node (lf 50033081278475) (lf 8855392024062220468288) (lf 50033081278475) (lf 50033081278475)) (node (lf 1080992019110461608) (lf 7453331359479384997900) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5704458261) (lf 3285391) (lf 1098989367538040880) (lf 5704458261)) (node (lf 7718002739) (lf 9298113855443775946768) (lf 7718002739) (lf 7718002739)) (node (lf 8929206032956583854226) (lf 105015977410596) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 132507124990184) (lf 6789203541226405904404) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 121508719730837) (lf 107214061027352) (lf 7748524324844804292664) (lf 121508719730837)) (node (lf 4362543129) (lf 9297915703657241051164) (lf 4362543129) (lf 4362543129)) (node (lf 135804116066455) (lf 882810542673657912) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255332411) (lf 9003074038853966594068) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 4630618117) (lf 3490073) (lf 120952453726244) (lf 4630618117)) (node (lf 3288670245) (lf 963870386754863158) (lf 8560280150977884684358) (lf 3288670245)) (node (lf 869299194305118368) (lf 7600923344060025405484) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990851) (lf 7748299120674179547148) (lf 1990851) (lf 1990851))) (node (node (lf 1171471) (lf 3342661) (lf 8707755008982864412714) (lf 1171471)) (node (lf 103365704237196) (lf 8043483056850111528976) (lf 103365704237196) (lf 103365704237196)) (node (lf 15906463885) (lf 8855419057754612645974) (lf 15906463885) (lf 15906463885)) (node (lf 9224444023324234301610) (lf 1098955282677628940) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 14429642899) (lf 3506557) (lf 1098999263142838320) (lf 14429642899)) (node (lf 7852236851) (lf 819747494782369816) (lf 7852236851) (lf 7852236851)) (node (lf 64327403610181) (lf 860285396503117862) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315731) (lf 8117396136133673811988) (lf 16846315731) (lf 16846315731))) (node (node (lf 86441664369572614215221262) (lf 756694358065217564) (lf 9003002001051137835064) (lf 86441664369572614215221262)) (node (lf 103916399648939) (lf 7822239228152575868956) (lf 103916399648939) (lf 103916399648939)) (node (lf 1794139) (lf 1098983325056270396) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 891806189405683748) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 828753594659766310) (lf 13356032135)) (node (lf 1400875) (lf 927847087293972544) (lf 1099008059235991632) (lf 1400875)) (node (lf 15369674949) (lf 7822239238048180518958) (lf 15369674949) (lf 15369674949)) (node (lf 16443580645) (lf 1098955282677268492) (lf 16443580645) (lf 16443580645))) (node (node (lf 3288473615) (lf 3391829) (lf 846777889042399280) (lf 3288473615)) (node (lf 131403384938639) (lf 7600833256674315042832) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644899552838074382) (lf 945860934504169484) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175177957) (lf 882786895388770324) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537361547) (lf 89619861536784) (lf 9002857882564526833714) (lf 10537361547)) (node (lf 1499191) (lf 864786790262095896) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 972882534281707562) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 7748515297854340235284) (lf 2023543) (lf 2023543))) (node (node (lf 2214797329) (lf 774711505823563816) (lf 909830484191166524) (lf 2214797329)) (node (lf 68723839311931) (lf 6420241649148895789096) (lf 68723839311931) (lf 68723839311931)) (node (lf 51133398294557) (lf 108864469598278) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104127525053) (lf 127550328537124) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 10403029131) (lf 3457327) (lf 882796791798988838) (lf 10403029131)) (node (lf 8633913991695816810658) (lf 1135020368882270286) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7047094343) (lf 9298239972726016966702) (lf 7047094343) (lf 7047094343)) (node (lf 16040911015) (lf 990868890009862156) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403094675) (lf 3244381) (lf 1098981670956531760) (lf 10403094675)) (node (lf 26941055115281) (lf 8855256889685120040976) (lf 26941055115281) (lf 26941055115281)) (node (lf 47834460741651) (lf 81370236452884) (lf 47834460741651) (lf 47834460741651)) (node (lf 16040943823) (lf 6936741465019331723284) (lf 16040943823) (lf 16040943823))) (node (node (lf 85835946946058649289785356) (lf 954852740864573456) (lf 7231970454783723536440) (lf 85835946946058649289785356)) (node (lf 135802102669479) (lf 963883575726948376) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 118760074313776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577798329) (lf 1044916484390387732) (lf 16577798329) (lf 16577798329))) (node (node (lf 1466531) (lf 1134999476013858856) (lf 891820483728162884) (lf 1466531)) (node (lf 68723570745373) (lf 9297942731852075089960) (lf 68723570745373) (lf 68723570745373)) (node (lf 14832803997) (lf 118753631862864) (lf 14832803997) (lf 14832803997)) (node (lf 2056431) (lf 101160438923300) (lf 2056431) (lf 2056431)))))) (node (node (node (node (node (lf 155653) (lf 137455464202430) (lf 1062950674377408548) (lf 155653)) (node (lf 30239321546759) (lf 837764099630121004) (lf 909834882237677636) (lf 30239321546759)) (node (lf 139100906021037) (lf 8855274917277769089064) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103053717661) (lf 129755190755408) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 13624500363) (lf 3326257) (lf 828755793683021866) (lf 13624500363)) (node (lf 26941055131685) (lf 1080980469741125716) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973352517) (lf 7822284280641524072506) (lf 5973352517) (lf 5973352517)) (node (lf 1908841) (lf 8707664920497642422284) (lf 1908841) (lf 1908841))) (node (node (lf 12013756563) (lf 3162467) (lf 990899676335603760) (lf 12013756563)) (node (lf 35737416572945) (lf 7896071233846752313360) (lf 35737416572945) (lf 35737416572945)) (node (lf 102158438020456222074355730) (lf 1044916484390510612) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8855513644349823500462) (lf 828743699055116308) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85837127663781805736230924) (lf 1080953530431176720) (lf 9002857885863061717048) (lf 85837127663781805736230924)) (node (lf 9076653869361651925142) (lf 981902372551442456) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103366625961301253300994070) (lf 860290894866645042) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 15638143161) (lf 8560235087493820203028) (lf 15638143161) (lf 15638143161)))) (node (node (node (lf 1597579) (lf 3244301) (lf 1044942872669356068) (lf 1597579)) (node (lf 8486322024707295297670) (lf 954858789453594670) (lf 9003056050843736145988) (lf 8486322024707295297670)) (node (lf 1581247) (lf 7822203208151649861676) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 1099005865245966440) (lf 1925349) (lf 1925349))) (node (node (lf 86321394720901) (lf 3375425) (lf 846770193803214890) (lf 86321394720901)) (node (lf 33538124849165) (lf 954842291477086224) (lf 33538124849165) (lf 33538124849165)) (node (lf 99740291233317385788735498) (lf 7896161339924160348238) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 7969876222341210996748) (lf 7315742763) (lf 7315742763))) (node (node (lf 954848892909928580) (lf 3539313) (lf 134148203872304) (lf 954848892909928580)) (node (lf 837769598262853778) (lf 9298239956233342550032) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327403610195) (lf 12818448420) (lf 64327403610195) (lf 64327403610195)) (node (lf 1990771) (lf 7969795161945964691476) (lf 1990771) (lf 1990771))) (node (node (lf 8117414157133615939724) (lf 105564055535640) (lf 7969903268128231079992) (lf 8117414157133615939724)) (node (lf 12416639145) (lf 7600833263271384809500) (lf 12416639145) (lf 12416639145)) (node (lf 1108003719927611542) (lf 1044940129259290680) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980598971) (lf 846767993437601828) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13221601413) (lf 3490077) (lf 1098993765584617508) (lf 13221601413)) (node (lf 57728186064937) (lf 1135014320695902262) (lf 990907372917112912) (lf 57728186064937)) (node (lf 565315) (lf 7822347323339725979692) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 765688905285795852) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731956875) (lf 3342667) (lf 1062942977796210730) (lf 9731956875)) (node (lf 1433647) (lf 6715371526736136437776) (lf 1433647) (lf 1433647)) (node (lf 129757137682628) (lf 860280996711710732) (lf 129757137682628) (lf 129757137682628)) (node (lf 13429788193594314408036) (lf 8560280119092047478796) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3825410069) (lf 3473791) (lf 7231952437086679138354) (lf 3825410069)) (node (lf 4094107669) (lf 1134999473395925016) (lf 4094107669) (lf 4094107669)) (node (lf 64327672045589) (lf 91265841102886) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329415253) (lf 7305757411287486660628) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269911) (lf 837759151358033948) (lf 882808886426894396) (lf 1269911)) (node (lf 138001394393243) (lf 7822284264148849655836) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733439179) (lf 107758515519556) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852565098911132447113276) (lf 1062942977795899428) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 204817) (lf 3162411) (lf 1044926379994775590) (lf 204817)) (node (lf 90068884478223274941366282) (lf 981890282822516800) (lf 9003002018643323879512) (lf 90068884478223274941366282)) (node (lf 127008023109831) (lf 7822284274044454305838) (lf 127008023109831) (lf 127008023109831)) (node (lf 1099008067021611204) (lf 7305676342096147333132) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 82209907429036952849072140) (lf 3490135) (lf 990893079265738800) (lf 82209907429036952849072140)) (node (lf 26941189365801) (lf 9297933711458680799248) (lf 26941189365801) (lf 26941189365801)) (node (lf 113813011087502) (lf 1098983321835044876) (lf 113813011087502) (lf 113813011087502)) (node (lf 15906676909) (lf 990873288056274964) (lf 15906676909) (lf 15906676909))) (node (node (lf 12550627467) (lf 756694357259911184) (lf 7969885250431186681906) (lf 12550627467)) (node (lf 30239992635415) (lf 954863182198259736) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771141) (lf 1098983323848310826) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023639) (lf 9002893894868871446548) (lf 2023639) (lf 2023639))) (node (node (lf 1319069) (lf 878304193193394216) (lf 1044938474622943292) (lf 1319069)) (node (lf 68723570860077) (lf 7822194198753371848744) (lf 68723570860077) (lf 68723570860077)) (node (lf 1567320846287667228) (lf 1098987173548294214) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 1139544861982818492) (lf 882803388063301668) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 909830483788398628) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 954857689941966892) (lf 1062957271447371844) (lf 88858040197222780681601030)) (node (lf 139101174472861) (lf 7896071247040891846696) (lf 139101174472861) (lf 139101174472861)) (node (lf 778319) (lf 972892981051457618) (lf 778319) (lf 778319))) (node (node (lf 24740957921293) (lf 3359031) (lf 93463857463338) (lf 24740957921293)) (node (lf 33538124898341) (lf 1135024764781297750) (lf 33538124898341) (lf 33538124898341)) (node (lf 729157) (lf 8043735281518988918842) (lf 729157) (lf 729157)) (node (lf 16175145191) (lf 828739302619283468) (lf 16175145191) (lf 16175145191))) (node (node (lf 1220629) (lf 3211625) (lf 108857020432432) (lf 1220629)) (node (lf 91880723694654925561987088) (lf 7822347307946563190800) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 120410819158163) (lf 1098959680724262932) (lf 120410819158163) (lf 120410819158163)) (node (lf 70926084186161) (lf 81369229557780) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 121508719730843) (lf 89620666875928) (lf 7969876246530466807864) (lf 121508719730843)) (node (lf 4362543159) (lf 6420223628153316507676) (lf 4362543159) (lf 4362543159)) (node (lf 119311441748167) (lf 105015306485810) (lf 119311441748167) (lf 119311441748167)) (node (lf 135255501242552) (lf 8707836061681529323540) (lf 135255501242552) (lf 135255501242552)))) (node (node (node (lf 1089541) (lf 3408145) (lf 972886377069330468) (lf 1089541)) (node (lf 2751782949) (lf 837769597188259894) (lf 972886377069412422) (lf 2751782949)) (node (lf 1581121) (lf 7084369473998944649260) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 6272559594774731063308) (lf 1925351) (lf 1925351))) (node (node (lf 10537279629) (lf 3506497) (lf 9002857878166480322602) (lf 10537279629)) (node (lf 90673421238059478307651620) (lf 1134986279256260624) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698504331) (lf 8043744299713359953998) (lf 14698504331) (lf 14698504331)) (node (lf 15906726091) (lf 8117459182130410602508) (lf 15906726091) (lf 15906726091))) (node (node (lf 116558702747780) (lf 3449251) (lf 1098993765584617520) (lf 116558702747780)) (node (lf 8929061901273685835922) (lf 837755296490422296) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995624981) (lf 120959097602084) (lf 51132995624981) (lf 51132995624981)) (node (lf 7718199347) (lf 6936804515414115024916) (lf 7718199347) (lf 7718199347))) (node (node (lf 270351) (lf 116561319460888) (lf 1098979471933440056) (lf 270351)) (node (lf 33539064487979) (lf 8855211860285916020764) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973401625) (lf 909832140706365500) (lf 5973401625) (lf 5973401625)) (node (lf 16846250171) (lf 1044926379994693668) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 319495) (lf 3473695) (lf 1044956066809085988) (lf 319495)) (node (lf 128105521160359) (lf 954865386523361338) (lf 1044953867785797712) (lf 128105521160359)) (node (lf 1614019) (lf 8043735273822407524396) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 846753699786424332) (lf 7852630117) (lf 7852630117))) (node (node (lf 11745222795) (lf 3457359) (lf 8707908131370195288106) (lf 11745222795)) (node (lf 61026049810471) (lf 7822176171160722800656) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970471896088716) (lf 860290892316508172) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13429788191944845590572) (lf 9003074034455920082956) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 84628054252200188107210772) (lf 10939293720) (lf 8117396152626348228658) (lf 84628054252200188107210772)) (node (lf 7852204053) (lf 864785690750451736) (lf 7852204053) (lf 7852204053)) (node (lf 121510599237843) (lf 105014769352746) (lf 121510599237843) (lf 121510599237843)) (node (lf 16443662549) (lf 7969840197942238478356) (lf 16443662549) (lf 16443662549))) (node (node (lf 1564823) (lf 954852741669879836) (lf 8707746011679214305340) (lf 1564823)) (node (lf 9224227824150620029082) (lf 7896134290838605381660) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1126020867820241098) (lf 1044942878508122180) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139105067245757) (lf 103358119936036) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1138699) (lf 3375405) (lf 6936804525309719674918) (lf 1138699)) (node (lf 129204361732267) (lf 1135012670153392192) (lf 9003074085033454960744) (lf 129204361732267)) (node (lf 1035945575395639430) (lf 7822347324439237607470) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798631) (lf 8707628891700623392780) (lf 7986798631) (lf 7986798631))) (node (node (lf 87970662170764) (lf 3359067) (lf 882808885621522480) (lf 87970662170764)) (node (lf 35737416622121) (lf 7822203192758487072784) (lf 35737416622121) (lf 35737416622121)) (node (lf 7583965263) (lf 105013292957716) (lf 7583965263) (lf 7583965263)) (node (lf 7584211023) (lf 747678905225494548) (lf 7584211023) (lf 7584211023))) (node (node (lf 1286173) (lf 783715955024183312) (lf 1044932977064804402) (lf 1286173)) (node (lf 93694038668630720082395158) (lf 954865381221548056) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 105015977410608) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 8560181044298291658772) (lf 16577781975) (lf 16577781975))) (node (node (lf 1335331) (lf 954855490918711336) (lf 8560262131081817030716) (lf 1335331)) (node (lf 8389140541) (lf 9297933724652820332584) (lf 8389140541) (lf 8389140541)) (node (lf 14832853149) (lf 990902981514461258) (lf 14832853149) (lf 14832853149)) (node (lf 1056863) (lf 990889780730806308) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1335429) (lf 3252619) (lf 990895278289027108) (lf 1335429)) (node (lf 127005338443943) (lf 1080958479508570156) (lf 8560235113882099269700) (lf 127005338443943)) (node (lf 1135012671898730652) (lf 8855364989270316662824) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1802400) (lf 1062968272133914712) (lf 1802400) (lf 1802400))) (node (node (lf 9887652997286160605194) (lf 3522871) (lf 1098971775351783466) (lf 9887652997286160605194)) (node (lf 59927477723179) (lf 702640708586242064) (lf 59927477723179) (lf 59927477723179)) (node (lf 860241) (lf 8043708263219759530048) (lf 860241) (lf 860241)) (node (lf 132506789388457) (lf 9002839847275296391180) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1946329107) (lf 3260781) (lf 1062958370958917680) (lf 1946329107)) (node (lf 1466419) (lf 9298086833846011674640) (lf 1466419) (lf 1466419)) (node (lf 8929206034056162730178) (lf 105015306240036) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 111225898279995991998988336) (lf 1044916484390125588) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 121508719763613) (lf 94568939094040) (lf 9002893914660080746552) (lf 121508719763613)) (node (lf 35737953558553) (lf 7822176177757792567324) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441649815) (lf 1044940128856637490) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615723) (lf 9003001981259928535060) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 565253) (lf 3375385) (lf 111056043720740) (lf 565253)) (node (lf 57727649128487) (lf 927841589735833654) (lf 8560235114981610897478) (lf 57727649128487)) (node (lf 96718788228421268288176160) (lf 7822257251347178405932) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990891) (lf 6936642381429482881036) (lf 1990891) (lf 1990891))) (node (node (lf 11610988677) (lf 3227973) (lf 8560172049193664806954) (lf 11610988677)) (node (lf 130304812884139) (lf 6862891436130552741904) (lf 130304812884139) (lf 130304812884139)) (node (lf 13624713357) (lf 8043744303011894837332) (lf 13624713357) (lf 13624713357)) (node (lf 16846250187) (lf 990868890010124300) (lf 16846250187) (lf 16846250187))) (node (node (lf 5838675991) (lf 3391869) (lf 1098997064119550000) (lf 5838675991)) (node (lf 7852204083) (lf 1134992876326060056) (lf 7852204083) (lf 7852204083)) (node (lf 51133264076869) (lf 134153237332004) (lf 51133264076869) (lf 51133264076869)) (node (lf 16443662515) (lf 828743700665794580) (lf 16443662515) (lf 16443662515))) (node (node (lf 778267) (lf 131954482479128) (lf 8560262128882793775160) (lf 778267)) (node (lf 94905178124558541550665770) (lf 8855220867485170778140) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384981) (lf 1044940129527726140) (lf 14564384981) (lf 14564384981)) (node (lf 68727732019261) (lf 828755793682972708) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 13355835527) (lf 3195173) (lf 1099008059235991588) (lf 13355835527)) (node (lf 127555698237606) (lf 1080966176089964602) (lf 1098999263142838352) (lf 127555698237606)) (node (lf 1613893) (lf 8855419034664868462636) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 972854491231846412) (lf 7852564517) (lf 7852564517))) (node (node (lf 13892968591) (lf 3162451) (lf 97861903990832) (lf 13892968591)) (node (lf 96218744414351) (lf 6420241635954756255760) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465414) (lf 909832137485139980) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484331) (lf 801722100888141844) (lf 16980484331) (lf 16980484331))) (node (node (lf 6107144219) (lf 117658683621443) (lf 7969840214434912895026) (lf 6107144219)) (node (lf 7852040213) (lf 1080958476085461016) (lf 7852040213) (lf 7852040213)) (node (lf 134705007206611) (lf 891817740988891178) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443547861) (lf 9002857866071852417044) (lf 16443547861) (lf 16443547861))) (node (node (lf 2214830105) (lf 1080953531236483100) (lf 7969885255928744820796) (lf 2214830105)) (node (lf 4362575931) (lf 9298113862040845713436) (lf 4362575931) (lf 4362575931)) (node (lf 1126020317460381850) (lf 1098986074036666436) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 139104664527069) (lf 5369102372) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 5033271307) (lf 3359023) (lf 8560118003799113007142) (lf 5033271307)) (node (lf 129205167055019) (lf 981897979403911246) (lf 129205167055019) (lf 129205167055019)) (node (lf 7047012421) (lf 8855392014166615818286) (lf 7047012421) (lf 7047012421)) (node (lf 15638257863) (lf 846753699786522636) (lf 15638257863) (lf 15638257863))) (node (node (lf 5570207763) (lf 3539291) (lf 990895278289027120) (lf 5570207763)) (node (lf 62126769446959) (lf 9297942718657935556624) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513271052884099088) (lf 882810540257738772) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16175194343) (lf 9002758786880050085908) (lf 16175194343) (lf 16175194343))) (node (node (lf 51129237020685) (lf 864780748316999696) (lf 9003001997752602951730) (lf 51129237020685)) (node (lf 101717107957927) (lf 1080969471201902616) (lf 101717107957927) (lf 101717107957927)) (node (lf 8117540287063797563540) (lf 111063492804656) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896665) (lf 945837291111841812) (lf 16577896665) (lf 16577896665))) (node (node (lf 417827) (lf 981891932425502760) (lf 9003002003250161090620) (lf 417827)) (node (lf 4094009373) (lf 7600842277067709333544) (lf 4094009373) (lf 4094009373)) (node (lf 139103053766813) (lf 115461539381328) (lf 139103053766813) (lf 139103053766813)) (node (lf 974959) (lf 846777889042399268) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 891820483057057828) (lf 1335431)) (node (lf 6715398561535624495238) (lf 837765199141748782) (lf 8707836088069808390212) (lf 6715398561535624495238)) (node (lf 532543) (lf 6715398563727063498796) (lf 532543) (lf 532543)) (node (lf 876647) (lf 1044956066809110620) (lf 876647) (lf 876647))) (node (node (lf 95117487743115) (lf 3473723) (lf 828755795293700138) (lf 95117487743115)) (node (lf 59926672416805) (lf 819734300642705424) (lf 59926672416805) (lf 59926672416805)) (node (lf 12175328519692063694914) (lf 9298113881832055013440) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1925227) (lf 846753701128798220) (lf 1925227) (lf 1925227))) (node (node (lf 5704491029) (lf 3375473) (lf 118753162035248) (lf 5704491029)) (node (lf 92487031319406406267060242) (lf 8043744265628499492880) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8929206034056095482002) (lf 107764957872164) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 132507124990184) (lf 6936777493816350752788) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 121508719730829) (lf 100066497314840) (lf 7969885253729721565240) (lf 121508719730829)) (node (lf 3825541145) (lf 6420241642551826022428) (lf 3825541145) (lf 3825541145)) (node (lf 1108004270019068102) (lf 882806688410271800) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8255135803) (lf 765703198936973348) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 2483200005) (lf 3522841) (lf 127550328799268) (lf 2483200005)) (node (lf 57727649128485) (lf 963877534855512118) (lf 8707908146763358076998) (lf 57727649128485)) (node (lf 869299194305118368) (lf 7822284272944942678060) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990819) (lf 8117234002149041668108) (lf 1990819) (lf 1990819))) (node (node (lf 3154255887) (lf 3162443) (lf 909820588586516522) (lf 3154255887)) (node (lf 129754989961386) (lf 8855139796094808195088) (lf 129754989961386) (lf 129754989961386)) (node (lf 15906611397) (lf 9298140915524447191126) (lf 15906611397) (lf 15906611397)) (node (lf 1941613) (lf 8117513225325939146764) (lf 1941613) (lf 1941613))) (node (node (lf 12282159239) (lf 3539325) (lf 1062977062656868400) (lf 12282159239)) (node (lf 3422855189) (lf 864783491727163416) (lf 3422855189) (lf 3422855189)) (node (lf 48933972254741) (lf 860288695038050342) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315699) (lf 8560117993903508357140) (lf 16846315699) (lf 16846315699))) (node (node (lf 1319067) (lf 878294296783290396) (lf 8707908139066776682552) (lf 1319067)) (node (lf 103916399648923) (lf 7084387479601361141788) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398278219) (lf 891820491177246788) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 93463857414180) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 891803995751956615) (lf 3326245) (lf 846767993437683750) (lf 891803995751956615)) (node (lf 32438747504683) (lf 927848738507571264) (lf 8117540285406610391122) (lf 32438747504683)) (node (lf 15369543813) (lf 8855256906177794457646) (lf 15369543813) (lf 15369543813)) (node (lf 15638241477) (lf 6936723446222775697420) (lf 15638241477) (lf 15638241477))) (node (node (lf 3288473613) (lf 3424597) (lf 882806686598234160) (lf 3288473613)) (node (lf 855780147877691534) (lf 7822194185559232315408) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 131405532717255) (lf 972882532268441612) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980517101) (lf 891794094777729044) (lf 16980517101) (lf 16980517101))) (node (node (lf 12550643867) (lf 79169333690384) (lf 882803388868755506) (lf 12550643867)) (node (lf 31339772796967) (lf 954858784151683096) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470319253) (lf 990896932791222314) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986667575) (lf 7969876226739257507860) (lf 7986667575) (lf 7986667575))) (node (node (lf 4362346521) (lf 878296496611885096) (lf 8560199080687033729084) (lf 4362346521)) (node (lf 4094124077) (lf 6715389554328785485864) (lf 4094124077) (lf 4094124077)) (node (lf 68725718605853) (lf 108858027147334) (lf 68725718605853) (lf 68725718605853)) (node (lf 1139548161054703836) (lf 129749620228132) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 11476770955) (lf 3506479) (lf 7969876236634862157862) (lf 11476770955)) (node (lf 8633859947400709554314) (lf 963886879429279828) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 663623) (lf 7822284278442500816950) (lf 663623) (lf 663623)) (node (lf 16577781959) (lf 1044912086343614476) (lf 16577781959) (lf 16577781959))) (node (node (lf 12013707411) (lf 3277149) (lf 891820483057057840) (lf 12013707411)) (node (lf 62125695672361) (lf 7084387473004291375120) (lf 62125695672361) (lf 62125695672361)) (node (lf 102158438020456222141603906) (lf 945860935041040404) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040943791) (lf 7305676346494193844244) (lf 16040943791) (lf 16040943791))) (node (node (lf 85837127537679366701088780) (lf 954870333050617872) (lf 846777890384609336) (lf 85837127537679366701088780)) (node (lf 100617327796375) (lf 981897974504865816) (lf 100617327796375) (lf 100617327796375)) (node (lf 9003002018649834291348) (lf 127556167467056) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577667257) (lf 1062930883168305172) (lf 16577667257) (lf 16577667257))) (node (node (lf 3020234789) (lf 1135014319756378152) (lf 7969885260326791331908) (lf 3020234789)) (node (lf 106115557187757) (lf 7084369471799921393704) (lf 106115557187757) (lf 106115557187757)) (node (lf 2072797) (lf 120959097602128) (lf 2072797) (lf 2072797)) (node (lf 2056383) (lf 945857082320945188) (lf 2056383) (lf 2056383)))))) (node (node (node (node (node (lf 286725) (lf 8658067569) (lf 1098979471933243428) (lf 286725)) (node (lf 56628540153895) (lf 864785697394393132) (lf 972885277557784644) (lf 56628540153895)) (node (lf 139100906021021) (lf 9297996775047603634216) (lf 139100906021021) (lf 139100906021021)) (node (lf 16980353181) (lf 129749620613200) (lf 16980353181) (lf 16980353181))) (node (node (lf 1155085) (lf 3162419) (lf 846770192460939306) (lf 1155085)) (node (lf 33538393350187) (lf 1135023665269669972) (lf 33538393350187) (lf 33538393350187)) (node (lf 7047094341) (lf 8855301948771138011194) (lf 7047094341) (lf 7047094341)) (node (lf 7584161893) (lf 9002812825677532119052) (lf 7584161893) (lf 7584161893))) (node (node (lf 14161240211) (lf 3260771) (lf 1044942872669356080) (lf 14161240211)) (node (lf 62126769446953) (lf 8043645186436697161744) (lf 62126769446953) (lf 62126769446953)) (node (lf 120410953392339) (lf 1062954525352886292) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974385) (lf 846758097833033748) (lf 1974385) (lf 1974385))) (node (node (lf 86322065875085) (lf 1080971122617221136) (lf 7305793459875714990136) (lf 86322065875085)) (node (lf 9076653869361651826838) (lf 1080983764853276696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 882810542271004722) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135256306680024) (lf 9002956945263654748180) (lf 135256306680024) (lf 135256306680024)))) (node (node (node (lf 1335443) (lf 3293453) (lf 1062957271447273508) (lf 1335443)) (node (lf 1384489) (lf 981880387217866798) (lf 9003074065242245660740) (lf 1384489)) (node (lf 1564859) (lf 7895990184446622285868) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 1099005860212703327) (lf 1990885) (lf 1990885))) (node (node (lf 95117487743109) (lf 3408193) (lf 8117414162626811232298) (lf 95117487743109)) (node (lf 59927477723173) (lf 963849490866044944) (lf 59927477723173) (lf 59927477723173)) (node (lf 14698537163) (lf 8043735292514105196622) (lf 14698537163) (lf 14698537163)) (node (lf 7181262891) (lf 8560172032700990390284) (lf 7181262891) (lf 7181262891))) (node (node (lf 116558702747794) (lf 3277173) (lf 972892974139195440) (lf 116558702747794)) (node (lf 1089973376620322978) (lf 756690501989793816) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 48933972369429) (lf 6375997476) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852679251) (lf 8560090972305744085012) (lf 7852679251) (lf 7852679251))) (node (node (lf 8117414155484147122316) (lf 107215269134360) (lf 972878680488017976) (lf 8117414155484147122316)) (node (lf 12953526441) (lf 7822194192156302082076) (lf 12953526441) (lf 12953526441)) (node (lf 1777753) (lf 1098979471933562936) (lf 1777753) (lf 1777753)) (node (lf 16846315739) (lf 882796790993436708) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 1044953867785797668) (lf 13221666949)) (node (lf 7046832169) (lf 864793393975787578) (lf 1044950569250865232) (lf 7046832169)) (node (lf 581699) (lf 8043708252224643252268) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 76969035464716) (lf 7852597349) (lf 7852597349))) (node (node (lf 9731956871) (lf 3359055) (lf 1098971775352045610) (lf 9731956871)) (node (lf 26941189349415) (lf 6862945479326081286160) (lf 26941189349415) (lf 26941189349415)) (node (lf 120959836651660) (lf 105012756086796) (lf 120959836651660) (lf 120959836651660)) (node (lf 110016824881924623630630956) (lf 8707854071681992327180) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5972893717) (lf 3506559) (lf 7305739413381651562546) (lf 5972893717)) (node (lf 7852236857) (lf 783720896249823256) (lf 7852236857) (lf 7852236857)) (node (lf 64327135043605) (lf 1044940128051331110) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 7453331363877431509012) (lf 8389566549) (lf 8389566549))) (node (node (lf 1269903) (lf 864780749122306076) (lf 7748515319844572790844) (lf 1269903)) (node (lf 138001260109995) (lf 8855301932278463594524) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733439131) (lf 945863686705791044) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792886373586534460) (lf 1098971775351734308) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 335889) (lf 3195179) (lf 1098969576328527910) (lf 335889)) (node (lf 90068884532266470469812234) (lf 981891934036115520) (lf 8707908156658962727000) (lf 90068884532266470469812234)) (node (lf 1035945575865442498) (lf 7896071250339426730030) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274567) (lf 765688907835981836) (lf 7047274567) (lf 7047274567))) (node (node (lf 87970662170764) (lf 3539287) (lf 1044936275599491120) (lf 87970662170764)) (node (lf 35737416622125) (lf 6715398548333900709904) (lf 35737416622125) (lf 35737416622125)) (node (lf 130855776895118) (lf 105013292859412) (lf 130855776895118) (lf 130855776895118)) (node (lf 16980484269) (lf 1044916484390027284) (lf 16980484269) (lf 16980484269))) (node (node (lf 14698111115) (lf 878294295977984016) (lf 8560181060790966075442) (lf 14698111115)) (node (lf 65424633258023) (lf 1080963973643681816) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311307415701) (lf 105015306240048) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023607) (lf 7748524305053594992660) (lf 2023607) (lf 2023607))) (node (node (lf 12953329809) (lf 864783498371137576) (lf 1062952873400860732) (lf 12953329809)) (node (lf 68723570860061) (lf 7895981175048344272936) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832853205) (lf 111063492853834) (lf 14832853205) (lf 14832853205)) (node (lf 1056891) (lf 891810587452260388) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 103359462211620) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 963864889196724268) (lf 1098986069003206724) (lf 88859811084653856798556166)) (node (lf 139100905906333) (lf 8855301938875533361192) (lf 139100905906333) (lf 139100905906333)) (node (lf 14832836769) (lf 1044950569250971730) (lf 14832836769) (lf 14832836769))) (node (node (lf 24740957888517) (lf 3424567) (lf 972870983906361386) (lf 24740957888517)) (node (lf 24741897609229) (lf 1080983768276009050) (lf 24741897609229) (lf 24741897609229)) (node (lf 860229) (lf 8855392020763685584954) (lf 860229) (lf 860229)) (node (lf 132506789404841) (lf 7969822179145682452492) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 15944596496403) (lf 3342697) (lf 972886377069330480) (lf 15944596496403)) (node (lf 91882494649641645491191848) (lf 7896134284241535614992) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 133605361377491) (lf 105014500835364) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129722499121) (lf 945837291111579668) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 88521223348365) (lf 107212852920344) (lf 8117450199120411656248) (lf 88521223348365)) (node (lf 3825655849) (lf 6862945485923151052828) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415315) (lf 97862910869554) (lf 135804250415315) (lf 135804250415315)) (node (lf 134155989614776) (lf 9002983966861419020308) (lf 134155989614776) (lf 134155989614776)))) (node (node (node (lf 106501) (lf 3457297) (lf 1044943972181000228) (lf 106501)) (node (lf 57727112241189) (lf 878304194132918326) (lf 1044943972181082182) (lf 57727112241189)) (node (lf 96716463925156082222497824) (lf 7896026213243641315372) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1990887) (lf 666609713886167052) (lf 1990887) (lf 1990887))) (node (node (lf 11611021453) (lf 3522881) (lf 7305793452179133595690) (lf 11611021453)) (node (lf 90673421238059478307651596) (lf 6198808649475800924176) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8634058124478159274122) (lf 9298122896727891165262) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 8560181039900245147660) (lf 15906726059) (lf 15906726059))) (node (node (lf 1237015) (lf 3187075) (lf 990910671452045360) (lf 1237015)) (node (lf 4094107699) (lf 864776894657298456) (lf 4094107699) (lf 4094107699)) (node (lf 64327135158341) (lf 127556167467044) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 7231952420594004721684) (lf 16577896691) (lf 16577896691))) (node (node (lf 778273) (lf 117658683621400) (lf 7969939296925250109496) (lf 778273)) (node (lf 32439015923739) (lf 9297933718055750565916) (lf 32439015923739) (lf 32439015923739)) (node (lf 5973385241) (lf 105015977574460) (lf 5973385241) (lf 5973385241)) (node (lf 16846119099) (lf 1062940778772611108) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 581639) (lf 3490079) (lf 1098999263142838308) (lf 581639)) (node (lf 12349415590) (lf 963872585778118714) (lf 1062968266563715152) (lf 12349415590)) (node (lf 1630403) (lf 8855392013067104190508) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 882782497342259212) (lf 7315693637) (lf 7315693637))) (node (node (lf 13892706443) (lf 3490127) (lf 9003074050948594499626) (lf 13892706443)) (node (lf 91277957943850287122169870) (lf 7895963147455695224848) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 129757137633420) (lf 882810539720867852) (lf 129757137633420) (lf 129757137633420)) (node (lf 13429788193594314358828) (lf 747678904554389524) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1269787) (lf 94568939282476) (lf 8560118010396182773810) (lf 1269787)) (node (lf 4093943829) (lf 927836086473162776) (lf 4093943829) (lf 4093943829)) (node (lf 119311307530437) (lf 860285396771553322) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664576213) (lf 8117414150532183326740) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1564815) (lf 963859940924637212) (lf 9002893916859104002108) (lf 1564815)) (node (lf 9224227824150619963546) (lf 8043708243428550230044) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 990912328639266970) (lf 1044942872669577284) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 139105067180253) (lf 107756703318052) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1006739467) (lf 3391789) (lf 7305739406784581795878) (lf 1006739467)) (node (lf 102815948431499) (lf 1135014321366990912) (lf 102815948431499) (lf 102815948431499)) (node (lf 8486466157489704943750) (lf 8855364992568851546158) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6912794663) (lf 9002776796880513089548) (lf 6912794663) (lf 6912794663))) (node (node (lf 10738606222) (lf 3391835) (lf 891816085010481200) (lf 10738606222)) (node (lf 26941189333009) (lf 7895990169053459496976) (lf 26941189333009) (lf 26941189333009)) (node (lf 5436465169) (lf 860285395295158292) (lf 5436465169) (lf 5436465169)) (node (lf 7584210991) (lf 6567788569145960087572) (lf 7584210991) (lf 7584210991))) (node (node (lf 51129237069837) (lf 819744752043212816) (lf 1098976173398556722) (lf 51129237069837)) (node (lf 93696104730989123407855654) (lf 1080966172666970136) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134705007206549) (lf 103360468844592) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781943) (lf 9002902902068126203924) (lf 16577781943) (lf 16577781943))) (node (node (lf 303139) (lf 954870334661230632) (lf 8707836083671761879100) (lf 303139)) (node (lf 35738221912093) (lf 6715398561528040243240) (lf 35738221912093) (lf 35738221912093)) (node (lf 121510733455517) (lf 1044946177043005514) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007735) (lf 1044932977064558628) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1044938474622779428) (lf 1597573)) (node (lf 100616656707719) (lf 1080958476085649452) (lf 9002956971651933814852) (lf 100616656707719)) (node (lf 9298023808194401632412) (lf 8855392010868080934952) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1769632) (lf 1098997069152944216) (lf 1769632) (lf 1769632))) (node (node (lf 9887652997285959254020) (lf 3359035) (lf 6936777505910978658346) (lf 9887652997285959254020)) (node (lf 59926403964941) (lf 756683904919994384) (lf 59926403964941) (lf 59926403964941)) (node (lf 860249) (lf 8855365002464456196160) (lf 860249) (lf 860249)) (node (lf 15638241449) (lf 7231970430594467725324) (lf 15638241449) (lf 15638241449))) (node (node (lf 1946361877) (lf 3309933) (lf 1098987168514752560) (lf 1946361877)) (node (lf 3959873587) (lf 8043735258429244735504) (lf 3959873587) (lf 3959873587)) (node (lf 8043744303020015894674) (lf 101159298072612) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111225898279995991730552880) (lf 1062930883168043028) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 103914386137229) (lf 107213926793240) (lf 7453376419664914595896) (lf 103914386137229)) (node (lf 31339772715033) (lf 7895963154052764991516) (lf 31339772715033) (lf 31339772715033)) (node (lf 118211661586583) (lf 1062954527366152242) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 8707908119275567382548) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1409392645) (lf 3408153) (lf 115454224498724) (lf 1409392645)) (node (lf 3825541159) (lf 927848737836482614) (lf 8560262136579375169606) (lf 3825541159)) (node (lf 96718788228421268019740704) (lf 8855274919476792344620) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1925315) (lf 7231790286609372577804) (lf 1925315) (lf 1925315))) (node (node (lf 11611119757) (lf 3260741) (lf 8707746001783609655338) (lf 11611119757)) (node (lf 130303739125901) (lf 7084252365015470014480) (lf 130303739125901) (lf 130303739125901)) (node (lf 15906611403) (lf 8855419056655101018196) (lf 15906611403) (lf 15906611403)) (node (lf 16846250155) (lf 1044912086343876620) (lf 16846250155) (lf 16846250155))) (node (node (lf 5838921751) (lf 3416479) (lf 1044956066809086000) (lf 5838921751)) (node (lf 4094058533) (lf 774711497837576216) (lf 4094058533) (lf 4094058533)) (node (lf 64327672078421) (lf 134148203995172) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880275) (lf 7748461254658811691028) (lf 16577880275) (lf 16577880275))) (node (node (lf 188431) (lf 138549404860440) (lf 8707836081472738623544) (lf 188431)) (node (lf 94905178124558541550665754) (lf 9297942725255005323292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777879) (lf 1044938474623066172) (lf 1777879) (lf 1777879)) (node (lf 68727329366109) (lf 846770192460890148) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 11208417415) (lf 3227941) (lf 6936741474914936373286) (lf 11208417415)) (node (lf 127555698237606) (lf 1135009371618508858) (lf 1062977062656868432) (lf 127555698237606)) (node (lf 6778691653) (lf 9298239971626505338924) (lf 6778691653) (lf 6778691653)) (node (lf 6778560549) (lf 1044912086343516172) (lf 6778560549) (lf 6778560549))) (node (node (lf 7600842263877932630150) (lf 3227987) (lf 1044932977064558640) (lf 7600842263877932630150)) (node (lf 131403384971431) (lf 6715389541134645952528) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929465358) (lf 105012756348940) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726061) (lf 828743699055018004) (lf 15906726061) (lf 15906726061))) (node (node (lf 6107389979) (lf 119857706909763) (lf 8117414167024857743410) (lf 6107389979)) (node (lf 11363716799950966112276) (lf 1135001672419213336) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 121510330785941) (lf 105014769614890) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664461525) (lf 7305793440084505690132) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2214830097) (lf 1134996726765027356) (lf 8560181066288524214332) (lf 2214830097)) (node (lf 35738222026797) (lf 8043744272225569259548) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810525) (lf 1098986069003329604) (lf 1810525) (lf 1810525)) (node (lf 139104664527037) (lf 118753161773092) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 5033517067) (lf 3408175) (lf 8707709970787567370278) (lf 5033517067)) (node (lf 129205167022219) (lf 1080977171206242382) (lf 129205167022219) (lf 129205167022219)) (node (lf 581701) (lf 9298113871936450363438) (lf 581701) (lf 581701)) (node (lf 15638257831) (lf 76971183046668) (lf 15638257831) (lf 15638257831))) (node (node (lf 5570453523) (lf 3178845) (lf 1044938474622779440) (lf 5570453523)) (node (lf 62125695688721) (lf 7084369458605781860368) (lf 62125695688721) (lf 62125695688721)) (node (lf 1728595) (lf 882786897200971796) (lf 1728595) (lf 1728595)) (node (lf 16175194319) (lf 765693303735009300) (lf 16175194319) (lf 16175194319))) (node (node (lf 51131384569877) (lf 878307490117713936) (lf 9003056040948131495986) (lf 51131384569877)) (node (lf 135802102669491) (lf 1135012667535654936) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 12818448432) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896633) (lf 972858889278717972) (lf 16577896633) (lf 16577896633))) (node (node (lf 1368227) (lf 1080956280485314600) (lf 8707908141265799938108) (lf 1368227)) (node (lf 8389107757) (lf 7822203205952626606120) (lf 8389107757) (lf 8389107757)) (node (lf 1810645) (lf 115455096930384) (lf 1810645) (lf 1810645)) (node (lf 115457138689183988937637950) (lf 882806686598234148) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 1597575) (lf 3293449) (lf 107757508788260) (lf 1597575)) (node (lf 8486322024707362447522) (lf 864786796906020910) (lf 9002983993249698086980) (lf 8486322024707362447522)) (node (lf 516155) (lf 6862972516317008347180) (lf 516155) (lf 516155)) (node (lf 942187) (lf 1062970471157170268) (lf 942187) (lf 942187))) (node (node (lf 9731940491) (lf 3506491) (lf 7969822195638356869162) (lf 9731940491)) (node (lf 33538393350157) (lf 837748699420622864) (lf 33538393350157) (lf 33538393350157)) (node (lf 12175256455500754599946) (lf 8043744292016778559552) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449976939) (lf 8560136003903971360780) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525670547) (lf 3408241) (lf 120952453726256) (lf 117108525670547)) (node (lf 102816619585683) (lf 8855401004873196158992) (lf 102816619585683) (lf 102816619585683)) (node (lf 1744981) (lf 107758515421220) (lf 1744981) (lf 1744981)) (node (lf 16175186156) (lf 7231925398996240449556) (lf 16175186156) (lf 16175186156))) (node (node (lf 6936696433977169445004) (lf 107214597963800) (lf 8560181064089500958776) (lf 6936696433977169445004)) (node (lf 35737953443865) (lf 6715389547731715719196) (lf 35737953443865) (lf 35737953443865)) (node (lf 972895731106496662) (lf 105015709139000) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16980599027) (lf 91262686642212) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4630683653) (lf 3375389) (lf 129749620490276) (lf 4630683653)) (node (lf 3825541157) (lf 981884785264377910) (lf 9003056051943247773766) (lf 3825541157)) (node (lf 106115624304800) (lf 7896071249239915102252) (lf 106115624304800) (lf 106115624304800)) (node (lf 1597603) (lf 8559955859918876213260) (lf 1597603) (lf 1597603))) (node (node (lf 5301739535) (lf 3244363) (lf 972870983906623530) (lf 5301739535)) (node (lf 129753983303820) (lf 9297861653864642740240) (lf 129753983303820) (lf 129753983303820)) (node (lf 14832672909) (lf 860268902083624972) (lf 14832672909) (lf 14832672909)) (node (lf 68727060930667) (lf 9002956940865608237068) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 14429642887) (lf 3359103) (lf 1099005860212703280) (lf 14429642887)) (node (lf 7852154917) (lf 927833887449874456) (lf 7852154917) (lf 7852154917)) (node (lf 64327403610133) (lf 860290894061338662) (lf 64327403610133) (lf 64327403610133)) (node (lf 16309182643) (lf 8707691946493453205524) (lf 16309182643) (lf 16309182643))) (node (node (lf 1319063) (lf 774708756574732316) (lf 9003056044246666379320) (lf 1319063)) (node (lf 138001394393267) (lf 7822257242551085383708) (lf 138001394393267) (lf 138001394393267)) (node (lf 104576584825608357357961290) (lf 891820484734795844) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658419772) (lf 945849385739436068) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 204807) (lf 3162407) (lf 882796790993518630) (lf 204807)) (node (lf 58827831894059) (lf 954870336271843392) (lf 9002984000946279481426) (lf 58827831894059)) (node (lf 1026937276495052932) (lf 7084387489496965791790) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443613413) (lf 765688905688498188) (lf 16443613413) (lf 16443613413))) (node (node (lf 5435957261) (lf 3359063) (lf 891813885987192880) (lf 5435957261)) (node (lf 1071961176664260774) (lf 7895981161854204739600) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131405532717199) (lf 990896930777956364) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091565) (lf 81369229459476) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14698127515) (lf 107212047581200) (lf 7969876243231931924530) (lf 14698127515)) (node (lf 31339772796951) (lf 1080959575597105176) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510599237829) (lf 1044940128319766570) (lf 121510599237829) (lf 121510599237829)) (node (lf 13798700558169410289718) (lf 8117450179329202356244) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 4362346513) (lf 783718705078321192) (lf 8707773033276978577468) (lf 4362346513)) (node (lf 4094124061) (lf 6862963506918730334248) (lf 4094124061) (lf 4094124061)) (node (lf 68725718556701) (lf 972886383981690950) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139548161054703804) (lf 134148203610148) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 13624254603) (lf 3522863) (lf 7969885243834116915238) (lf 13624254603)) (node (lf 8633913990596238000266) (lf 963886881576763476) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7047159879) (lf 8855301946572114755638) (lf 7047159879) (lf 7047159879)) (node (lf 16577781927) (lf 1062926485121531916) (lf 16577781927) (lf 16577781927))) (node (node (lf 14161191059) (lf 3342685) (lf 107757508788272) (lf 14161191059)) (node (lf 35737416605713) (lf 7822257235954015617040) (lf 35737416605713) (lf 35737416605713)) (node (lf 102157552558725185994768402) (lf 972882532805312532) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911055) (lf 8707628896098669903892) (lf 16040911055) (lf 16040911055))) (node (node (lf 85837127663781805736280084) (lf 963859940119330832) (lf 7969840217733447778360) (lf 85837127663781805736280084)) (node (lf 135801968418983) (lf 981901273039798296) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 129755190755376) (lf 1761367) (lf 1761367)) (node (lf 16443580633) (lf 1098959680724140052) (lf 16443580633) (lf 16443580633))) (node (node (lf 88255274378863047984037892) (lf 783720904101576748) (lf 8560181070686570725444) (lf 88255274378863047984037892)) (node (lf 106115557187741) (lf 8855256902879259574312) (lf 106115557187741) (lf 106115557187741)) (node (lf 1810589) (lf 120952655151184) (lf 1810589) (lf 1810589)) (node (lf 2023663) (lf 972878680487821348) (lf 2023663) (lf 2023663)))))) (node (node (node (node (node (lf 90119) (lf 8658067521) (lf 882808885621522468) (lf 90119)) (node (lf 56628540203047) (lf 878307491996762156) (lf 990899676335702084) (lf 56628540203047)) (node (lf 106115557073053) (lf 7600923341861002149928) (lf 106115557073053) (lf 106115557073053)) (node (lf 778331) (lf 134153237332048) (lf 778331) (lf 778331))) (node (node (lf 15944059559947) (lf 3391797) (lf 882798990016774186) (lf 15944059559947)) (node (lf 26941055131661) (lf 981902377450422358) (lf 26941055131661) (lf 26941055131661)) (node (lf 663621) (lf 9298023806540972556346) (lf 663621) (lf 663621)) (node (lf 7584161833) (lf 6936804511016068513804) (lf 7584161833) (lf 7584161833))) (node (node (lf 14161436819) (lf 3309923) (lf 1062957271447273520) (lf 14161436819)) (node (lf 62125695639569) (lf 8855301925681393827856) (lf 62125695639569) (lf 62125695639569)) (node (lf 133605092925651) (lf 1098959680724000788) (lf 133605092925651) (lf 133605092925651)) (node (lf 62129722695761) (lf 882786895388868628) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 103914386186389) (lf 1134996725959720976) (lf 882806687403638840) (lf 103914386186389)) (node (lf 9076653868811560468630) (lf 1135039055815114776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215052822) (lf 882803389875388466) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 135256306679992) (lf 8117540251321749930004) (lf 135256306679992) (lf 135256306679992)))) (node (node (node (lf 1597587) (lf 3326221) (lf 1098986069003108388) (lf 1597587)) (node (lf 26940786663461) (lf 1080959579020197934) (lf 7748542346939895201862) (lf 26940786663461)) (node (lf 1564855) (lf 8855220876281263800364) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 666609713080860684) (lf 1876163) (lf 1876163))) (node (node (lf 9731940485) (lf 3440961) (lf 8560136020396645777450) (lf 9731940485)) (node (lf 59926403915789) (lf 981863889643962384) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772278987) (lf 8855392031758801862734) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 8707745985290935238668) (lf 16040960235) (lf 16040960235))) (node (node (lf 116558232961156) (lf 3252619) (lf 990907372917112880) (lf 116558232961156)) (node (lf 1089971177395601554) (lf 774704900767711256) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51132995625029) (lf 115461539381284) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679219) (lf 8707664924895688933396) (lf 7852679219) (lf 7852679219))) (node (node (lf 8117414157133615890572) (lf 113260637044760) (lf 1044936275599687736) (lf 8117414157133615890572)) (node (lf 105565532897448) (lf 7895981168451274506268) (lf 105565532897448) (lf 105565532897448)) (node (lf 5973401685) (lf 882810542942093372) (lf 5973401685) (lf 5973401685)) (node (lf 16846315707) (lf 91264834125860) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 107762072780933) (lf 3359007) (lf 1062968266563715108) (lf 107762072780933)) (node (lf 7046897705) (lf 927843788759089210) (lf 1062964968028782672) (lf 7046897705)) (node (lf 614467) (lf 8855364991469339918380) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 801717702841630732) (lf 7047258181) (lf 7047258181))) (node (node (lf 11745239183) (lf 3408207) (lf 8707836073776157229098) (lf 11745239183)) (node (lf 26941189316623) (lf 7084306408210998558736) (lf 26941189316623) (lf 26941189316623)) (node (lf 129755929673868) (lf 860285394758287372) (lf 129755929673868) (lf 129755929673868)) (node (lf 13429734148749317144620) (lf 9003001976861882023948) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 48932092846101) (lf 3539327) (lf 828760193340211250) (lf 48932092846101)) (node (lf 3825508373) (lf 819749693805658136) (lf 3825508373) (lf 3825508373)) (node (lf 102762974726248130400632852) (lf 1062954526560845862) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724936101522781798484) (lf 846758099175309332) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1564827) (lf 878307490923020316) (lf 7969876248729490063420) (lf 1564827)) (node (lf 7010609527555859234970) (lf 9298023790048298139676) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003542139083) (lf 945863680263340100) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245805) (lf 97859890708516) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 335897) (lf 3309867) (lf 6936777503711955402790) (lf 335897)) (node (lf 102816082665643) (lf 1080969474624847936) (lf 9003056061838852423768) (lf 102816082665643)) (node (lf 963883583311200390) (lf 8855301942174068244526) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047274535) (lf 7969759128750899150860) (lf 7047274535) (lf 7047274535))) (node (node (lf 87970662170764) (lf 3211609) (lf 1062950674377408560) (lf 87970662170764)) (node (lf 26941189365777) (lf 6862972500923845558288) (lf 26941189365777) (lf 26941189365777)) (node (lf 130855776862350) (lf 860278798225293332) (lf 130855776862350) (lf 130855776862350)) (node (lf 9298240007368016167084) (lf 1062930883167944724) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14698373275) (lf 774708755769425936) (lf 9002902918560800620594) (lf 14698373275)) (node (lf 65424633258007) (lf 1135007169977434136) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704738771093) (lf 105015708942384) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880279) (lf 7969885233938512265236) (lf 16577880279) (lf 16577880279))) (node (node (lf 1319057) (lf 927833893154439208) (lf 1098981670956695612) (lf 1319057)) (node (lf 4362575917) (lf 8043555127638289121320) (lf 4362575917) (lf 4362575917)) (node (lf 1810651) (lf 111057050402890) (lf 1810651) (lf 1810651)) (node (lf 1056887) (lf 97861903990820) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 945859281344233508) (lf 1138821)) (node (lf 100617059377319) (lf 981879287706239020) (lf 7969939303522319876164) (lf 100617059377319)) (node (lf 864795044787617948) (lf 9298023796645367906344) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1802456) (lf 1098993770618060882) (lf 1802456) (lf 1802456))) (node (node (lf 9887580933094851559428) (lf 3473719) (lf 1044928579018031146) (lf 9887580933094851559428)) (node (lf 59926403964965) (lf 1135026963804553306) (lf 59926403964965) (lf 59926403964965)) (node (lf 7047159889) (lf 9298239979323086733370) (lf 7047159889) (lf 7047159889)) (node (lf 15638257833) (lf 8117396131735627300876) (lf 15638257833) (lf 15638257833))) (node (node (lf 1677893651) (lf 3178861) (lf 990900775847247920) (lf 1677893651)) (node (lf 91882494582086001678942224) (lf 8043708236831480463376) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 120410953375891) (lf 105014769303588) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129454063665) (lf 972858889278455828) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 103914654638229) (lf 92369915805720) (lf 8560172056890246201400) (lf 103914654638229)) (node (lf 3825655833) (lf 7084306414808068325404) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748119) (lf 972882534818578482) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 8560280123490093989908) (lf 2056315) (lf 2056315)))) (node (node (node (lf 172037) (lf 3490065) (lf 1062958370958917668) (lf 172037)) (node (lf 31339370061863) (lf 864791194952532022) (lf 1062958370958999622) (lf 31339370061863)) (node (lf 96718788228421268288241712) (lf 8855256905078282829868) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892547) (lf 6567707499954620760076) (lf 1892547) (lf 1892547))) (node (node (lf 95118293049477) (lf 3547567) (lf 882798990822244394) (lf 95118293049477)) (node (lf 90673421238059478307602444) (lf 6346382602065745772560) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832722117) (lf 9298140911126400680014) (lf 14832722117) (lf 14832722117)) (node (lf 16040943819) (lf 8707754992490189996044) (lf 16040943819) (lf 16040943819))) (node (node (lf 1677910023) (lf 3219847) (lf 1044953867785797680) (lf 1677910023)) (node (lf 3825623077) (lf 954848888546885656) (lf 3825623077) (lf 3825623077)) (node (lf 46734814781461) (lf 127550328922148) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846332147) (lf 7305739396888977145876) (lf 16846332147) (lf 16846332147))) (node (node (lf 221207) (lf 117660831105048) (lf 9002956965054864048184) (lf 221207)) (node (lf 67623924949035) (lf 7084333436405832597532) (lf 67623924949035) (lf 67623924949035)) (node (lf 1549287205854937112) (lf 103360469008444) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 9298289549712696230074) (lf 1098969576328445988) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 2617434119) (lf 3522847) (lf 1062977062656868388) (lf 2617434119)) (node (lf 127555698237606) (lf 981886984287633466) (lf 1098997064119550032) (lf 127555698237606)) (node (lf 1663171) (lf 8043744281021662281772) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 891789696731217932) (lf 7315693605) (lf 7315693605))) (node (node (lf 11745222791) (lf 3539279) (lf 828760191729549360) (lf 11745222791)) (node (lf 91277957943850287122137102) (lf 8855193839290336739344) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1695823) (lf 882782499154460684) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 765693303332306964) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1946378259) (lf 105564055560256) (lf 9002839868166017318962) (lf 1946378259)) (node (lf 7852236837) (lf 954857684640038936) (lf 7852236837) (lf 7852236837)) (node (lf 134704738771155) (lf 860288695306485802) (lf 134704738771155) (lf 134704738771155)) (node (lf 16980549861) (lf 8560136008302017871892) (lf 16980549861) (lf 16980549861))) (node (node (lf 855771900466610318) (lf 963877533110681628) (lf 891816085681651772) (lf 855771900466610318)) (node (lf 9224227823600260169882) (lf 8043735265026314502172) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1126020867820241050) (lf 1062957277017636932) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 139105067180221) (lf 108856349163556) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1812045835) (lf 3440941) (lf 828753596270444582) (lf 1812045835)) (node (lf 129205167038635) (lf 954876381639639118) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436399685) (lf 7896161322331974303790) (lf 5436399685) (lf 5436399685)) (node (lf 16040927463) (lf 801717702841729036) (lf 16040927463) (lf 16040927463))) (node (node (lf 10738606220) (lf 3473755) (lf 103359462211632) (lf 10738606220)) (node (lf 62125695688745) (lf 8043564121643404345360) (lf 62125695688745) (lf 62125695688745)) (node (lf 62127843434513) (lf 860288693830090772) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449731119) (lf 6936723450620822208532) (lf 7449731119) (lf 7449731119))) (node (node (lf 51129505521677) (lf 837759150552727568) (lf 8560262125584258891826) (lf 51129505521677)) (node (lf 93696104730989123407855638) (lf 1135009369000722456) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470204565) (lf 107764957872176) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 909808493958610964) (lf 16577650871) (lf 16577650871))) (node (node (lf 319523) (lf 963862690173468712) (lf 9002983988851651575868) (lf 319523)) (node (lf 68723839311917) (lf 6862972514117985091624) (lf 68723839311917) (lf 68723839311917)) (node (lf 16980353243) (lf 1044946171204460618) (lf 16980353243) (lf 16980353243)) (node (lf 1007727) (lf 1062947375842476068) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1138823) (lf 3293443) (lf 1062952873400696868) (lf 1138823)) (node (lf 100617059360903) (lf 1135001675037114412) (lf 8117540277710028996676) (lf 100617059360903)) (node (lf 1135011022429847708) (lf 8855419032465845207080) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 843877) (lf 1098997064119607384) (lf 843877) (lf 843877))) (node (node (lf 9887652997286160605188) (lf 3391803) (lf 6936804527508742930474) (lf 9887652997286160605188)) (node (lf 33538393350181) (lf 774698303697911824) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 8043735284817523802176) (lf 1663051) (lf 1663051)) (node (lf 16175145129) (lf 7305757406889440149516) (lf 16175145129) (lf 16175145129))) (node (node (lf 46731190542357) (lf 3342701) (lf 1062960569982206000) (lf 46731190542357)) (node (lf 3959840787) (lf 8855391997673941401616) (lf 3959840787) (lf 3959840787)) (node (lf 8929188018558074372242) (lf 105015708942372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107241) (lf 1098959680723877908) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 121506572181645) (lf 95668450738200) (lf 891813886658396216) (lf 121506572181645)) (node (lf 4362543145) (lf 8855193845887406506012) (lf 4362543145) (lf 4362543145)) (node (lf 135804116164759) (lf 1098983324385181746) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615675) (lf 9003056024455457079316) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483134469) (lf 3424537) (lf 118753162035236) (lf 2483134469)) (node (lf 7046766631) (lf 954863187500105782) (lf 9002983994349209714758) (lf 7046766631)) (node (lf 106115557171361) (lf 9297996777246626889772) (lf 106115557171361) (lf 106115557171361)) (node (lf 1925283) (lf 666609716033650700) (lf 1925283) (lf 1925283))) (node (node (lf 6346382602072256233604) (lf 3293509) (lf 8560181056392919564330) (lf 6346382602072256233604)) (node (lf 130304812884109) (lf 7822122127965194256400) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832722061) (lf 9298239993616737894484) (lf 14832722061) (lf 14832722061)) (node (lf 15772246187) (lf 1062926485121794060) (lf 15772246187) (lf 15772246187))) (node (node (lf 12282159251) (lf 3473789) (lf 1062970465587003440) (lf 12282159251)) (node (lf 4094058517) (lf 783718697226534936) (lf 4094058517) (lf 4094058517)) (node (lf 51133264076821) (lf 860280998456541222) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880243) (lf 7969822183543728963604) (lf 16577880243) (lf 16577880243))) (node (node (lf 778263) (lf 138551552344088) (lf 9002983986652628320312) (lf 778263)) (node (lf 94905178124558541550600218) (lf 7084369465202851627036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777877) (lf 1062954528037240892) (lf 1777877) (lf 1777877)) (node (lf 68727329366077) (lf 882798990016725028) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13355901063) (lf 3260709) (lf 801731996492890150) (lf 13355901063)) (node (lf 15570763945) (lf 1135014320964337722) (lf 1099005860212703312) (lf 15570763945)) (node (lf 11953940565910645915652) (lf 7084369475098456277038) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906709733) (lf 1062926485121433612) (lf 15906709733) (lf 15906709733))) (node (node (lf 1187857) (lf 3277139) (lf 1098976173398310960) (lf 1187857)) (node (lf 131403384971407) (lf 7084324422609508073488) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929432590) (lf 76972189941772) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091621) (lf 846758097832935444) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10537361555) (lf 79167186206736) (lf 8707709977384637136946) (lf 10537361555)) (node (lf 11363716799950965997588) (lf 837765192095219736) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 134704470319301) (lf 93464864358442) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135041812513980628) (lf 882786896194338836) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 4362346525) (lf 1135014318951071772) (lf 8707755018878469062716) (lf 4362346525)) (node (lf 35738222026781) (lf 9298239962830412316700) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718605909) (lf 909835989198389318) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664395965) (lf 120952453464100) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 9597722763) (lf 3440943) (lf 9002857875967457067046) (lf 9597722763)) (node (lf 6862972516324592599178) (lf 1135020366734786638) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973352519) (lf 8855401021365870575662) (lf 5973352519) (lf 5973352519)) (node (lf 16040911047) (lf 972854491231944716) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 3195229) (lf 1062952873400696880) (lf 10134659219)) (node (lf 35737416605737) (lf 7822239221555506102288) (lf 35737416605737) (lf 35737416605737)) (node (lf 50033618231379) (lf 105013293219860) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194287) (lf 6567806583544469602324) (lf 16175194287) (lf 16175194287))) (node (node (lf 51131384569869) (lf 927831143100301328) (lf 9003074055346641010738) (lf 51131384569869)) (node (lf 101717107859607) (lf 954876376337989656) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 6375997488) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577798361) (lf 990873288056635412) (lf 16577798361) (lf 16577798361))) (node (node (lf 1400995) (lf 1080971124227833896) (lf 9003074060844199149628) (lf 1400995)) (node (lf 8389107741) (lf 8855220874082240544808) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 118760074313808) (lf 16980353237) (lf 16980353237)) (node (lf 2056439) (lf 891813885987192868) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1204363) (lf 3178765) (lf 945863679390810148) (lf 1204363)) (node (lf 8486285992611741450374) (lf 878307492130979886) (lf 9003002007648207601732) (lf 8486285992611741450374)) (node (lf 516151) (lf 7084333445201925619756) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 1098999268176199772) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95118293049483) (lf 3522875) (lf 8707691958588081111082) (lf 95118293049483)) (node (lf 59927477755949) (lf 864770297587499024) (lf 59927477755949) (lf 59927477755949)) (node (lf 12175328513094792527882) (lf 8855401031261475225664) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8255283307) (lf 8707709956493916209164) (lf 8255283307) (lf 8255283307))) (node (node (lf 117108525670533) (lf 3457393) (lf 127550328799280) (lf 117108525670533)) (node (lf 133603213631667) (lf 8855419019271705673744) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076883) (lf 108864469516324) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175186152) (lf 7305712375291212873748) (lf 16175186152) (lf 16175186152))) (node (node (lf 8117288054694580748428) (lf 102265520603160) (lf 8707755016679445807160) (lf 8117288054694580748428)) (node (lf 106115288719529) (lf 6862963500321660567580) (lf 106115288719529) (lf 106115288719529)) (node (lf 1108004270019068054) (lf 101161445752888) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980599019) (lf 801731996492808228) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630814725) (lf 3391773) (lf 134148203872292) (lf 4630814725)) (node (lf 7046766629) (lf 1080963977066709046) (lf 1062960569982255178) (lf 7046766629)) (node (lf 106115624272032) (lf 8855301941074556616748) (lf 106115624272032) (lf 106115624272032)) (node (lf 8929278100447367282850) (lf 8707529812508821061644) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3154239495) (lf 3260747) (lf 990885382684540970) (lf 3154239495)) (node (lf 1062952877763674252) (lf 6346436645261274316816) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15906414733) (lf 105012755988492) (lf 15906414733) (lf 15906414733)) (node (lf 68727060930661) (lf 8560262104693537964044) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 14429905047) (lf 3383707) (lf 1099008059235991600) (lf 14429905047)) (node (lf 7852154901) (lf 954855485616750616) (lf 7852154901) (lf 7852154901)) (node (lf 64327672045637) (lf 882796792805621798) (lf 64327672045637) (lf 64327672045637)) (node (lf 9224480056519836713138) (lf 9002839851673342902292) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1319055) (lf 783715955829489692) (lf 9003074058645175894072) (lf 1319055)) (node (lf 103916399583387) (lf 8855274910680699322396) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961242) (lf 909834889686761540) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658288700) (lf 972870983906312228) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 204805) (lf 3211559) (lf 91264834207782) (lf 204805)) (node (lf 90067113590792198824411146) (lf 963875884313002048) (lf 9003002015344788996178) (lf 90067113590792198824411146)) (node (lf 1630279) (lf 7822257252446690033710) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 6789167508031340363788) (lf 15906676933) (lf 15906676933))) (node (node (lf 44533509398541) (lf 3408215) (lf 101160438923312) (lf 44533509398541)) (node (lf 1071961176664260750) (lf 8043555114444149587984) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131405532684431) (lf 1044940126306500620) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177901) (lf 945837291111481364) (lf 16175177901) (lf 16175177901))) (node (node (lf 12550627475) (lf 734172510832263184) (lf 8560172053591711318066) (lf 12550627475)) (node (lf 65424767508531) (lf 1135002771930857496) (lf 65424767508531) (lf 65424767508531)) (node (lf 134705007239381) (lf 1044928579018416170) (lf 134705007239381) (lf 134705007239381)) (node (lf 2023667) (lf 8560172037099036901396) (lf 2023667) (lf 2023667))) (node (node (lf 10805813393) (lf 819747502097350696) (lf 972880879511273532) (lf 10805813393)) (node (lf 8389107771) (lf 7084324435803647606824) (lf 8389107771) (lf 8389107771)) (node (lf 1567320846287716436) (lf 1044943978019749958) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1139548161054572732) (lf 828760191729549348) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 11476787339) (lf 3211569) (lf 1062940778772955174) (lf 11476787339)) (node (lf 8633913991695749628042) (lf 981901277938794580) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 729159) (lf 9298023804341949300790) (lf 729159) (lf 729159)) (node (lf 15503777959) (lf 1098955282677366796) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013723795) (lf 3318163) (lf 945863679390810160) (lf 12013723795)) (node (lf 62126769446957) (lf 8855274904083629555728) (lf 62126769446957) (lf 62126769446957)) (node (lf 102158438002440724053245970) (lf 990896931314827284) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040911023) (lf 9002776801278559600660) (lf 16040911023) (lf 16040911023))) (node (node (lf 85837127663781805736280076) (lf 981874338628845584) (lf 8117414170323392626744) (lf 85837127663781805736280076)) (node (lf 7010591510958326464662) (lf 1080980466318344216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003799) (lf 134153237332016) (lf 65426781003799) (lf 65426781003799)) (node (lf 16443580601) (lf 7969939277134040809492) (lf 16443580601) (lf 16443580601))) (node (node (lf 1368103) (lf 878297596391964716) (lf 8707755023276515573828) (lf 1368103)) (node (lf 139101174472891) (lf 9297978760649094119464) (lf 139101174472891) (lf 139101174472891)) (node (lf 16980353237) (lf 127556167467088) (lf 16980353237) (lf 16980353237)) (node (lf 2023615) (lf 990893079265738788) (lf 2023615) (lf 2023615)))))))
set_option maxRecDepth 524288 in
private def p36625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c49a9826526ef4afc40f537581c2037473853738fee1e2a9b8c8050f7d4aee22386a525764db29b7c03926d54db60f8807504c94dae3268456916f23fc45b53698bfa184a9b3c62b0c5a1eba952c67f25494d9608d817ca6c7195c33a9328a6c30324272443b884607a421d535f83d210f29aec6ed08420bd405d82cc923b24cc49a891ca6b7102c21e53598dda1b043895357900e10c29aac1e508794d4e03893209217192c48553518cae40929a7cfcd0e1a40729a6d32910054d2e0f39318a69305240a28f2ca68f1de4401488580ea098a077c92d110903a607781bf01d14d16177830515d14d0e0f48614a6830324073533fa67e194c3279224a67f409432590269f4b08e41188fa4a0bb3f34115905ca67b4cf4905865124b14cf6325864d2419146e083851a86df107c1b7533b889a014c069846ca6730dcc95253378a12143c652533591464cce49f8872a66307040e680e6a65f0514775ced104563baa41fc935107d4cb696288c4a6531e7c3ce863ea63b079498cc0c701d9417e7e9822b20bd4c563578702843f07d410f52a583ea4a9221fc423074210fa989c423087d4c1e0d880e2a60b054c2e053038dda080416752cb81a64b2a980c1e501d94bfe20f82010dda0b3c0da8370a5fb01049678028a5f71e6c0aa83b4a5df10943d586f1100517e62fc8610a5db10943d68802a35b07a421f49118e7a041c19341a7818e079407241a5834a06ec0d348638c3e4c74365481b90a62066497881a90271bdc38e480d8c4a18a432092ed2366195c32c8ffd236a46dc0f6881925de0d3c8be91ad262a0cf497e9149116222cc194880d10260ea41dc88631222427435182610d8e0bbc87051ada5da46cc7fe8657260d206642c8819116e46b497d917ca35b216440c88b710aa204c48892ed2366196c8c584431ffa00fc32c91b70cae46d432087b7054a115c36591ad0d42468a97dd2ed2366196c8c586590cae46d497d8e8d08863ff401f91b70c824bac22b8f370a3a01040ca931302514bf697691b30cb6462c32c8657236a4bec74684431ffa00fc8db864106a60d3c19e8f3722fa452407d8041032a04a428e8456a5df4bb48d9865b23163ff401f8659236e195c8da86410c52188c0fe8281051e4bbc97f52ed9ffa08fc99492fd23461904980865f236a1a8498281fd10aa204c488930325da1b12981cffd047e4ca432093010cbe46d498281fd10aa204c41192fd23464c0c8db87b523624c6403992f101214cae020819502414ca60188ffca5fb4c0c8db864125fa462c32f8ffd236a08fc25784b323623a348d287b5054e1c1c993c1fd0d924c969848854a5e7237449f8832a35b151429f852d1e6e46c48d680fd25e54c8e3da86caa64300b406e8090a5e7189c312851d0a5a4bca98fc23b050607f298ec90f125a240a98dc7090d8d4c6625e8e8ca62f1a84363531586a60cf479b80fb22914c4e22192eb08ae3cdc29680fd23594c4635182950d8d061605b8185031a073a987c3bf039d4c36365930b91664c264938910a5ff0a9419e92ff21394c1e8da930585364382981c66126034bf48c552ff84fa45f41dc9148a5fb12148d252fb9ffa0a9c35d8037236e07b432086290c4a110c229866325f60d4c8a48f37069e03ec194917d07520ee484e80710d460994431880d1162243c22b87450d954bee32c92f99ffa4bde19e91b6a5eb1dbc09f8382a5e746b42e18518917722ec49688b0a5e3036c87052ef851e0a9c84e807b1d194bb638490e0a5d7194401e854508ad4ba638b8802a5cf1dbc09f859ea5cb22ec496881ea5c71dc440152e182e6025a96fc56702494b7637a871ca5b706fc0de82e10ffa0e1296cc6f705c104ae3d085ce824b04ac0088124a5af01ec05b52d58eee200a366c67504960ddc02a82208d931b3430c86c8a5a74b3c09052d18d421b2a967c0f901ee073a966c65b0cbe413a965c70109c94b2621482dea58f1c04274528b83f24a2a95ad2b510c54b1649f891aa58724b445d52c1897e40f295fc92d10c5001600280010d46098a485c7b70d95235e05b801f0241205640a88d6901f203c48552bd917a249c46a52bb893e219443352b98d964ade45d92b5925a243a460c6590cb6409a16dc42905b5219640c88c090bf217c4978864a567159422e52b19c9a196c72a485d925a217222ec44b08b94abe07e8551025120b6490882ca55b04e409e8028a55704ec09b8028887b108c21e52a98f4205742e752a78e3a195c38f52a580b20882951c4a509c94a861fe81e108794a7e44a893f126110ce20d8432a53b03ec193529ba53239741539090a5330a6c14c82831cd54a5e7228fdb052a3ec294ac1f505a609da949d0471faa0a847295291a0a63f741508e58a51f0f6c641528d8e1e1c348dd528b81f61ccc193528983ea00743178222a50f06fc0e281a283fb07b40fe528583ea18b418f8222a4f74a0493d928520320cbc8ac5281a5020d1419683411fe149f693e834506823f72942c33306923f82941cfcb067a434293dd27b25034a0419c834f1fbd4a068028335229d49fe179830915cd49f67e4834f21d149ee7f99141067a460a93cd2790e1a1c1c87a5279a1ee1c3c8fa527780a201540e75275808204a2939c5210a663e02938c02f005a00c4713526f85520a7c1498e5ca4db0a4c14f82a51f61) (ReplayFast.packedGroup 6 0x1e542e053f7a64a1b2a9fac1e90c254fce25292caa7a71e5c4a286ed04b6246c999889527a60b329b4c1e326d14fc625293ef82ce1eb42e853ed822e05f29f5c1d727d3202421953e78c0a4f529f2c82f11554f8e06392c8a7c3031c9e152a381924a8a9efc91f0e294f76375846109ad248e4568922a7b717549ecc1e70c254f5e41f8834907320e445553d583c6184a9e9c1b1076d4f460a98795279f13dc2df53c38dee4b229dfc70125914ee637782cea75b1aec15e53a7905a21029cbc81511694e563ca85bea71b1754309537f8bea184a48ec91d0f8121a611b8fd8909f21a442753798266052a9b5c56102494d8e0f09312a6b3002c42653578372241a418c0e30e2620c449153538dea139a8d6c42323594d162968f06a6471b7c409531f8dee0b72982c1070e7a0ca2981c00d003204a297fc7bf0c961f02970c429277d0616020818485bf07d416f52db88524dfa95dc2ef25fd41760fa93c29f4b483c9d34e6b853a39aa4a3cfa520b925164029358806b00d497049438c964c8a4a0c2ef260524fe17b93b8927b181c9d64935852a4de2499c075257524be1529394925b10849c6492b88524e5a493c307268924860fa93629203106c9ab48ff88864daa442c6a5110923c614a9352915f181c98244ff83824b6a251c649263d10d620d8434859b1084166426183e20982131c1f104c5127e22384a286e3107c1b8420d83de0832105c1ef04150b3e21082ce8767111c24f436d883e0db21b5c41f06d50c6e20e83b285a3108416841f383e60c6a218c41b086110be20d842e885b106c21644578886115a224c44909fd13ee22484fa8a07112428144fd889213f22e0c6070b81135630584d48b7b181c2de4847915e211a456c8af1159227e457889e912722bc449487d915e21f241dc8af107520c64578830837324040dc48439202210a466c9011199228648088f0905f24044174839920220e2441c8a11105216e450885a904f2284413400b91fe002a468c8ff11a1209647f8824923f248448f48cb9242232a43cc92110f121c6490887091b724ac46d488992562222470c92b11c1249649a893291db24d447648d9926a236244bc935112d221e49a888690db24d44364905927e241240bc93f102d23ae49f88ea91bb24fc46e48c5927e231244ac93f1129222e49f888a9233246449248fb923223ea474c91911d123e649388f8917b249c45e4881924e2202411c9271045239e49788e690ff24bc43f4903925a240a405c92d1015234e49688d28feb250c3fa4929928e1fd2484c9410fe9241e4a287f4920b24f43fa475d92521d7230fc9050c3d240e481861e909f242430f484d920e187a0dcc84d0371212e42581b8908f213c0dc4817908e06e2005c81700152046408800a9017202c00543b1883a0ec21dac41d07690ede20e83b68b7f181c2df45858c1216122c4c6090b11160e30485828b0f18242c344d98c161362269c60b09a5135e30584d6893b111c24e44a1888e128224dc447093514062248500a4e714ec93953ab884a4eaa9cfc1f7273d4e6e228939aa6a3196c9a853398cfe4ce29b6c6a526d9146e39e851aa5d7110c97545f983c617e297dc41d25f54b6621492d8a77b196c95952a98be64aa216ec42905b909de0fb827684f707dc13d427983ee09e2256c44f09594a760fc929c8703109c1c04385884e0e121c3c427070d144e2288512879f10941e743c9884a0f221e3c425078d08860fa8220843b07d410e422383ea088a13ec1f704f94a5603f9294864707e4191432783f20c9a28ac4510a29086e0fa821a88d71134235437f884e0dfa1c1c42707054a8621292a0865707e4195432583f20c92194c1f9065109fe0fb827e88db11342364469889a11a2232c44d08c9119e22684668a33114428c4439884610e2951c6f525454e7622693bca70f07dc9c3463d8c7a4e729adc1e126b524460fc8910a5eb109c97a46cd83ea1b329e6c6f70e3d4f2e0768051043d20de495883685bf086c110867905bd4f2607e8128909321240dc486192562182471c90111c52236495888ca78f1bdc38d53c583c210f29e1c0512776087a9e0c67d0cea1e1a9dfc80305b2073a9dec0590cfe11b29ddc0cf019600a273ccf1121e605c473c53b985f20bec583520fa41e148c29e85391eb1483e90785310a5a3d6a907cf7f0a8a483a28bc4510a2d4ede21480c725b14ed60eb83d7276705440be53b18a624842909c5450a62484a422c8af10894ebe0be82a902f54eb60aa879b09ee16fa9d5c7a307914ea637986f10c7d4e9e7b1921d0a4a48529d2cf93243e14bc92f53a38fee1f6a28bc73d0a2d47a67a991e90a5e47329d0d1091e2e14bc8954517820e145a9cfc44f0d6e18fa9cec62f003a08821e5c425079521a64508868a73703f428c53998cfa19e4401539784ce0f229cac29f055239129c9c45101fa145a9c8c4510a2d207647f881ca71f11343398468a58b07d433a821c90e71c549628872a71b02ec16743cd884a0f329c5c4250f460f329c4c15b03454e1e35b808304f94e160ef80a901d50b8621482e0a707108c0f08438a7034e047358e6105123a7a735d26f050a39aa9c0ce5d1ce60a4c73e425f83e201c412f537f85ba4df637f86fb0c7d09960f8807104c94dee9bd9219090247ea9bdc48d08ea48d29bcc6a303e2)) (q (ReplayFast.packedGroup 6 0x2560398094aa8722dc22b553990b2209404a5531884a109ca96c1070e7a0caa98dc0452779352641180909a8f246c38a4d45884a10a4aa14d0d884a10a4a234cc19982343269ec195081d34ee321931a9a731ccc1924d3780e20252673c01f024d3306a9682252a7234e419d832f066a0cf46738d3b1a7a35246a3877f1a8a19246a08195198200dc0fe8d371047208c42a4d41884a108ca9881249a6f1094214816b032a330404a806b00e201cc69b8d410d6e09fa6a3d5391a720cf46a483351a7a0cec673842508460a042078411032a1f546a35479808a51e2aa3c65b08b955163ec8412aa8701ec13b554190a6203c42a93090c920a6c38486c70c361a229c9c58b272554fe2c5953d8ce611aaa9dc0fd024d51e63309478aa731094213832529661ccc67383531a91351e6a382a7198154de3d8816b082554d6022845caa671f54208552f8e624e6aa96cd0d2a5a34e42138423065e54baa98c751082554be1d38d3aaa5b1094213832529661ccc6738d4906a63432a95c41d0f2e2412a94c80903ba0c249f245118c5a11a4288552783ee07d416e45118a22168aa92c6970e35516639d9458aa471e5c3e055219e6646ac1a98ff8a92700a49dd9492aa3f07540bf474d8e9a1d549be551da5920b8413582130c7d546e37684f105ea1c52a8cc1e70c295176060945caa2f059c3d685ceaa2b1d443c4551381860314014551182a21e5c1da550f8bf61b9420187e0aa1b1db41c3550b83c61842a84c4070879541e3ad813506e154160f29503874a4c4aa80d2a12871512e1fc825b289553fe1fc83e5186953f689d8239209d53ee11e8fd8a8270f94a0950e5a9f6400411c90e4a9f7091411f8fc89083247c42052fd80f607dc97e54f9a9f20a9c1508fd8a9f339ec14d8e54a9ef53dc738829b1c9153de15382a11f9153d67488299200553ce827913b05323b22949d29329e60a9c14d8e76a9e744c414c8ec0a9e31b043e254ef827e168aa76c131026630b2082c1050202073aa75c7950bae4dc2a74c1db07d6201ca73c39908615396212815b039d538e2f58612a9c31e9c3d592a70c7d51f613d86f928f9537e05580e8a9bb1c0406984e6a9b70a3468854d99f9639cc1469084a94b04d4a5254d787aa502e12d940aa9ab063c96754d3a96649eaa68c3b70866533e44b88a4a99b01eca65c6ad04f5532613d807f00f603aaa63c25b07aa0ab44358871266622a416687e90865531620686e5016a0b02a4cc1dd26ba202499988a308694d960a985d926c94c1e3cd9498905f07544178843260d530e067821705c120b641680e2834314142cf40d982a210740ea80d901b605e206cc83d01b2205a0b0c1a102c20c8aa54c7012951530616d81c9070d068648881a1064952fe35a827ca97b04540e9817ca9771e543e054b9a93605f20d0c73b0b9d055e3008157023a52e40d080b5082152e60ab811d033d52de18a92faa96b0c541da54af826a52baa59c0fb064552c609f85a0a95f182420e875b062a0dbc44989289097231446e884b09ad52b69dd82e0a957114422785cca953034c170549984b64d74a4c83b6a94f056c0d054a58eb60dba255d2cb270e4efa0b2c4ab02ca1742a51c019024150ee3a2811b1f254f5e9eb8178906320140ea86c1011620c2464d43b1191528642388cea93f04d43ad9356a93b24ec0bf549b90862272a4cc89710e9504e0a88797282605faa4bc93b0f7d525602080b6a92709a49645491876e1704450889ca91f021415e548b841e0b7416d87fd2915213626b84d50cca2134250548d841e0b84a45c1c90709522633f805908d551361fd944ca90f099c9dfc0d3277d053e41388b88227044c0a75485890e45e2a41c6df0e39516e212945aa90347bc7a58545238d51fe0e280eca8fb1adc272547b8cf611aaa3cc56f08b94e1607d8126a50f02a49c285fd250d51de0f494758982184aa39c43328e305fca37c84311554e262fe9388a89b099c21e81bb037e5132a0fc7f9283d51b610b831d005151260a8944882b3055c0ac8028a8930f94a24484b8fe6161a416c82d109551ae47688c6a8d31fdc3f054678d9651964138916a8c71e8c3f0546184b64212a2fc7671005517637784d4a8b71e9c1e594598e6e200a432c6ef05992136432884ca8af00e404a54558f4217a43f0545387e2201c21954518bf61f82a27c26705755136a0f87f90799512e0a894498f2e0edaa23c6ad04f15116330845ca8870a647325441900e50fe21987c1287b2494452543b91c2161aa1ac08b28695076404941ca8730b6c17086fb04f950de2fd93f4a86b0c0405d825b01c64d749998828a8674aac1c254318182135aa17c7ad0ba5053e0a7817c814b0adc074409b814a026c014542d88c21d6c09a8586a8571b7c3905429817a135c2408714a84f394473282831ce94f9621993e501c5508e3d39422a84b0314076542382be0c841e754218dda0bcca0e541f84ce4b22a0ed3eb12461c4aa0dc8eb1079506641f8848a82f02b40745415895a131aa09c7c11277211449d541183ce503e06480eca81b0a9c732540b82aa1e6c1db54099cce0a9c86353a782fe4e9c07154078dea032496e80eb09721392983d30702fd50160f39400a80719d410f54018bf6184a9ffc15d0ba14ff637584d4a7f71aec26640e7838a039a9fcc1530bb6) (q (ReplayFast.packedGroup 6 0x36ee01e8cbf084a108c45b833f1a66375c20882b71b75375e3ea8dbb91fe34c26c5cdbb1b16349a6e0cce50a8a34ca6c5c51d084a108c6c58d2b0336104c3eb8d330a8a339407e92749b7714842968d290f0234ca2f1ccbf084a108c2f18dbb1b82375c693852f19ca06542094dd79b8236ec21284231b16104c0cd8d2a9b8337046894dbb9a2636ec6e0c32d1a3136ee6898dbb1a4e362c69587d7066634ca6c5c5410a66339469480411b1536ee29685271a661f5c6954d8b832a4aba68fc5bb0a01322e3ea82b70821178e6898cbf0bc63394588835b084a109c2148423065a0ccc68c8d33032a104c20782b11a1e3444162875118b1178e1988d128947128c2f18c8b197d187e58881ef0d3618ac30f846b0cda347a691c4c1097234ac69080750d4a16ec28092bd0941322ea988d1b084a109c2148423064652cc192801f19ca18cc399827f1a66343c6918c8b082610440cd82b71b1634ac3da8d30991734cc6938d1b19ca14bc3fd84250852108c3d88d8b081e066c9548d2b0af21f6c25c8d210b76322c638825b1895362e14082b71a621a8c6c4cd89122a1b2a691cd3319ca0d4468c4cd190ba08322f1c4a30bc6194468d45e3894610942138d391a65128e18984a30caa194cab244a38946353c66885e31b1633446a784a30bc60d4c65e45e39a46178c1a98d611c45178e1a9803f2a622c446dd8457117222d442d88fb1ac2178c1138d7e9b731a8c36345e3884a108c0fe834d050236e4207841102d6066c3d885e31c3d36ee29d852f1c161df47074d23884a109c192953119f63584684852d19d618cc6918ce9007e2c4411382831ae1362e6b08ce29b1322dc9754d7199a607f26b0c425084e34e26aac01f0645354e35186cb07ca4db26a7c425084e52ca691c4250852558a66ac1ff0499128e212842729663344251848519ed128e668803f2a621094213842906a60c8c192801f0c661ccc13f8d631c1e14bc66984a31afd334eaa1885899a30c4c212842729665594661c35319e5330615381fc98db1a8c4a14b1196223304aa88c6d2ad6362264ad3250d8d31b66ef847919822c44ab58d8a9623348c6ef864903da56346b08cc31622010c25984bd18da11143328c9503fa214442a930919a211e46f28dfb0d424b4448187b50e56381c6f986610aae1172668cddf18da358458884bf1c0531b66b08b11096612fc661958d1a46377c3248cc12aa237846ec8dd70e0e1a84363891710b608fc0fe4b11998656346918ddf0c923304aa88b11192a07f463688551ae24c24abf86a30d42354caae8dd6992b377c11f8d2298db377c5888cc32b1a348c32481fd10aa4c2423c8d752afe1a8c3508d552aba3792588d58b1ac2377c6a78cc12aa220040e681c10852108c25884e701d61c7c6dd8cd119aa334c5888cc50e1e134464a82f118d936ee661958d1a46377c3248425085208fcaab81fd10b22094ab080911b7601acabe4dbb9bbe3304aa884811aa5330e6b084531a4633046dd8dc1198536ee66082812af2348c14c828d1a9535866ef8cc12aa2561c6dd4cc399820a04abc8d2319860a3c6b04dc1897e12ccaaf8d609b7736ec23c8dc0ab1b00c4691558b9982377caa88de11c0711e47014ddf9a9e3304aa88ddf08f637fa439c07110a2216442a92bf104a4c24131809126421b1c36586ed01b62014439892cab0b00cc0168cccab070b9c17e8c66ab03330caae8cd2aaff190c66087090d8e0a0414482a12af2330a691cd4f1a5a3304aa88d1f08f2348a9dec81f25860eca6f1c2f506122d626a7ccc12aa2353c68f847b1a45353e6a78cc1084e10a4962824b1bc5358666082812af235846b78d7d1a9612fc1468cc49ac33304140957905320a0cac18cc3097e35826f1d56b1bc633bc19d8d809bc70d1cabf4ddd8e624e426ccc6590ac611726a7cd991bc6194c2138cc108524b14112824b006237740fe83491a9e359a6eecde3006237746cc86531982109c2148675044600640068859116e4ef4ac28456a77b3304aa895811b7537766608427085219d4111800d277a5544ac58ddd09223762ac5c47b08fe37da6f1ccc1084e10a433a8223001a554468f84751a364ef423f8d289b33109c66084290cea088c0068d99277a5544ac58de308fe3852ac5c019001a56262b781269b33561c660842708524b141258d1b1b32374c945832f1b09561e660955108ea121c6ec55858a3a049aac1c281050655e46a8558188f63702abfc32f2ad633b2abec6ad04fd353e14082832af2353aabdc6a5109e4db2abcc425084e10a4aa6c2792a9a09da6e5cdcb0c92191c68d4dcb9b961954696557797b20bc45ef55758332048a407c80f0d1155ce18482f518c555c62e18512aadf003400c8126aadb0cf46c2556b884a109c2149569864a0c8c31695678032088aab2c425084e374c69c8d84aac701ec13f556180e20242aafc7fb084a200421384290502557c31586b90446005c13b555f884a10a4140829b051e09e46a5555d884a10a4aadc6b7010609faaacc6a50765555e06d80dd1ae9206e40d81fcaaab182c06081b89623200438f81cd09ce337c6688cd3198a13443878b10aaa7184c2ae8614aaa3109c214954f8cfe0164111554d8c56005c111554b90a2216442a92c3104a4c241d9809109de1b1aa9cc0732a71552603a86a50941) (ReplayFast.packedGroup 6 0xb468754f984765502a79d4f929e553c640294f0a8432024a1053d387c64f4aa1dc5dd287557beaf995eeabb319bcaec4cc1806e330268fc52b1a3d57fe01c8456abfb1934968555588425552a4cc30929314f7627593dca7a317649e8494585d225124a0c421128157ae14a95eaaba304ecae8551187ca54429c9c5512725543e3d1950ea9c7078ca71545383ae514aafdc1e926fd4dbe221936eabf30794309488583e22212a66c2b5299954be2ad952e8bf316dc2fc535381924d4aafbd5f72bf229541eb89d4abf30f641f889c2abef291453583e5138957d614b8283214557ce17682e713b157c6af882e505d62762af8c9e505c62812af7c96305c6259aaf6c4110832056c1e755eb80e21a8c13140cd8952033427154b18ede52c2af4c66f0ce2200aa84c1e12a11579e03d80772591579639095e3897e03a2af0c7fd0ff21cfc9d45233892611ec91955df80ae119aaeec48708f647ea288c01902721442aedc6af0959576635386570c7d575e33b8468abab20043fe813d0b42574e02981ceaba308541c254fb8482091ca7d55cf81821bbc26c55cdab9a3c8c19a8ee0ab9b0d3419b8fe8a66b0bc4216933512595716093819eab875734ae284812b855736ae295c32b8a124c8fc48738d4621caae1d5c32411571624395c4ab97572c239846f24ad572e91e84852461199e333820cab93572419d835322d957267be95c7867a3c8278fcf1f067a0cec7b64f1f9e3e0d4c8b34f25ab8e45d41a98f24ab8f0cf419d8f96ab8b123423a922cab87124c23d91fc903708ac40d8068845b08b466655c184562c42adfd459065156f606481ceab77076c0a549af83ea113433f9328935b26b44d7863eab73075c0ee81db152556de47c88d4ab6b56d408d811516e156d65968119178556ce18a8354a8531bac45588a9119a247ca1455b19eee40e41a99252ab5f10249aa55ad8df218faad5c5e7094a184c0dd81bf0ba21fe427255a9817a13bc37584d6ab4f07a430855a580f609f2ad1c7f90fb556860f380ea9a3f03cc68f559f8e663362acec00d08b9566e0ca9494ab3301ec13d559786e60c92acac1990249564e19383ceab230e64ac7c14b107210c2ac6c7b50e8d562e2068124ab0f007c094558191122262abfc6db083155f607d8120aacb00dc3248299047607f2ab1c6ad04f9557e399856d1a815286a5084d4aabb0114aabc65f08b9552e35686e6aa871ccca99c0fb0651204640888bd076553be35088d5102a22f445a84a1000223faa39c6a10b76126aa1fc6610ac654d29efc62d064d31b614a8c6ca6b3020c35b84aca5d71ccc19452b9802e02da957c9190e8d4aa6a1e87bc9c1f1b943ed4d71807e35c2701c0451bf715940934865818221926f9c4351bcb4f7c4544de1a87a1efa28dc4510a35377e3d6816707992da61f883e516d137664038795287d375e0fa824e9b7704142a7939081cf06ec0734d9580e61a84aa54d8b91aa23e42f04d838c5a08826c0c2451fb9343e06e809699c301cc04843b380e61a841d94cdd8d460a541324cd986e60c9a669c76f29dd332603986a125720eca116c655007e1fec0e38cc7066a0cbc6658cc9197a1e0466e8cdb0a6608b466c855b2a5e174424b958119e2334c32a803f1a1e07f41478ce099e3109c2118225074d08b62998655007e33c41168501272e115a116c33519960cbc6648d0f19c2195401f8b110b76560414781fd045a1dfc66f4d0f8caa00fc58885e30502331467fc22703f933c62998cd2997b109421181991a1d322e01f865508ad178e21284232a6508162f184a3040a361419d8cf2840b33c42f184a31916331c19d8cbc840707bc101820526b133bea298ced902e228a645cc8b19de33b42a085451b22360c6cb4cef99160cec6778cff067a360c6844cef8a7e14cc6848cfd0f020cbc6774d4d83ae51ca645cd05191633a4682833b1a9934161588d44991734146458ced06a6365a682cc8b067a0cec6844c8b8caa00fc2128423191633b422b88b910b6362c140828f08221f546824c8b9b020cec212842319163652280c0f50a01362e32a803f162207f4197822d19de1dfc6804d81851e0cec32a803f1622115c45c885b03fa0d1c1168d810efe364a6c1c4250846066c687c7d708251406395850099e3178c2518d0f1b060cec6784907aaaa241a6a0c7d31a6719743ab4d0f8bc6128c6874d278946348e19a8d849a1f0cd41a68cec8c3f1a8c36545e38946346c2f1861f1a2e344c68c83391a661e046948d1b0efe12246964ce587e230da30fc4a31a26346c2f18d171b76349c07a872b197e362c21284230c3e3514208840f1a1e06540cd8ce51a82348c6984d41807a362c3fd86bb0c9a1f6c22b88b71bbd187e68985e31a2e36ec65f8d8b084a108c30f8ce51a8202d42094d41807a32fc6f08dd9116e375a30fc2b71b1610942118041032a104c6a087b11a6219346898d270e561fec3ff873f0fb64dac69984430396109c3ff84230b3e0e9c0908027004a00643c287470d1e1a5448c861f0c7d36ee65f87fb084a108c6dd8ce50082065407e840f082604a415b855b0aaa1f6a6ddccbf1b1636ec6ef8de1867e34ca6efc915084a108c6ec8d450822343c3d887d51a62193435186cb051234426ecc915084a108c14082b7056234c4687864d0d4602d420987b10d95)))) (q (q (ReplayFast.packedGroup 6 0x217e380969310bd3ea61188fa8a5634d3ca3e969904964d0c32d86830c42560c380961f2c460a849c7885f001a5964949848b25615a6632d934f28fa1884b199673086e588c1d092a510bd5a563aa86892d2a0e943aa86892d2a09449a795830e025a62b4ad34f28fa4d0cb1956798ea62d0408c8c14acb7411c1448fbea69f51f49a780969caf3f0c1438e56ac63032cb2d547d8f0658c421b86230c422004b4a839f04a25a6c3818223001a005c02a805100b251f40e796792d165a8615082891c855a7e81e969d05420b54acc8e50ad2b58c421b96952ce61c04b4f93f50f02198c2ae96a1162e12f4a0092910e8a2c8ab50c2f909da304ab4fc62120765a74240960510be40a2b4ed03d05123eeab18d6952b0658ccb4d86592c624da4a008418ace359c480e569b8e020944b4cc21105aa575cb4bd67905123f042498fbaad2b1e0c04b5693a71e0034b2c56918ff258f2b18c1e30c1a58c2b34c1c52cd20b6ab41c16702ba105ab39d673159e0b8c578567385ce0be45fb566b80ae164c2355583ab062c1c1728af090bf217cb359672ad030bdc1718c66ac6758cc49f8acea95f1e5ca575675a4ae1c2492c56738e022004236933b002e5a0ab0bc70924152306b0b88c0ac9b1fe4b26566da4961c24926485f8e02217ab35c7011002164caeb8017019e5a02b0bc70f0e1a3e52460cf7b0e123de2344c8c10d1259ac99ac69504ad4ae67fa84871ff11a264608689121b0e94b354883801a4ae2362c06717d11a26b3686950eaa2304b368c3f16a60e8c12881ff07a20e2431186210dd21a243818c2704464cd4028805915c21b1433087812c451b1633180e90966138a344c251044a1904161870104220b54aeb96792cde035cb0b830f0f62220c48689170d8a186c35186891f8159be0318ae0acdb2304b35cbe900ce2d4ab2fd03f06663f9a460d675235a025c34a87552cea025c32d86590c422302b2ed66f1fe92306b2f87fd0f1258acb2780c70e021fe407681df08321f6c9b5966b11821c34b39966d2cb95a3eac69655041e0e3c1cc8c2aad1b0ee4ad2568b831202dab3dd67b05de0c1c569564180825902b44c78326855a1e5a282ef166959d6b3a8096ad0b4c2c47f568380ae5a06a1c930f05b559fe9a884872079217eaeb8465002e033caea9439077e0b6a106c85f041959f61bb8220acf72afc17a8bd8aca3018cb2856758f064d3ab18d5a308314d3e32d961f0e1a4d3ab11d67508fe122c80d534fa69e122c81b561fac464d42b0bc6250832585cb184097ac3e025c827561f8e12587ab3cd611209d59de5a582f3168959d68108475205559ce9a7967188ea40a2b37c4751fed5996b328be0acdb4e3c2328593042e0e12b35d00302863b9a460d66b1fea401476a854511820c142db8c3aacd70e4c1ca8bdeac8f079c31186212696591ab34c3bf010250e2b33c3bf04f959962308be4acc7019c5ef5661952e0c1c59a565f966a0c145a5565d98560c145ed565b80f60b6ab2cc1bf03224b5c16d563183be58c2616c133026216d4616565788c2161ab2acb4b06122a5ab29c5a500c62b5c56a81db086204c445385b7106e2b6c08c814aaca3019c55f564fac9e0bcc1828bd8ac9f2f7c1778c1eac9b17ec3ed564b95b60c2461d5631ac6259260e480e4ac8f03b40648702a3ff120424691feac8b07949895191891a4642ac9c7f92b1a083c16a96170fb6066c05b840f003e01e4ac9561785aa1fe43fe84110832056c0c8961725c1590e06d8eb6ac83065446b563f803e02dab1ec5ff0fb558962468f60ac2f585c1e7558dab1a0bd41798ad6ab1b307c1848ad2a8a33104966c30915c523062db8be28eab514496688c10cb2405414f96252b1a30fc9e28bab07ee31543aa8c4d024a046c772558d8cb2563480a563b82322e92b1cc82519c15896b1288c0ac6f0c1c55756318c46188440080e701ca56f40638702ac4b196404b48c18ff21f74b18829f2c4a31543db90511182121c81f5625a6be5892b1ac475206158963fc87dd2c6258d43db829f2c49025e386903a8127025c0008092ac6b1c3481f5631ac624052b19c2fd05f23032b18c65b2c5f401cb16c487201958aeb158ad7060a2afab15c30706122f7ab14c48723c5589662082f306120fa4b128ae32c362eb2966d451202e58a49669003068a414ab14c659209d589e06382daac4b0fac61452cda8a24b34812904f0f06588e2459046ab1b0facac68c54ac430bc4613561f8e1e40f2b0ec2d50e0530deb0e83eb07a630dab0ecc3107be3102b0dc0c703be03b2b00c6250c4618843fc960106e60c9c00c815f04460b541e6561997360bcc5d0561781fe0c9aa28c49328a1585606495a0ac271c04aeb5611890240bab07d60f053e0a7472b560f9c960a8480b56058c461884b02560d981e0fe45c7560b891a4092b04c1df01c953fe1818c3ea8a34034a28829f207951463fc9451207a1c248068c5529fe0fac1fb8c3f25422eaab03c48d241953fe62a8c3529fe0f649e28c3eac0b0b5410f9603802e09eab00c7f907920f2c16a808104f557ce81e829f201956363fc9450a9ff2eaca7f8c54903700c440d542989e250a2abdc4472af5524ea939492aa3b4df4a8e54c785ca531aa70c7f929c151b60fc946ca7cb07749f2533583ba4cd2116c4a304595506325958c9a1f) (q (ReplayFast.packedGroup 6 0x5bde5a282f116955bd61dc8278aaef1b643904ad3aaee5bd456982f705c62ba2569cad705d62b4ab7ad577157e2b041728ac6aaef55dc17c830305da307aabbd57705fa0b9c5f850c1a182123485756f3827e0e1ab78c7451ef903ae07586d90d221c82b77c2391dc95bb654b82ed16895a1eb4382fb05d22cdab75c1350b095ba63ec93f4a87358c4a1c5661acc20bec1808a94adcf045408c8bd0ac770454b1d56e38ffa5b861d08786ac8f3f141438e58a95f091411c94ae9e4b3c94a57d4af2dc64142ae4d5c9207e3b7472fc33f1fcd0c6e18d8e490506397a18dc299050e3eca075d6470636197c32b86212dc203acb15870103d218542da96e588ca570ab71c33f06a63fb2b70d6470636195cb5e56df8bce183a2e7c1bb0b9d2326b6f8b7289af232426b56df85fa2aa2b6ec4f70b095b6e14b829d1ca55b662fb857aadab17d4307558da51a5632075c31b0c4618840758703018e5b52b6bc1390a315b56ad096d389824f62075c1e7019251d4075564fab964832b23d64f2c8e53fab67c2452d9d5b460e18386ad9f08e481d56cd907256eab65c131029552be7928ee4a0632014a574f1f9e3e40c29ebc1d327ae052ab58d6b110655a362f485d0ac9f0c6c32b865f2c9e094410887012bae570ab27d6472c434a34ac68ae12c4230fa613d68d28fa593c61f82eb184d5ace24684812035560e80e848d2075426e5a58b4505e62d4a7cacf9505d20bfc5ac4f9596e60b945ae4e83a59e0502439c103039d217e162909a8637591c18d4689858a221218dc6890636217c31195830e0221cc14d929905324a347ca827904f64a841dc800f003e3a0c09096b290e721cc57087012d93309c17896b9ad7e30faac1c6890636217c31186210e065ae414d92990532560ab63c13f07095b162da878aad87398c2408e68ad731a2418d885f2d7221ce34a8872ad831584aca4873ad7a21ca668ccd110a121ce439829b25320a64946958385aa094432d8ea7090e3ada439c6950c82563438096b52b061c2412881ff05aa089475a90c1006221cc660564398720c2456c4ec99d9212047575583844a3adcac196432cf5217e18d885f2d7f0e948d64005800a1b2ab5ec3a504ad560e12882d521861c3c8655335a44211d491d5255897a4fd2917d255090248ba85ac6a30d8e00164878917257e216c00281fc90bf0c6c3449335251a1c04141829b10be095c126865b05aa084485a95d72b05217e141829b052e4a3442f96bd0d2a0942b5ec24b05aa124c865485f8c42479486182d504a2196c42f96bba41611d49175335a66a5ae657096b780c62d4aac9c1bd0c294cd618d93352b260c6ab5ac4f109d62b62b29c47f24595806615830915a9564e1c4958d0e0218943fc87fd0d2a0e8c12896550422575cae186610086564c3c287dd2c02514461b88052ca55ace19d8e3ead63222c1b856af9f120cec8b7487f90fe214c0fe56ab83ae0fc448056a991da2292b46d47d2c9e2fa2b3dc0372c6e5582b3cc037012658de41181fcac0b054ca4e94baab0711d485c50cda80a106218dd647063506060c081a90305304e01d81fc86371a2418d8c129d231754ad34c13847258aca7f90cd2cf258dc5f4829705364a6414c8f952c0a59a460993131d2213fcac14c138cc20b5c4008437039e04b43808c130c162e5c56787f91682045406c8e3f180604942ad82710ada173caed84caac6f433432c963705360a64a79870f1d6d58deb3c90cd2c6e2afc59a81150cb21d4c09280db1c7a1c2471f41af835e05f2b3cd0cd29fe078498996258bfa5a32866d67b2c4a0a6c94c8299219a0ee4765833d1d055896b288b34a19b1894311829b25320a6413e8ecb003e0cf41948e829f2b0a5c14d82991d3d0c6ea7f91ad0d1208e4b3d94ff2c82433432c866106362fa414d82832cf22e5c5a081152c4a3e52b3cc62307fa5694b3c8efc8637433432c87412cf653fcb2086232d520a6c141830106360c0454a96ab2c6d0c6e1e8840b07fa2b44ad28ac5100a3bf43cb833b0f7a4a7c18d56a9a19a59ecb2096a92cc258dc32c96aaad5b16c4ad356ab822a2302b54c19b2d1b1e04a8550cdacf65904311968d219a2fa2b46d67b2c8259ec31196a9219b0a6c14196ab06a60cec866968d22ed5aae7cc8efd067a56941dc8f26ad535944b30567ba6be53fab1bd67b05f658dab3dcaad06022e22b15d6332cf62fa457082ed184d53fe49f962b17d253fc570569fa73a4cec16d569388d2033c16d5613a69e0164b09567f85fe0c04580560b85123eca3aacfdf067e3b52344c755235a1a22ac1cbfd071e2d02344c7550d12582c12682570cb6188cb4f95832cfe4a32ac1c2d5090e5a4a946d58305fe0c041748ae8a3534a348d48709234d5a8602a8220ac171a24b23893ea377582c8275191a32246ea72bd6a11cad40c68188edb067e3f92b49d69320495a9e03c968aad4b56941fe92d6ad474094b4dc2a11c9959ce150902eac6759cc18082e905f62b0249fd633127e0bfc1808ac6ad33031cad05695a07a0a84728567f8cb6188c07495992d3a59fc243969385123edab40c5ef0fb559f6b3e849109164072b3ed037090e4082a3ed47d05fe0ba417d8bf0acb31204727561f82ce0f3a3aad6470ea951f6b408c0d05ca2fda9a7c059043d4ac602a967c8eab1a243aa92b12d29) (ReplayFast.packedGroup 6 0x4645dc4c398bf6569a612c2891f692b6616a84fe942b53dca7a4a118ff21f7426087de8d8b0a6c1418efc89af259418089f6830307dc0fa81f92981017626b974509ae01740c096bf0d2e1ff4b8f86c489af01740c0869709ae4f6439089ff898203a2472c4f71ec920ee1f4936489af135c02e81812d7e1a5c37986f50dd21ff461096870d8a04642d6883b184a239409987870e9259dc4ff83992d9927fe0318ad691cb30941c483a3187253b40ed96b702961d6c41988dd2cae5bec56c483b8ffa16d4b9197328d8b017437986f101d627fcb9b41818302017437986f509ae20ecb7f8b4b2a321b14b22483b8302017437986f50de2135c3fe883b2c8a54640f385b52796532423288e500ce2f7c5ec8bdb2cca0e4c83682c5213123960f3958d070920ee0c0805d0de61bd4a8c86c58b6a1e0c232971089f31f543ab418189ae59440c0406f919a22aa02ed6c92e8a017202fc2391f4d01760378b532d921b1461f805d282230bc1c98131189a16b462395190b6a31443ad974111ca20eca6f95bb022e2eaa02ec06f16a65b240f3940f00de313426b86c5184e0e8c0f3972118a2311c23087fd2ba2575c61f8a1514225d443378703262a18cc35886a7073216b4112919b233e465484c877d00be017403a91a10c963fdc0fe8851101603c427c939123315d4636284d704ae309a362c06f2a0a1b12b8bc66f0d315b2603784d72c565b245704c3d803611a2612cc3d15ba0bc46125711abca570ab27d5c908f63c7a61ccc3915ae13b4b274ad995b25d0456e56f983ae0fa4218564f983e30e461e97111855572eae5964eadef12fcae156ed83ea0932b5bcc1b05e22b52b47c62d0c661c0a0d7c11507d2074c0d7843093ff1bcc37884d701d65c5c4ff82f113f927fe37986f109ae03acb8b93a905e227fab43cc3b18460bc456d5677adf22b8ab30c11703b60fc42ee8901035f229c4558837108606ba2d1d5d70b4558660de859eac030fa41e98b9e82770e0c1c0813b043d56360e480ec98435bdc54b493b913a0ed2445c3dd01b1141e283859e910f06ec21e47918bba24ea0c0d6ed166901be26b806f2cee135cac6806f2a0a5a1a037d58d2e8a5634a02958d29be135c037958d28220dc427584d700de590cb309619022e06021b8cc211871080e2da94b083030fdc09284191e8d01beac684d72a0a01bca6f96b680df5914a8283a12ea2580408a81d30262079421e9645071216b40a5806f10661f9c402888b06de5a3c18a83ff030101be08a81d30262079421e83d12c8a0e240a58833106a222c41f888711b2249403794052d1d0606ba98bdc80df4d943a285dd26e21f141ab85490302044c0be87ed0f221e4c35f8037088601bc1b8820327b2179c5f3575385de3072b00d7452c015d4660d82ef17b55d3e0208120ae9b1a9c3734c2185e63082ba4c60103495cee0fa81f907015ce63589598835f06bc0a556b797120bbc5cd568f97d60bbc61449098c124f443ca88ed1211598662082f3185152e6a8883e502a252e2b25c2f31735590e61182f31875580661182ef17c5563638284d72b1a5afcb1555ad81824f72a52c6fd2b59135e9a586f709ae5294570558f97560fc462a54a58dee135cb5b48938bf61f7a26bc4d72e8a135c2db96612d7e1bec37f870101d61ff4b2197390e961e241c483a32e6a5954b0094ed08ca5cec3ad85ab08c2595c815923711ca0cf444994a489af135c2d295192b1d2d465a785a716a1563eb3096bf2caa5984b5f84d70b5a592a26bd34b09ad51467ad84751ecd30b61cc958e89af5984b5f965526d251442fd860f28a203ac37f86fb2cc25afcb9c87490bf61fe43ef87012d6a590c3fe85b509ae1e0c092963b081e3ccc1c7968f2c020c7c1c044d78dd21ff43c383890746580461684d715ae2abc404958ea8a303ac37f86fb2cc25afcb9c974928a21dfc3be873308320494b1d8f231e6e0cb47a55451acc25afca28964b08320494b1d87451ea60facba5c3f717415d2637b86fb01d61b9c092963b11815d1e7c587091f115d162fa93d8ae8717d4afc44d7861202f426b8c3cae8304d4b2b558f83b6563ab9fc20f07460932b9ac5b32e69563e08a83e92b1d5cf61078250ae7730f41848adcae735c5c1849737940a281c31f57358a0e5cce2cf859b027a11a2b98c451089a166ab97c1f908a21cf431f572d9326265431f572b8bce184ab30c6f72cc24d2ca7f572986a24122b93c33f1fd15c9681684752045598698e9660ae471cc43c256618dee5944b3057218b6a1852b8fc5b70e961e12b8ec1f703ea589ab8dd63b169e046c5935719a55a1682b8bc96912ce18fab30d66116a55c1612090e4ad3b5c14b4e56d78b425b5c2cd571580fe09eab89d7132e2a0b941718c0eae2b31a417b8bf8ae2730a45f582eb18815c36925920508e648aa5c9c11917255c1614d970cacb75c14b2d57118182135e09a84d692771efc49d817cae1f1d147cc570da1860a0c81e570b82622feab84d70905ee0b8c5ac5709966e0b9459d44d788c21d6c26b5707911a0dbab82c2830536431ab66d6cd29d15c0e13d807f01c95c068d3919708e6461aae5d5cb244611e490056ff966a0bac5a25299848a08c411c8faa9caf4a6472b56fd822e06029ffc15d0be217422f9c5f327fd5bee61c82f118415be661482f11881))) (q (ReplayFast.packedGroup 6 0x22cabffc28d21454986930852f1f2d5fdebfb97ff1dd15fde29685451dbd4e8601e803f1db94d16bfb9345274149169228f170a7e3c1a922c5430a824422863c2eb060a31ca760d0c71d8148a6922848124516036a0690c2ac3b19e410e47118e2210d2427c6a5109e221294cd29910d15566aac8434989319e4b0e4b5196a216ac2d68c48a81b6034147940cb01b394414a8fbab0174a5c147929ab0130a541548fb4a81308fc7ed50c7a8123efc14a8e529d83431c760828d208d5d668d284932365248ebad97588e23248c3885807aab24fa2c02c53f08ad556649197baa4bf01d4aac4f818a4a14dc92f45238a7a14d42918f809f8b30d461f4fbd9f8a3edc2968fbca083410477185312099600e5fa8c0905e63052c00cf2d1e7e14b479a5073897a1f6a800c653227d3eae324926a848f40041238235047a3eaa800d0731f4208dc8005073847e08ac83951af8cf2087a8c4d1890a8a14bc8d75189a32614c48c457ff8a5e410aa77d4ef0a015ff6846828f22615fee89985451e1d5fe688491010a7a3c1a831c0410aaa4f22434d06310d23e72831c23f0456418abfbd3a10a62151487f501fa03e3b642989026af9f5f3cbfb90fcaf9f5f3cbfbc47b090e43eabfad05904563f22830d06104563f52bf9c491091643f2beed7dd22355fc6890828f21155fbe8868481225d5fb633797eb8cae1a62882d1052fd3447cbf3c48d21f94416249848722095f96ac6947f01da56f4b4b481b8096206abe2c3d72f895f8ebf18235047a3e9abf1d06f04563fe28d3d187091a469aaeac4652bae5efcbeb85c52ba95ede2438f5ea183430424997b6afc358a4249848d238558a6b1491c8a8130a3ca0457df85aa3eb2beec48722015f6e77081431ff94c5626d9314afb33d6c0a1918aafaf575cbdf80190a315f5615393f6afa7393423a8e4eaf131cf4bc454678d460a54038946701215f46326933eaf9f11d488550dda1b611d486e5695ad2a0a6c75b82992d295f1e7e982a71ce9424684897c6af9b122c882508f9fb2423c147913aaf97395c02e57b9a10e0a3c7e650899f9e0a3c844526da4da5ee4882846f222149b687e910b08e6447a848d26d21220a2c7ed57c9852249bc84857c7a10a43dc1478fca9bcb20246f293eaaf8b05446a657c3ae02121423c9184af833a7c854828d202d30d661a8bab07aa2efabdfc7fd0cee5cccba857bd9f0214b47ae4435901210d2bddc8090e254d169a28f0caf7311e424290faaf6f121c859471190121c42bdac92327d130d61f683d7186959ee146967aaf67099c0ad840107995ec63ca81530bb616fabd7c0ad2b41526e1ee92fb29364d92bd6c8892b655e5e06d8e92ad9b3ff419d914898d32be4b6683f718d15dae40086b104fe5dac03f81ce95f35e5c1848af8af5717ec26657a98b1e0502bd3c31503722274a8857a58dbe5be2bd1c1f705715e861fb8b0899db04c467653edaab60af29c4c1e327114a7e2ee93ec95672acc55a83e515f5315e94f944895cb315c572579f87ba0f7c5e34183822a060a559c3d907e22acabcec70f0e1a49aabcac34d1ef955ceab9979519315e6e0ed81d315695e661c491acaf2f2be41788c78af2b0bc4639579383a652e608a94b8af232c0458b82f315d55e3e204935eaef73cac8a0833b1fe55de6bbc8b0898af315c184977aaf1b03ecba7578b85e62ac2bc4c1070a315e1e23a9192af0b59c41a49783a41a11d49184c5798ae31f2634cbc5175f0bd45d74af999420bd46344ae595ea2b9457c4c5785ea315abc0c3eb07d22af22bcc5f50af15dfe0dd8612aefb260c1798972aef70bc462d4ae585e62b92bbccaf305e62c8abbbc1e30c295dd6225922a98cb3194bba8aec98cb319417a82f1193d3196632830918ed5dd658182f31639378ebba8de3153e0bcc54c577596e62aa41788b5caee711ec815457181fa15c2ba9d75323495dc68d2847b233552e618a94b8aedf2004439c0ff10e55db64048430aed70204bab57698c6218dc38157678cee11b2bb2d1e50e12478a7f7cee7067e3fbabb1c733064d5d8606484e2adf75bec64283dd17893c9e19e8f2680b7031402d507d809a012c83e45098a12167a925d24b092611ec91a566dacda1c3c3869264aebf05ccb3c56afad5e4112baed21d067a4572badc49509164722bacd1eb091a471ababc6b104fd48aeaee920508ea48aa925d24b090248aabaad205091a492aba9c1431ee95d4633b8464ae83079c3085737866e453ab97cca1178a0f946425723a3063cac19f9140ae3f12047cb5719ae625c62b88c3d307d20fac5e0558d837a5632b7cc1f70579060e1f496f928de060ab7fd06b058a425aa38c1d707d251c4b7c56fb87d20f4c5df56cdad920bcc5dac3e907d62ed2b64c3e907d62f5ab5bc8010ff259da03cc3cf082501de03c8077039d46568ca82e715950eee08183bb06455a5e0298468a19700441914fad8d6209ea7cdc2311f5a0a247cd50b9ad2e0a0c14d90cb090242e2b43c081039d59de9cc8222aca30a6c854547f837651fab24c0fd024157d6013802528464ea2a7bc13f2e5e0e1aa7ad5f5201a0a147dd54ed83ee07e4531961f148953260de9648a53f4a7ca9154c18db659328cfc01708d146660968386a32b2bac17c8bf4a1333b3c1448ee6a0db06eca004efd85360a6471f4bb9822a) (q (ReplayFast.packedGroup 6 0x2c8458d8b0515722a9c3b185ad0f120e24b304b1f963e018c5c24d0388a2618c27384e50a26146423184a7004a18fa656c60d194706fc30a4c81894e18fa586c167285d1836586860b0c1216d42db8def19021834ad58ca29903386c30586092b5632b2306cdef29c616dc2da8b0d0b4a124c22d8d350c16182471081bb037a06fc30681e90ba2173468187f70ff2145c3c184e507062de45e58c9119020e4cb304e21ae5637be2db85b51a6a181c3048cb31bde17ec3a28cba9c3717a4bbf968c9c2f2c542788cb49b9b1e943d4863e9b6b1bd42724b0d8b6a37342528db50c12182c9ec8b7900c62c32706c0c909cd37366da85b51bdd340e70d853f0a863734a9a8d029bdf181c30493d91bab2c6c0318b829ba3618c2894db58c16181c30485b5096e12d42f38cab1b6a32e42789615163536d630386090c164b746554c9d887632726d4c00f2b0d366e33887670c7d357e022855908b934be47d85e0999f010c22e449f8c16181c03a86a5093d242e161954e88b734d4667865b0cbe116c2498e2088b7196c2498d2f0cbe1894311864108b2116c48584af1c36177c70683532a76340a485cdef0d42126c45f92c3102a23ec487890b1b6a37447068d9b1c3613243da8d1d25a2150c140828f1a06357c9cd93ef2b49366e6d48d9a9ba3181c30487250bbe33d42818e1b0a6203c4aba8d029b8f1a8424d92b70d8523d624d88f51a3936f63b187849b370d4c6cd4da986a60d3c68181991b69366e9e48d0292170a944854cc98e8a33226c3c6a327ed34fe0ca978c999f333c69a449d8c16181c24e4d1d8c0e375267ac6070c121c9427d4ccf890e333c2498dcc999f121c667847b1b79177e30386090e4a14a42ef95b709f5177e30387b50a52177a667c4871a3a33d42438e171b8e195c6e88d1d1a7e36a46674d3f80621c94303860901ba0a9c69f885110b2234c41285030012024269fccc106920cf4112822b1b36361c99c8d3e9b530d3c6d481952e9e03ec19e8d869c2f121c68e8e170922372270bc625272633d61a98cf49b4b181c304852d0e4a369447f4dd58f6a177a6d2d39709f5126e30586070d42126a24ec073093934d624984911c4a385c6ea8d0b1a6a1e0c1a38da49b1705cc6c580f2b10f05cc2f040f38c0e182407984fcb10b127447ad2c311e937562498487092238946ea931b1c2d60d6302983489431a842504cff8caa33fa427c1f1109d620e3a4874f294962062138765100561fe37b9822b0f30164c3c587d8d221a2c31f587b8dea184cc38c1bf09cd591eb238299050639b2b92d277044542cec388353067a3c72856d0ad090242ca761c6f730de1c7a755cec309023aaab59d6b32e4961e633f8468b0ef1dac2d0587588fe3c7ac39c3c1297d61c676c833f1fc5618637b92d930c20b72c37d869268561b6a2c8324b0d73b4419f8fc6b0d31e0c8d6586785ba4b240678220b0cb005c065822125b1618e39c873510056186065827c821f043c034487fa71e19ccb4b805925b10c3643f830cb0bf19d4110549b862a526ac2ec72f0e5a200ac2dc1d507f2022c0bf58598f460f3ac2bc3ef0865615608e811f27754ee606093b89b4336840e752f38dde08044964585822e16a40a592f30b09614e36e8720b0a31d843af863eb09f1bac2778712b09b17dc307584b861210d2c24c6f50e3d20e641c8434b08f389c19f8e46b08b1d243c252f9a5f245222cac59500ae11aac21c7630b415f360219546af2318ac3198519003211a25fbd7cd225e12348804ac195822fdc56782f1181955ceab99790af9b1254be658418d5612b2c1fc4652ea260f633d8802a7db4fb426557878992555c2624bf1af0e4682560cbf106120bcc5604bf197e20bd4563581ba9120b843809750aff70774c03567f83ba10ca411c8231a6d4a3e0ee8809285210ca56dcadb2cfe0c2417e8c4c95b72b6c5804c33a51e0f9c1e98c32a51f4a3c61d4adb962e0bfc56d567f987659fc64c5261a4c2488abfcd81b2ff65fe261ec631187960ee3169696a48b491488191390a8a3c42c1cc6210c561b9ac1bc4ef2a51014e235805309c960d620686e50fc560ce2039354b0631aa4373582f8ff21c6ac16c5ff0fc55ab62fb96acb05702d40d25829810a0afac13d27921dd53463fc871c83571a44345932883530b941ea825b10121bb40d482cd035606c4a6841a990ea4ccc44b88a3076e06a49f4582590ca5174466887ab0471a5c38f58218ce61a62c0fc6a9268d607611c8cc0a46f499c2409236afa305cc0bb8f04af831134be057c39fb23f4c23c8fceae032e3c60783e518012f5e1ec8bd6a33b5c04be1918f08de46729e9c2e927a54a5e72b929698931ac46245063832e418abcdc6bb2fa15b1e0ec979a8a0f1d9c283568d8f425a32a18c6ef286114463b385109983193c66045f38f4217caa50c76f2d8d4d3e33f934e9aa7182ca5042938526354ab09c6792c255fb638b97ecaf8319dc31f529ba4de5f0294bd29730164a6c1468e7cb01b19bca06c65b0d313adea06980d1d6e0a3481e45c58b8a05a2c0dd7f90a7214ec78b526fa4de6024725828f1cc160261539808a9ef53dc973522da45a47e423e9208a45b1224238922cb03311c424484832459605e3378702b02b3e94907853b0a423e12c09d0151d3a0a348535811a70e1312c07c5df11f2) (ReplayFast.packedGroup 6 0xcfc7ee41b5aa0a2cfc0da825903ca108c1248b812b5e2d3c0fd82af16fe0bec16880c72c4e10fc9aa82df16c60ffc00c82ab06463f1a168d505167e09245c095af169e07ec9b48b2f07e606d412c81e516b6096c5b583ff27164eac21c815f07420c9c5b1862d040208747d142afab5e2d3c0da825926aa4f841ff8b5b04b62daa124c1e504922d3c9aa83fb087e2dac5b1831526d22cbc1fb81510f2e0ed444a8931169e4f6c0da8259015a0abc5bf8805275a548a157c0ad0dbe0af2124d505167e06d412c81e503f60abc5bf964527c2374c21f838916b62d8c10082d116ee4ee443b886104921a0c1b5886885a30794a0342afaa0a2cfc0fd9369165e0fdc0f286c105f659141d08b6306da24dc43882af010a0b4410087f286db2d8c1c48b3f05f61b044029369165e0fdc9ed81b504b2079421195230f8252ec5b587ed0f1e2df40b383cf062624446e48b0d16b608041b6888f10f24ee42528b768fe70bec3608931126e4ccc43893b9055e2ddc0429340836b079421f81b48557079418a82ab16d506d60da940517010aae1ff843c836b0aac5a78b6303ca4da4597950526aa4c4c59f83fb07122daca2483151132226c4468879036a02b4168c1a716b50aae1688b7f05560bec6e742ab96c60b445bf9505167e1b049b48b2f07f220140f2838d03f60aac437886b10e222349998895126e51245b593db0f821fb495d8b5b087a4da459783f9100a1b049ed94bb16fa07949898125167e07ec14087b108461fccb418dc9077261aa3f9cb3f26d22cbc1fc8da729e21e0474842d1aa0a0b445a78b3f03f62cfc1688b4f1baa2d8c98e8b5b04023e741b5d61d258a1c7a168d64507124d545b19369165e0fec5b59449062a226444d888d10f2541459f8dc5036b08041b5836d036a1fcc1684dd5a63a374e5ad82e31b9f541459f4dc9818e589c96481cf0dfe5a826e2cec316b536fe310862d0ead369e17d8fdc9b0b09dc6b7c07f2d0d354611e90589a6b0e84693c7650f15348e0ea94349a374624c004d038d2e1c82679c68f0d2a18fa116c22d197d334674181ce999b1314c2084cc995f42cc8b0833b1ec5053e0a780928c8f1934323865124d5185ea58934f2941180e3b283828bc74ea438d42619ade2c44118804b199a128c6c285e31b9e185c6a886a3195e180c1408d1b0c9e00c40fe8851257e217413083150415333630b86030bc6523a65cc0db0121185e6b78617199a036c65c8d6f1622089c68d4cc38c9e32546604cb98c2e333421484252ab636fc30182810bc6373c68d8cc1006e306eb1c88588c2f346c68286171b4d180e2f184250c064e1c6a284c68c07178c6e78d6f084a109c2148d51195e0a2460e8c1b0c0652cc66146039972369c21384291836109460e8cf30c06330e18a8d848c071fec21284270852108ca968d611b8a374c208840f0a621f6c3018c22997310a42128c1d0846307c3fd83d107b20eac6148d851ac21f722f1cd6f084a10a421185e3197234346a88caf050a307c1e98c1c9977007c00781209973346c2f18425085232e46a886ad04fe007c6918425084e0c8a65ccd1b07a2096415c8617810a349a2f1cd6f1622369c6598d51195e012c11885e305020adc66695850c2e346a2f1cda71a36178c6e98cc3084a109ca59956c99670acc6864caf96220b146a84cadafa238b40ba8e72995707c4038880a993b0e3c5724c938ea21e12648ca9b062a2a7230bc071041b324430c8617041a098a648c1fd1902214430d92bf04c5320666881fc989f2d0408a8b96979b5eb444c4bcba69e034cc3c4b7b8bae24f25bcc5d926ca506c49e47f1837a4c4a3f5c7630b351cb647688de88c71d4c3a5863e88b710a437f8802836f4ea438f41ad8c12181c3058463035a06dc2da8caa836f06b42da85e727ea06b42d284630c1606dc3f5860919224da45bc8c2d179506ce3398464835b5b7c22d8cad08c61fc43058607036606b43f5860f0ad232949a18c930e8217ec2fe8caf179a1cb45bd4bd58bd2183a5c2d49d0f7d2c6e0f284388c1b17d4ba04463963617d430684630c0e1824ad58cb28c1b16d4ad58b1b170a18542fa81bd01ae118c22d86071c2e1bd43068c80970b2c6c22d8b850ad2157c6564b8588c6181c2da95192b562c5258dcb1b170716d43074b1b8c1e118c30386092b5616dc65941838732060a231d5ab08c51cb61f8872c88c7118c303860917062c6ca8c8b849637181c23186091706116c3a087f1036606b43f587810efa313c58d9369280a2f5465d872d07a20fc464e4c4f88c6116c3a087f10c0e06cc0d687eb0c1213c465c93690dea1c645ea86db19761b7c39683f9189d118e23181bf2e4132063b1845b0b3e1464008944519592c3e98984128e5b1774a4b929e88c716d422d95ab08c61ff43968731161d1cb63fe86f90a3a116cb6b8cad0cc2117400997c088c7147422d84e509ce18342318cad089e198422e801319011836c2e87310e5a072c2cf445b8c1a5b7c22d450d8a1a1d9cb994cad8922121c6e4445b8c1a181c304845b0c2a079c6ea4b8580c62c6a58fc6150ec6586222dc7630c1a116c587d5930b3d2c162fd860e88b71834b6a860d2a3218343078cad0c1a116c30586070c2a07045828b1f16f6018c5874b1f8dea340a582c5fb0bfa181c70b8b1f0c1a4d0c303860909e2))))) (q (q (q (ReplayFast.packedGroup 6 0x9c22580150d761b7c2608a0707f2022cc2d883d108623ac49c85bf0f86048c298852d1c69504e9b480230896005422784c3098a1b7c05b479182361d143c849178b6a16722b9c1210ae51d0e1f281510f2e107440286eb09de02f430585dd122e504c5c2883d0d7e225446289050e8651249fe95a90cd2213ab79c1bf0c255b7e94f89a4adb725d403189a4ad0f1d8c2da9730ad070f94a9156398e02113422780d309d1589e37a84e0ac330574a5552c781a64b1ab0bc34f1fd158169759305020604aaadbc3a10875561e1d08765070606f421f55858c4218b434585e2aaeb1d941c093c10275144e39c8512aadb5b6c8085545a54a52a2a9dd1ab207e0d048f3552fa04e464c1a38f62a9ef3d4480b94f186a647daa77d4ef069e336aa77d4ef1dd20ce476954ef866e0d447f847cd8f9a200aa71c1e5087d533ec31851887875a0c1e19366a93b556c265524fa40a493c2a28f74a92f3df42979248a1671ad41e0827e995f42cc6574bfb87320e3c5fd548f8d4e1aa4401548193ca258c17889dca86b2cdc17a8a949c17382c21e542f8ede53da2dec8a10b794e0e9c18307060a2a7aa0dc7310ead501e7c68ee1067a3c8a9fbc349068247ba9d6c6e30daa18fa650cb23060632829cdc30516014e5e9be863f0d5a4b22647d6e702362cc25ebd39716812efe35386ad27c51366b9784d9177e0fc464744d987ae2f5a037c06f09b14b3ec39880295772aec1788bb2a56b041c97348859b724ad44424b6596ca0e3c967539795520c0c5b95383952a2cec1848b40a70304e473553778e621462284c7630a114d963fe878aa6831d243a7863ea673101c9c152d1a5a21c3cb0b52d1a4121c3491052cf87162dca95dd2a505c149ae58b926b182949e6a4092791e8214e47a952798a7614f48e6526b86063262934c30706123022922c3f7190d462693c9764a18f04e42cf4c7d8ff20b725b2cb65073231f285acf630a6a3d72741ce831f1614e47cc4e838a76151493446678cf61d8c236426385120b143518667000e098a64ecc9d1bc539f63b283869cd71d8c2cf4e259ebe14f49114e21a18e318c1778c989c2f385c17682eb1601385e631830315d5385617092d91c2703acba64e118ada56526e9c6ad1ba537de06f95609a7b0acca654b078c6634f2493c927160e37da705c1bf05c12c1e17682eb160d37de578830318cd37be83882c5213937a6160807b05752dc60da8b709bab1ff438f4dd3aac609e403f82e084bf4ddc12f4dcfa60a4bd26e4c0c705c136d60648db49b8b1b6c38e4db18d5a0ad4ad24da78b6a54626d0c6db278d363e1e893811cd65f22497c3d1125e0a5cb07492f925e3f6c1518e7c9b0f361c55f8067152d361e0328063166935e63b796f29ab3435c19d8f16995f32bc81345c38b865e2269ec26b25b533f62a98cfc9a531a44c284d0584424b1402892c899fb1cc42e1851899e30cf41a783531e35336e66d833b069a456266dcf53066a3ca25c0c20f05c12c3695b84a096130f5c9f5491782a20f940bf46cb8bb6581218bc6230c661d5a0f7c1ef15a20c2460741ef860a0c1c584400583de384c69483171b62001466d8d051ab22c446fb8d790ba30a3c3278227058a1c3485a40059af207bc7098d29054e00dc0028b11084a10a41138cc110a2216495f8825165e3564aad80951bd107be0e081ef0c21001618b8db1084a108c0b58413081e00143728e12800b108c18b8db1084a05ac207828108261ec458885d11a52193c3658cdb1a0a35646bc82c5044e0012365cd290c9e2c342118425062e36c40b584130ba2384420782810f62072c0e681c1038e109c0b986cb19fa245ca59885b1b1e33041978cf11b412df62b78124961b108c18b8db1084a05ac20987d716192cbe16295ea8ba3109421486a30d423564aad8de8862f174418b8cfd066e35846c74823ae225e7c5dd45d1862e33f41a88e1483df07bc25d8260862f34a4212842729660cd46c741ef83de384c22983171046336c2e88204904707bc70983171966356458687d51a5200fc588842508460a34209816b1af2208c67f43179a520c5c6c783351b612c365868e14920714fcaff45d1884a108c15b8d3c88870664aa24317884a109c6b08e1506a652cc67e41ef884a109c5868e1503de34e46c741ef83de34a2104c5c32a5d07be0f7808508a608142e88d59051e00fc32681cb084a07340e081c708460cd41978db11b4206542098cf10f62361c0fe41ef8ba23564351864d08862c4466d8039052a01c4104816b1a6e07bc40f42098ba2356466d8d29066a36c4038829500721a8c326844316222cbc0f7d2bf19ba57ac0f78319062e240c104880a965f1094211890f0c3e1ec420945d18ba236c419a8d288ba310a4212955b161a385435d84531a0a174459787d70995174621484252ab634142e881c1038e17f40cf4b2f884a108c20945d19bd22c3470a87fb038e32f42e88e112a5e382c2dd852729dd2c366948425084e0d4c19e8cfd2966363a1d8d4cf076124dea2c832a911f031cad08877a7b2130438e48718a3a0494922475d80161d72437c30909de601a435c0c72f5d21a6967812690c32c441188d108fe7201c0a985db1a991f0605e983686db019455142d18fda0ed20dac1b5154607a4a818065167d0abe17380bb01c50aae204843a8493) (ReplayFast.packedGroup 6 0x3d1a4ccc1f903ee1eb41e7499583ae07544b94991924e2b024aed26b24d225724b2c4ef06120c1c603495da7362b2a499c8091be5245e9c18bd6907311d424091c88c7300543a587532a3918d6a14984a889b076c41c95ba88970fdc3ca8790804f11bc78f401d874a1a5c1274015802a113400e844b08ea11ec8c34015802a245c3c180268c5f0ac4c39444d803a112c2269185090e465a313c69704ad05ee36f82ba803b0074225844d2f9d009e225844d2b8500764d683890c72189c31a862f004e00740bd9645087625744cc89e905da0b9c4d989912e5a1a5c1fd825512ca4a22013c933004e26b41818990926724cc4d6895c926726b4013893313220bac4cc4933804e26b42208991060a26ca013c027135a265417f82e5136661fc4cc4027935a0e2400a86390c4e245c013838b1332267417987651366287c34b85b7140d009e4d683890c72009c1c5899d041e24cc4d24a1f8d2e1e1a503d8530ead27ee1158d5093ef1fe43ef49cf891a42da20dc41b02a633ba4d6c399135926ee3b28384935b0e244dd472d935a1cb45bd49ad89ee5baa4d5cecf1dee0cf477f490787fa268218dc31b21063f241468e7091330f949d944518dde241a00ac5a5089a114400a859d037a26ac308486fae0e22622d3c525242115ce375886e802b26ac2d2950b13561694013844b002a11442b985a7139e18d431786270c7226b44d58027089600542288a7d0246045c9398f5d0c7b147c7ac45a7935616944fb863d0b4d27de4d585a52a15123e24791fc93e70b0415e83fb04fd27b640482f30e2927a618482f5003a26624d5c9e90bea169e2d585a7135527a64f485a519a527a62fa8a7d0c72189c31a862f0b5a26b24f1c3f1297a51bca7449db8eca1e224ebc1d702a605f24e3c795100e1efa4ddd1ad02f526deb2d97fd1fa926a64d48e67053242324d4c283051a39da4d2c765070126860ad83c6931b474c23991ea93135c3423784852469261630486070a05260632a8d7092f70d3c1a68f8c92eb4bdc8a449698062193c64a81fc92670ca4133948a922f1134bba48ef84723ea2472c65503f9223e3fb878891173e34297925c90930a8404285bf8d76602a0bdd6db02f65014536444f8b4a60520bdc17b26d2271a0bdc16b003a287c226844f02f629a4b438a61109229742ee888b14ca16fc9e8897511de232cbb095ad14b5222e0b5884914ba5a1c5308027002a1134ad585e714b62694091811708c23da2424c5b70bea18f22dfc1530c0e075400e8a1f01761bb44028421089a113c22893d109ee242447788ed27fa212443c88cb07ca16049ae95a9244e0fe4499417b803a287c210844b089a113c228888b14b6269430580c103a6223c4ba94130baa179c2df85f514ca131c52e8153010a045c0bd883d11d6205c9e881311461223e4d2888b14b605ac0138015089a11449ec95192e8a179c2da8a5d02462994530811708c22392445c44d089e589a011c0ad0571007600e80c708825ebc01144418dee223a011c01d0882008c98e8419140e113c4e38a6d07ee58e452d86270c6a113453486e70d82475c8ee84d123c91106b0d801c8047501400ed6db003a008c2fe8440910f33c466d444188825afc4dd80611319174e05b929680475b6c00e84410baa58e431c8027089a11440ea85d300465134443888b065225a44b28a35145a182c05e83df022a10740a8817d107a205c0968133122e28ea4b4d5871485222e4438023289a1104b1c80270c720d64195816b12d229e44458a5692d307542ea89691492182c05e83f712e2054c2f38a5092e304c420f9419297925a60ea85d52971221e2209639110e02f44d44887804651342208887133a259631c802712c30ca4ac34887ac722584a26888702a226824b0c60b1351221ea26841f03aa26dc4d097a70c72189c31a862f089a11440968135122e26b2011cec302d6008c00a80b70c4e18d4225844f0dce131a2e9c5fb0039110676184410ba617f44b045d392d24d7c0118635002a05ac05b85d313120ffc3ec827d252d174e00a816b12d2261431c80270c4e18d43d886c10bea1b9c4bd81290eae046cb874441a6be0f4476189852a125134204896112e226240a88441100a17d44bd879103a6257226bc6c12a45110622784510f1e1e5c3cd89891302102444385d2803b5b6c00e81e92a0625740338964803b5b6c220935b03c2540c9b19619085218e400e86350c5e135c37b950925421ebcc30822106f30de440144d7aa12586431386350896113c37384d7099618e40118635002a4d7c1fe968b0f5e275a26bc6270c6a1b9c227845113ee27ec4f989db09ae1b0488b91290b7644da220c4412db518f6013844b002a11442b94441a892008c00a80b70c7a5afc0ea944d05020214b1c82c30c72009c31a844126be3b0cad382b108124b840b487af13ae27a44f189f713f61d0c4f6463dad7e3b0c31e54498896113c262463d9376189c31791ad07421a6431e929893db16dc4f649d7803a189c31791ad03d21a6494c82212562275a970c44f08a252ac2e581c50ff24b22826d04d1fd60ccc7ff49d786f24b82445c60b062a275c0138015136e0484098811511163c029fec8f3108a5b7a457d3fd28d622ba669c7632e6128c65188cd314c116fe2fd8a6d0bce29943ca9369138e054c2fa8a5d0baa)) (q (ReplayFast.packedGroup 6 0x7d494c45d3850200840fb80130ba524f605a96f892131b9c94b43af875e0d8c1b2935691e7616420748459fce3fe41988edc8f8725cc4b783d712bd1d0e1ec8a028c6b077440486348e5b1cb44de83d714051cb61ea83ed13851c2e032806712b1168e5028a6b07c629122c0c5f50ae716dc307441f83ba15ca0c0c3d92cfd05ee0bd81f503ee0b6c0c085fd2de506060bd81f703ea0b6c0df861302f65c74a9381f5295207dc98f82db017206fc3fe818126fe07e40e287f9079e0724374863b004a006c01080130baa18542d294010bce14642d1890912d61f0c04280b709820a0415d83d1083e29ec5458a4d12a627343a18a88883f05eca9381f503ee4c7c16d81bf0ffa06049bf81f9038a1fe41e786e90b02293c20f89c28b030a04305817b2a4e07d40fb931f05b602e40df87fd03024dfc374841d0e5a27545488a41151e07540a884ef0b021d6c09a879b105a1c2c9ab472d883a182c0bd95270ffa06040fb81f505b602e4374931f0f2e1cb453f8a83139628dc0aa880503aa527a396c17b2a4e1ff40c081f503ee4c7c396895513a22a343a1c1d50e851cb649e872d02aa23cc4e088452a3d25ae4c3896d12de25fc4bc872d12f9242653b8a3314de29c4523872d14e51f0e3e189091382270c4e889cb0e5a2752484c96b149e107e5158a4b14a6295420f875b100a24224b5c6290c6e07dc4b586bb0dce0ae41e88581147e2a34548872d150516060ea8581150a2de4547458182a210740ea860b0f2e2014b418939126223340dc89050b0256a24b5c1f7252e5be45078a171402282c396c75b0e591f0e53d8a8b149a27345448a870f2a0f94402815103aa1e422d1c7fd0b4505ee0bd85a5160a265a0bdca1d137e1f0c4cb89e302f627f4a02896b0116288451384f11ce928864cb940512d617ec4f1817b13fa006c314863103ee004c36d97ab1d6e3b0422e84ed0b622884235987a943b4f9c4cb47c3932e278c0bd89fd0f8628740fb82ff1cae1b6c5134997a6d228a4528899693c7265c0bd87c326d228944f18999082928960bd801300424da4a0280b693c728a4512936913c626fa560d7ff1d35277619d8178932f27740bd89fd03ee286c4cb909115820a0cb284ac183ee29b66129016943707dc50d8a5d14d3392c1438fb494bb0a0c14c8e60943707dca6c49dd82f627f43e183e71439265e4cb9369137d265e0bd8021002605acb6980b682f707dc4cb89dd02f51b2e0fb82bb05721aec04286ca93bb29b45148a6926d226fc50c8a1b02a2265c36f83d10f8628740eb96f9010a02b44b58ac113ba0c0c21688ab108629740bc4ac1932e29f636f8d0294db4da43d88a6c94f31aecb7c4a6d945229464df87c30826278c4cc8a24944720fc452842c932f29445118997306a26fa530c1f923e6404c19e9154932f29743e18a1d07d2075c513880914d210c445188951446286450d8151132e0ed43c78a60943307e40fb84032755265e3e18a1d07d2075c513880914d210c4455884303f207d49da83150baa286453087f7070e04b40de8611132e16946164a618f8628741f481d7144e202453484311156210c9da85d5144629447074a5b8f421f7a511ca510f8628745148a23137e0fc453088ab1146210c44a89e3144a266450d84132a2229b4085833f14b5278e3e18a1d02a6176c4f1899694db1f0c50e83f103ae05440bc80852f4529a63e18a1d0732265a511c0b514d222944928a2914ae286c51387970f8628741ec80250026078c2fc8a230e8a53ac9b88a250baa0574ae24a6994c228a2532c0b52f4529465288a290e821f0c50e863b03f218a40fa875707d617e42db89bf14c2228c4528895124a271c51289990bca286c3089511062a06f473e8a18938f176c4e34a618f862874a74899694af07e40fb8401134129465138a57137e292420187d5143605443e18a1d14a220244cb8a61010a5be2530c7c3143a075c08a8179107e2294a734a57881a2922528c7c3143a07e40fb83d127560f4c50d4a4983ee1b9415d490783ea416a3f8c3a103f207d43f8837e804707dc01147c3920e26fc3e1896b14920e944cb806113b929264839363137d1f0ea82983313fa59144ee81fb0f86286c0fc81f50742286418a8f9f04623f1a1b7c34920990b46168836e920f05ac0128013132e04843e18a1b03f207d448383a1074a28644ee8315022a3b4c77682271e01241e0fc81f5134a28641c78315022a3c6226bc80509ad1f0e0fc81f7120e26fc31d86290f864eac1e38a29037607141fb8a4914ae296c3ab8a5114bb04544cb4a5b83f2336c80c4a5183f207dc48387c327560f1c0dd81c514ae28a44df83f7133228942ed8a5094af108c00992d294a317d47a64a49937e0fdc0fc80250026265c090811519e23b5a3e1c1f903ee241c4df8999144a054c012801307a20ffc1fd8a2913fa176c3ca8997024252f408a8843127257ec3e14a438bea26ae2db85748f8728a431d81f90c5207dc51187570e8a26ac774828f0f8526660b389988f8b1f143f287c2909711844254a3b87960f1c35a9598946b1dcc401488b8ffa1e12340c7610d01113e9078fa5089e222a518c8071bc210ba4d9c9b3245528b694190f8943f00543d387ab30f9281e4f0806512dd27a64af8065137126ce23f8491091647e24d6ccad1cf1267674d91e102e6) (q (ReplayFast.packedGroup 6 0xd9e9af836707ae0f841658a0486cf07e40fb802327564d7c52282cb0e590b9632788628597292401142ad87c2286a011c0210026008c14082cb26d225f49ed82ac859305ec17282e712e50ab60bd802326be0f241648a4505ca0ab416585fd21e50b26165802302f607dc12d90a50592168c85442c983ee008c165817b04b63ed414d86ca855b0f24165802326be05ec0fb82ad138a270c1729460855b0d9c1e482cb0592008c9af817b03ee0ab4522825b02a2512c7da90a5113a226c44a884310f224c4c2d84d712e6299c9518a5910ca0a6c52e84c121510ab61b382cb0592008c0bd82e528a6228c4529333112a21b4a2582ad0b820a3c2f390128b83008c0bd82e50592514c45289250b820b2c16487c50e8229822e0c02302f60b940fb909100460b2c2d1c4c114350ab61b383c90596008c140817b0c5218dc0fb90a510ca291c2d190a9055a1b9c95189ca8b470f241648023050200840fb80130d8249bc52980b7096e36d21b3c3c905960b24011935f02f607dc2e0874326be008c16482cb079217040bd81f70e22291412d8a0b214a0d9c26085a28b8305ec4e289d113860b943ca825b29ae05540d4889d113622544e988a110f2228c2e088650302125c6da89c88e87298c527880705ca096c62b97c5054e3ed2388c15305960b24011817b03ee201c17281d71a9a60246ec46cb8d7642421e4c1f70596008c0fa8367079228742d1c2cb004607dc2d18fb521520a6c84845a382f6008c0fb82c521210f260fc81f7078e0eb60dd947486cf0b2c50d802285970b24011828126be07e40fb83ef07f2168c4d089c48593008c9af81f903ee29ac16483d507da29544d089d48593008c0bd935f14d60b940fb82c913f20b2c1008a411442518452a42cb804605ec9af8a6b05ca241a164c02302f607e40fb82c914aa096c84a831506cd0b26011817b26be29ac17281f7210a0b2c1c4935f14d6008c0bd82e503f207dc1e3815b13aa075c21688ab13322a3c3038a21148205349af8a6b13aa075c0bd8421004a07d400989b5024204c408a81b905923bba165c02302f64d7c53582e503f207dc1d6825b14aa26641e38a2102b62a3c0a68a4113aa181c0eb838b059622ac21643ad83f207d40fb9055212a425c1ad8367885e29021b2c5db29790d8e3c787950f2e53b2165c17b084207e40fa81f707164504835909706c60b240dc42c791464ccc455842101760774496836903710606403967f28a6257a011c02303020b1c50b836503ea0fac16583670efe09421b2c181058e285c403802302f610840fc81f51bae1a0c4c981db134a1a5c5008a1307261bb41798435075a1c4482c8d69219e228c3d9836512090b1e0118181058e5bb21d6c17b03ea07dcb7f90d8858f009400982c714ca27541f48121136a04541e4436782f607d40fb83ac858f5e8c05a82c685970b2c0bd81f903ea07dc3a142c787120fac1b381d7100e1b2c16581f705765e8c0bd81f903ea0b1c3a1d283067a3ed41628fa2858f5aac4528925100e1aec16387bc879305ec0fa81f71e0a3be41628eee86cf0fac1658807071207dc15d86bb2f460e8c4e08367062a24044e188a5133224944e88a2729750d9e0ee81db12b202a44c542c7810a07e40fb878f0f2e0f2452780ad0dbe56ac4b78a530f82291a0c0c02326be07e40fb8a6b140a5e8c0c08367148a26641e38a2114ae298c0a68a2f0c0e1d0c9af89c502f600940fa8013134604840e9811512e23c141638eee8e87176c05a89c4885f07e40fa842e86cf4d7c0fc81f506ce28bc217c3a313490eb687c9077058a42aa1b3c315059705ec0fc81f503ee425486882c520cd08a60d68dae83034d7c50289f126be28145358a5707ee2712011d35f13c6008c5358a4507be4d7c4f281f5030208a411c8fa2845305ec0fb82c5044e3ed20c0d35f132e2792011c2cb004605ec0c082eb13c64d7c31d86290c6e07d43188a1714061d0c403905b1ada3f2c114842f1156228c51581db2e590b2e0bd818105d6278c9af82cb142e280c4b38743100e0774b3f8d6d14610b2e0bd82eb26be5e8c4cb80b52bed06064f1935f02f6108416181f903ea07dc4fc89d913c228a440380232902258c82d8d6d210a434405d81dd03020b2c1d688ab114606e4a95812d06ce1d641c389de8e871d0c5024a319156228c515c17b084207e40fa81f720b64214868820105960b241d68a012a5606e43ac9198945327e41ec89e093e32994afb49e393c627e45108a4103f207dc1e3815b13aa05ec100935f14d60bac0fa83e920b5278e0fc81f7078e056c9af89e313e20fac4e24a25807234da4f8c3f713c74d7c0bd89e3144a08044f889d893c707e40fb83c702b60f243c78a21133205ec5178a01147a277c4e082eb03ae176c4f14a2583ea3e8c0fc906703ee0f1c0ad83c90f1e28844cc935f144a27c41c683a720d527c60fc81f7078e056c4cc89e513e226e440381d70d95278e3f989e32881289e0fc81f7078e06ec9c64a2582f657c450289d9141e26f41c885db067a28c2510c1f903ea07dc1e483c70fee5b4250ed0551f460a3c83a4a0b82f607d40fb825b07c641524fec3a50875278e35d98289397270c045896e937f18a43188698932f07d47e5822b20b525f605b8a1a92d7021453c495592aa280c1f989c292ab0f6c1ee89bc92a7) (ReplayFast.packedGroup 6 0x29ac202840d148a281412d982510ca125c43a85f3112e502c53142cd85da46b41d289f481c7038c4c180631361038e9b481f91b3e038c15690d31fa60cec78540e381c600840098a7d016e008c0bd81f71496259c02e82f10e3a5ba450240e382f60b0c01180e3140210246e1948105d625ca071c1f520be008c07186dd080605ec6e680bb084226e44f389e103aa182c3778151105a17ec264898f092e0b346a9482d9b9a26e40ea817b01761084042882d059a263a071c17b1b9a02ec01183d103f200840fb8013016e375c4dc89e713b2075404580e3105220ac999883f10ca096c4f089ddb0b2053472289dd1cdd375e0fa905e9b9b07d482f89629b3f4da46cf4dc382f60b0c17694809b7716043ab4d9f8c5218ec6cf87570b6e006c31884690c1e15a44d94dafa6f63a942388eac9b3f07e415695c89b374ccc14a886494eb13b453a4d8da7a625ba27cc65d09f135de32c87569ae3195c3734d6d80ae574a6b4c08b05fa4f92041c0830d6e09ea5e6cbcd296d0cfe80c833f1fc1355e9a78d51a59661e260dc29901b600c460d981c9a9b486c243924c80b7016c0144d438ffa1e1a694c5e50b6218440de81a09a4b011407e8559024d33fe3988557272133e633a81f50cb233ce971985d19e31ad431f4cef8cee60f200ac015272d336e00a934099af00549d64cd3802a5612656c0152959325600a8d28960f00545834c57802a33ca231c01508c5309600a8dcc97af00546cd45e3802a178a0dbc015036d2dee00a985482b300540ac41ab802a06aa5bcc01530a12c7e00a943295230054c414a8d802a61f2545c01529492a2600a95e0950f0054aec474d802a1d32542c01529252a0e00a951294ff0054a8e4a7b802a4bf253cc01526f929c600a94e094cf0054a36409b802a026a532c01520b9298600a93a894af005496d4921802a248252ac0152699294e00a932894a300549554a4f802a4ab2014c015005118fe00a863e8f8b0fc4b55943d0f8922362f595a685a3229c451888d112a0b42525ca4b0506510a525cfbb050e394251bca372521292671583531cd92906c238e58947f1ed43644a3d85aa0af4be54a3985320a6c7534a3785320a6c765424984923f1a519c77f12a528c6200812094571fe438f4a2983f207d473e4635861218d2513c309251d271e1f889c693db1bb44f64a2187a253ba3f9c3f10fe51436316850c943b00fc67f4a1b85da4bca3dec7670f79239601f88e48a1316cc2844861ab822182481c651120528362da8b1e94171d7cc224a01abde05ea4f8d5f102f518be03d862e93df06b467c49e3835a35da4e9c1ad1b85272e0d68e00938306b46fe499f835a350a4cbc1ad1b1925f60d68d9e92e306b46ab4955835a34924a5c1ad19ad24c60d68e04925b06b46f34907835a37d2456c1ad1c1121b60d68dda907706b46fc4817802a0b0c0bd93ba8fd319dcaea47c383a64a7a0c1c1db030506be1cc81ae8f7b18b4b9a47b385625a923ccc7311b7507c60f8957a8e8714f47c0472d87a65e7a388c6db2f551b2e0eb883a8b834efcb4f45a393f63e7411a8fc889af5fc47e943c98c9a1b0a1d7c4ad09910d9e0aa930685cb05ec17282f105ea299a172d77d02f50b360fc81f5026204cc4ef8d7913dd081e72e828b1c89008e10393e700450b2e0fa8250840f008ca0282cd040e008400982cb12fa26f2166c1f903ee008c9d58207138625541e9978f1389081e1658206855b0094009812084bb04544ac4207840e07e40fb802327560084009935f04ba259c3e1897c84bb50140114207a6be0d9c06b81f903ee008c9d5802100260b2c05b82cd0596081c156836705ca054c303817b05e2075405d8421075e205c0dc825d114621ec44e8a012cfe10b497d87e906b624b21d7c1f903ea0ebc5008d79141a04cc4c943af8262264a172c0d70042004c14080b7075d081e10382ad06ce035c0108013059602dc01182e5075e283c36d9454875f07540bd80bb03ee022c93794c685cb008c0fc81f727560b3650d8a0284bb05ec17880bb084207e40fa82e4840f05ec15682f106ce075405d802303f207dc9d5842103ea081c6bc82cd04ba294c54481510c120ebc172c81711460b921d7c1f903ea35e45448133136109760fc81f51af205ec17881d50176008c0fb93ab084218ec01293e9114609741d78817029a054452787a10bd204ac3ef93910a9e2f521d7c1f903ea0eba166c1f903ea081c0bd82ad05e20d9c0ea80bb0842181c0a982cd27d222ac0dc83af825a39f2166c17b05e207e40fa82cd05cb10b41c489a4859b07e40fb80232756294c0bd88a3112a535c1658a12840f081c35d817b055a0bc41b382cd0dda13c4a0e42cd81ae0b941b382cc85cb008400982cb016d0b3601186e51436284a103c2ad004651541038a8d059a0b1e2fd87e2840f0ab4163815106ce097410342cd80461d44163815103aa181c1038a3f29362a0a163c02328aa07e40fb93ab14a6293c3038153040d09760bd82f11ad9081e0ea836702f60bc49f488ab017610840dc83c902f60bc437681d506ce4fa44519333125a02ec16688ad101207e40fb802327561ec421081eb133e266c4a5825b04ba0b1c10383af12523f848ab879905c90f260118131026628e42da8b04855b035c16581f903ee008c9d58a450042004c05b82ad1409)))) (q (q (ReplayFast.packedGroup 6 0x21a422e8757004e32ba043c01d01c6002c53a9369003a05e4043800b02f60bc401280130dbe13b42c0812914de046c0fc8ed11e021c84197833d1e061dfc6ac4087803a021c00541798856008c0fc81f70832103c8369858810f13b44e4401d810e038c4c181f5003a021c0bd89770016008c0fc801b004218dc0fa863112c605e44b7899907f612b44b38a0103f63f447ce84d104023f3c4b68d7908d905e612e896302f607e40fa8201062a415c11c8f9e810f4da44b98179130e25dc01183d102f6257c4ca808712ce10541648999030225fc45185db0fe6366c6ec408792be26540bc898712e6201c01183d103b2021c4cc897f0f2a054c3c885f512f107664af899512e605e44c380e31306008431b86df010e2664256897f0f2a176c0a981d9010a13220ecc80700460f440fc9471170a0e243a0836e82f305e44bc81a98b6e61320bcc0e313061b6c28e801b0c52008431b8631002617ec582846908ba570c26184ad0f421df43ed40e3801613c427589768113187c95b95488017002c04480e302f2018c4d1417f8bf2049a0bcc02307a2289c132400b82f2002c071802302f605fc53b89c9080e0ff450493d3148d05fe0bc817b01c6022400582c30e0a5da4010801b01aa05fc01183fd080e07a4071870502f618a431895030d32254c4fc89d927a627820bfc1e902f602ec17a86ed00462754402817f07f606a40ec88c512361c543439503137107662f395a727ba16d44e641a993aa270c3cb81e90c16108c0bd84210c760094010863713a21ebc0b481551006073c3ac812d08a207644c5417f8e0a18a4010863703ee004c05b8909137905e60bd80890176038c17a800b05861c14bb4802307a205e4211840b08120ffc4e489bd13860d9c12d89d1304a4d743d085e9092e21ec40195a70b9623342c693dd139905e60bd80890176038c17a800b0dda008c1e881f702f2272452c840d2ff654a44248a0882f30224071800b00460f440bc8a27138905e63d8817b01c60bd401183d1144e17ca044c00b01c61c14011817b12be25dc04489870816101420682e50be625bc4b3825b035260943c7879b092e4ffc4bf40898e0a05e4172808882f3008c0bd840707fa36344b3408982f61bb401183d112e602244b386c1300e076c4ac408992e605ec37680891152247cbdd86bb12790226a748958801705ec16180e30e0a5da4376802100360354005808912ee25bc060817f02f2261c40282ad05ca07aa156c17b03d21fc44b683152a22226ca8188791282258a12ec7f112d907ae0a8817b0182182c01183d103f207d44ca8973086622ac4519555266654ac09682cf0eb20da41c3896c82f3259c0a8894902d605ec376870500460f440fc81eb0f621024172899512e60ab46f28809284210cc12e86431156228c42188cd266605e4a2e943110ca1a94332946710c600dc18c8ed282ff05440bd86ed00460f4417493d304b6261cc128865092e21d499988971146246c1db8b090fca1e3c3cd89730e2625fc21181e90d7617a42e588032b4e1f6c2c6879881130224071800b02fe12642bf86ef003618c4234842303aa05ec05d82c30e0a5da431d808b1a460abc5238829118a4f7452696ad0ec616d440187a12dad15fe0bd8a051a46291224cc17b0176008c1e888091ad2289c504417f80460224204817b01c60bd4005816b03f2006c0fa8631009e291452c82ad02fe3c0418a8a2f1af211b452f836388c23c220bfc1151345013e0bd80bb05ea1bb401183d1009d0226071800b011205fc132c063134d05fe0bd82f502d60094009817f235a5afc4fc8a33024209944da417fad7e05fa132c1f9022a07c678b8f01067a3b420bfc70502fe27844df895282ff05ec40282f50dda1fc408989530d061c5448d933300c2286c4cd411382d60094009812103f2277c4c78315022a3c02044c00b02d6021e2098022809f5fec4b595288017038c01183d10016013c04383fb143229ac5138a76810f038c005804f00460f440438a09142e0ffc5138a04810f038c005804f03aa05ec17a899900460f4404582af105620fc0438a8f02a605e408a89b4810f00840b58013016e008c1e881f903ee2772027c16b0e0a008c1e8817b004207dc009898708060ffc05b896705ca25cc2df94208017038c4028999075205ec376802307a2002c04482f5017607544188a09129a20b430581530f2a176c9d388af010e013cad48993022652f2044c80500460f440bd897f12ce1e542ed86c1123a2512005c0e3100a26641d4817b0dda1c1401183d108420a041fd82e5132a002c4bb897f12e6182c06081530f2a176c6ec8433115e1afc45588a3114223349998905272a50c443286690111002e4cc802307a2002c2ed8a63144e29ca005c17b017620144cc83a90dda008c1e8800b129e296453183630c16054c4578499009e56a408994bd1345044e402817b0dda008c1e88421107a210c99988eb120a24e49ae93950cd24bfc044c72903e1013e0a9817b0176008c1e8842103d6231c46788cb107e23b443e88470fea044c0bf9395059e013c335836901121ca42bf875c801705ec05d88050dda008c1e881eb2ff654a4b3f86bd010e022445588a310862334999811326ba0b3c025826510ce002c22295a912a120b65018999141d1bbe03189928be7008c1e8817b14b2) (q (ReplayFast.packedGroup 6 0xa045699621049626644e1ca5d137f12fc4cd90a093331c5ca6586ad1ba602044c9499593320a6c14b8995299a268e8f2849323e926564cc829b05060a5c4ca90a893330a5c14c8e9d09263a6a4acc3732a9d189e313824d0502268c4e189bf12b22662313c62713460a044e289c2937f268c4ac829b1386189c4e4824d050253344df49c985022716acc862300f62422313c9a3138653343138b1b04ae1c84a3e49c381d2189a4ccd00d090e11ec8038999201126fe8f2848708f6472c8eb8999808601644cc49b98cea008ca6586ad0cae005c04082790c7e4a143d383ca936b3a6474b84d11d3526c61a590189333566403d862b133209da4d1c95913463ed41448287202e392c25f962e934f11ec80449a392b20a0c14d8a5d215212fc85084872145266e24394f4932b429c25f90a1090a53d24c7ca710799256614e8285052e2564721829f1f863eec25f84871f6d2566140862712b2532c03f94cd2b41189e4c786271329264e011868d0cae516c31f495985020a7c14b892f1a625ce4acc86b512b2263c4c9951892b30a0449795990d6a5ce44ac4999804600a4111815f063a28ea4acd52512b2265621d928c92b3549414f82971a62256458d825725aa411c0a48f949327263c58d947d25aa1c6a4c7c28108762b4a4acc959052e0a1414f829d1f66400ca668e48931703ec01449599fe60a0c14d8299212e4604a668e868493256412449878cc2155ca0d49839306046408d8a9293072a8c08a8ab692ff294c3ed4979897a4f624bbc34706963f724b9c3471fa525be319832484eb0c7413a802892db5a54be3912092d7071c0e0819e92d31a340f549678ffa1c72044d039206640d47dd903f0b7602224b1c73318ad257e1a3834b207d25661a98d5892a74224889495186a6400a4a7d31b0a9a3cd230cc2990c31252614c894e8c33253c30c894889fb4c9451f44a18c9e194c7cc4009a586234c250800909f9253e06f894d806e58dc49e494981be01cc9de893c928b0d247be49418e1a28fa49ec03719c1248676883491e2d247615386a11985246e231857e880b1bc42024909a99609ec7d6862b120b1c7434c48cf95121c7226bd69d09ad232ea13808514963f4c146908a918f0d4c7a348c586a647ba457d459064d226e35984ac912f0abc52a40898c961ed404441698f4205a243ec425143e200a392c7251a3d21ee1a6834f1e2d21e640187db084a104a43ad40706a60cec8b843af88261064a8b86df015a0eba433c867068e0cbc79048679e660cec8a3486386760d1c8a4416382c6057c01448498dea5c5a423c02d197116662cc947a906311d48e9482da45a5c32415d7e52f9d20a696e84b91b690cfe443833f1dad1fd6275884b1a8d1fc6232850d26b11efe9cf86ad098d1e6632b98208ebb08e431d472987724c12389c5e90c211c2e2fd86108ddf041c39e8cd88d971b2c3778f850a7e3d62377c5270a523d8a365d7bd1f251a969a7954f0cd70e8c97a46698eca5b8231dcfdd047e44f231bc2b32de918a616a97568be7073c0ac92d28ba7195c49098308b97108cac3988128b233c22dfd7db0292051476a458d83ae0fa451186ca8aff2de43c445199ada11a2283c70d0599000e0048003012112660fa87c70da64e6431f44518b6a36f2217d325262d102e31686250d311016368871c86df15acaca42c98cba0b221b4cde3023255ca1b3c00d29450d9654d838b153d0ba6339846c85cb0b0415e826f08250b3e05580b52c410b3614d823912d10b2e33a869885931ab43ea82b30dcd00860ed8020855f17fc3a893a2855b1464398879d0fbd09963a285dd0f7d09765b48b2b07b22cb212dc75b2dd508067f783531e4d07ae36886d90c7d076636986e116f106469a794b0830319bc32d975108d2141cace417f8562064496b400b80161c2c4b18063131d002e00581f502f31a5c128412986a63c62089c7a12d01013e3b18788804304ccac8401d82a60d92005c01d1306002c0bd81f903ea256402789a512da0e3c094802105c9013e00e89591306002c0bd802503ea004c089896305de4a64027822b0f063f54997817f0241044e1c4801d12b205ec4c186ed085e0e944b682e512e604c440481db05961a0c3c1893309225ddc616895e81c707e406ad0d322460cf47e9404f83f207d4071401d809e0b940bd81f5003a018c4d8898f13461bb4128824d03ba1a0c1c484f11265007603081f5253208944d1801d074e1e0cac98a28809f008c3f880d5009e10241ff840b140218a40fa86310d3227a450392990225013e06a800b02f618a40fa86310d324a644fa89f905ea05e4278804e82f3263c012801313d6049c3a281191e2d04a60fc801ba1d23f2419e90ce801705ec00d800b05ca04a417a82cc82530b940bd898300430bbc06a896280170084005404f80460f440bd86290c6e27d44b189f90dda013c37389d927a61b042e989e12ff64a844f2404f92c627d4afd804f13c903561d296ec810f3e1c9398f5c8037002c31d8025003618a431880132b5616043ab8519160a28343be845d08d649b2013c4e509c206fc30a85b508d50086011863b25ba160427c401d83ea27ec1cb8fc8801705ec161801b00420354005801d010e009a071d0571f3a0cf483240278c7607e400d86290c62004c23484ed14b2108c0f495fb286e) (ReplayFast.packedGroup 6 0x20e44da91c0934712048e748c99d7e1234751462789ca27a21e5cf3d028a46d21d6c0db1d350c8637f89a285ff549414b429f8eca1e1a14bcb65050a0bfc180838f15e90a1614282ff11910a260a481431f150a1654f830116e509c60ff8b1128b20df4a47863e80b707fc58881cf14a25c9200ac22102b229440e7400980b60a14004828926be24fc128824d002a12443c189d880b7005413895f28013002414294a9052e00544e8807b04e2008c14080c7276e5634a3f961b28720b8419087f901d629e41e5873d2e9e26fc14f9717049a1e0cb3e97bf0086016a14fd29904a2025c6274289802a1c8414b827100120eb414f900d090e11ec803828920110eb6390903d090e11ec812902f051312cc3134285802a002414b8271050a0a2414f900d090e11ec80383ad20110a2681e848708f612448129351205e411c021845d0b665222142c01504e2278414f89dc802b002400a829713aa0a1432b8015052e12fc1388009050259f414482dd2e9a1df450842898cae552c4f389c8850b0a5c25f827113f1055e3fb8786802b0a5c25f8271001227d432b867505122714b1780090dee10a433a802303d66174a2c9863052e1b6caf38657097e09c4140828514024f1400a80b1038a06fc02882d30052516c7de81571865280614b80090dee579c140949514410a264fa8297097e09c4004842905020a242e992d52cf927e6ac184870926408a4fac297097e00244f5c4b9259627a6c3c95c293b309c4823829f2021274613889d914d9005637b8023278600546d8815b28b5271601180c7002a1bdc9f0947f28b636c24dfc2711dce0a7c76b418580f60614a4a4289804603ac35382888643008ca1c82e10ff203ac1e5832114f1269e4af8edc93471ff407586a72e9a336c3c34297852e5a640044995ac1a0fb41f78b98853b1fe43be87de852f268c14b829d04e2583c0048e51137e39344d3847b132a393a4d3c2710012268cb07865713a21ab40118281090a269a4dfc271052e0a742438e50934709c44df429784e2583c14b865700122714a5489d10d5a008c140900d090e124423d89a3200e55b480486e709764e3c339800d14a636643ef49c584e22744b07800900460a0414b8485134709c4b078009201a121c23d9007201226562588627a59621fa242c6570d5a27a214bc271202a2734138c48505360a5c13889c4890b0a5c138829b13450eb62598d50830b01ec0c2818d00aa29ea138c009090a189c1388995075a275696c81bf28e90eb632b8db10dee1ab401186750c7e0eb4a2d49b5891a47524c9d18306a63caa138c0090c4e1bdc24286ad05320a5c011828113aa4edcc3092d92952396c13881c5037e089c21e89950cae264ca2d863f0ce219cc9769841136a2b2417e8c0693ab002414b82991d36121c23d8e951d2e12c46a8499580124f34313c4850d5a002401182810c4e031c4ca89c913aa195c4f4c9990dcd272601189c893ab0a5c4ca84bf2fc1266621482d50cea26e24cac0092d32189a463c8c723cd189e24286ad052e00241408627097e2654bf086570dce266412689d505c2279e0df940093cb473c23a91c293ab1dfc50849c99c2a0b843708a790e9228424cac4850d5a0024214802305020b544ca86570cea270e37389b996f229524cac627097e0a5cbf04627890a1ab400482810c4e265432b89a78dce26644cdc24d0f062c124ccd7ed1c1624fa4cac62705024d7c12894fe8c4f12143568299052e0024214802305020b543138e9d0cae174c9a392d516f21b0e67c87888c4f0a6414b8009091a3a542588e9b259661e423c8e96890b0a5c14189c285135d3433c8cdb142100261408627132a2724004842326aa10f49e281bb0512583c24297392b3201ec13b92d725de28ec0088375115d1216144899513b20a244ca8a6c85132724004843d037e12144ca82810e2e0a2404194cd2996139400b938f0d860a74728847b1c9d1b0e4d3900c851326544e894f5097e121c4ea40099392265414089992c1e0024142829f1f861014acc4009932a2664b0789c90e0a1214140901705123ed4041959920161a6c3158623133636d4b169007008612f422e9013201a147423d8491201240442328d990a9a15f480c900f0c961ed42dd86c30012243a4cdc9951332583c140901705123ed4b169007008612f49ea92d6931f008c4c74999932a266425f94cd133627524ccc9c9090a265414089d1137226640748ad29393189c4f389e526aa27224f3c485132a189c140960f13d20a1414f8fc31a62279a4f4c9952c1e121431382811a32405c1448fb513cf5ce4acc86b5268d27962428627132a279c14289e5299a12fc4ea848b0f063efa4f3c4850c4e26544f294cd097e275424587832021279614080e92c41277ec2e863e890b265424289df053e278682784932079277e4ca89dd939a40524ecc285053e3f0a4e8ca69050a0a747214485932a2744a6684bf29ea27542429015050a3f024ead007050a3eda4e8c995137f26fc4e6829d092639424e6c493201926fe80a829d1ca926564ca89bf052e0a6c4e2c2991d3e47942438491239647b4021931b1b3253c47a849bf852e271407494cd050626fa4e2c99505320a6c14b89c51d3e4794248848723da472c98d80431b3253da4e2d35f138927261d29632938b265414182970c4e))) (q (ReplayFast.packedGroup 6 0x29cc5319632963749dc10d4a73859e079421189bf937e062414089f92fca0a0c31595992181298e128954f137d0b3e0c4928d059e03a2524c2992ce5225e9ef8468859f0b3c0c4947d04a2225c1d1825693930a0c860489783fe2c440fa81890502553c4df8043097e42e4acc97390c56188c44b845c937f0624b5989c9050653344df42cf85020624167800894134e64b9242cf859e106228cc7d11005066eabc81bf2e2a18acb92418983124efc6cf819b050206245048a6300124efc21487cf1ad21ecc37f8a73086e2924b3485192dee2862524c19b0312282453180090f9e35a43d996131491298e5318d2294132824531c189263e298c9df98791493292425f8a1996360a6450c848116e528260c493bf1412367e53182dd05b61bfcb4b90b894c706245314a09833628240c482810eaa384c9648d9b837e10fa6c6c0090502395cacd86c49ad300243ea86689ab31db44014d5180120a043aa87cf0f6710a416e92c900a22e123aad8391c26619a180c05104410bee18082f905f62aa2190c75520090a86a5484688313354400482810312561c334843f0f660ee40f087cb082d06260c48d5103360c842148009050253cc1508495254a4a4ca54966903d2354e2da8d6d08cd2b660318ace83133544004862f03121ece21f83a115b262020c4cd510642356416b871b0392062414080090336354c94c807b2b3659a46b4804325ae1ecc40b83fd26b618cc1928109130e5724792870f01c22b3a6b4c1890012356406794a90c5e10a451b95c29ab3062414080091aa659a403d8d510852540496b800d002207a49a181cf0b6a05020c4c0091aa20c840cd842905020b4c9528d530312010c4e44189a5ae05fc0c44d53a63a35420c4c3fd031256940e7862b2d410a8615094f29aa3348c19093c69a8f486c246926485430a842408ec90536393a150c29905425844a794d238502066ca7f9405141129ce37f8a7294130a040cd8a0929fd32e602292b292c30a0420c4321801225843ea87cf0502281c356819b058605ec21486db0dc232e41ff9563002e007c0658d230ffa0c8453c888b2dc610dc19181cf2f521cfa691c2c302f610a440182e10eda19f41104cb992c2066c14086db280a53fa4b0d3cd1972066c140954b01d61894c1c84290012348c1fe95631ba6005c00f89610441348e140954b01d6002420b83c1235a27d49a14301952a0c045a04c3398662a5268fc2d3070d33c637b82c302f610a466ccb79100532e600482810832066c9e6961b29fd30ce1c98ac2985b0e4c5ff4b85a73208825b9ce4f050e3ee25b4c5410d952cae365854527492c6eb6182832cb22862584c6a915931e9c31f419b833636840cd8ec3151d1daea2f876b0c7d21d6a0388752e4e412217fc2ff14292a3e004828114fb4da420c4a778c6609f253ac6f7058605ec21486d7137129ce161817b0df629c666d8d4294df508c1e787ab0c7d29b62148cef267517be9ac85ef0999297e36581431a350416082939094bb29742a08543232529768c685452371296629f8f38949715142a19216948314ec29e8537243d28de67784689447288c7af84751ed5288e24684811ea91db63b687690c7d066e0cd91ad074a066a362c6c5213127ae161817b0dfe1bec231888a8d671acc401419b93d610a4004828104a2095c107819b29e6395c51e8a59092a4a4c3c089f5146e0f04c39986d001e007c6fd8a4704020d4c1508a4083370944108820f0426095c52e89eb08520024511819b14c60b5431789f52a15288e161817b085200241408419081e1e8c52f8a631496288a52fc40f08321e8c02184bd14be5a9c05b87db30b2007c3a4832694d70a048668008947328e4b514a698b1e1cfa52ed31d04a227ac53182d504ae031c21480090502297453494f32c12125420c840f25261e8c4fa4a698156297e3178a5f0831298e9df98792171297e21482d5141e41ca52ec2510422095c4f584290012292452589c92912296431789f5141e36f252cd4f3091a28e4b4d91ba93935acc14d89c8949b3a0c90d4a479dfa389c1508ee6944709cc50786631371283e3ba880294130a04511800893d7095c1d282510422084c12b82c302f6002414089eb0cbe12fc50480e9050a291c53c974d14161f643ea93e7280212c42c085b52c8e103c0dd968d15b60494a1185150232283a523c2c302f610a44e192c90d5206fc4fa861493d710a40048a4b13d6291c5248009050229342084a49a77e61e45244a4d949610a400483c113ea27e414c88c99192124424a8eb4948f1f3c5234a4b85aa1c04aeb8a49ad660a0c4df4a4793ea200c3b194892d664dec14c84951b5d29163708a08947732bc2468f2486370a5c18d4a339ba60b72517c6ad0c7d288eb0d8418943704ac6664a199f820a1c72a49a99352394c1438fbe942f1f6420c4a0f941e3b7c2948ee2941f0a0c14c8a4894130b0c0bd84290d5a0b544e14a07877e0204ab14a03adce323c0da4a018f9e200a4fac77b100527a639d87ae93cf5a5c17049e593ca11ec24391c093c352148bd459980ae16624eed179091645f24ecc1c1039a03b24eac0ed039a5f922aec55d099127465e283e11909273e4e791c908fa47024e7c471091247524e4d1ff266926fe8568475139d268e4d191d508f6478a4d1c493134526d65bc87869073) (q (ReplayFast.packedGroup 6 0xbdc14d818901d60274140928d0506092c3c182dd05b6384c0df870a85070a6c04e928d05ee522c18d80eb00120a0414d8189013a4a34214824d0ba60bdc14293bf30f20a0c96a8e130fb2195c0058a790efa12fc2c0936915b60bfc52f873d1bad0bfe6d4959a850703ac17f8283135211dc46542ff897e26ca17bc29b031203ac32b809d0016002414086ad2a960bdc4cc899a85fb21d42458cae85ef511c1ff962085370bdc004829b086e06243c1861485f7516454642f9ae66072427242f7a35a0a6a173c76d07050b8e64a92e885372a3c0754297b0ea21d2144c083098905fe260860e81030204b3340eb852e0274005818900120a040bf828905360b8c72b82e70ef20e840758429259e003c00b801f30be32b2173d1ad05350b8e14d8ec305110b7e13e98610cea619214dc289085205fc14b809d00160624004828129fe0bdc37b86910d160a6c949877714aa373a14dc09d052e019c03185ad0b022b2a144c17f052e0a2414b809d05020624569829b30d24a4a14dc297013a019c2d6858123290a2604e82e705f20b8c54c417f852e02740c4800905020bf40bf87832c820a244db86c505360e840a282fb27864c7c067985e85370a5c17e8281013a204ca7f4289801202740c48783085218bc9a386f7268624fa0bfc2fd08520a040c48297013a002414d931302fe0bec16f959b0512370c3bb862f01d6200a16fc297013a00240c482fd05364c4c0bf82fb037e10a400b807b2c62370c16f8d3f2b0d0a2614b809d0012062417e829b262605fc17d82812b360a220bfc1bf00161a4434586f727864b642e5817f001a617a14dc2fd08520a040c48297013a0024a7f82f70dee579cacd82890536370a17ec28103120a5c04e800915a60bf43bc87832c820e844f886c5258a26dc6f9814505cd0bf614b809d050246b456942e7813a2cdc1738a9485ef0bdc17e82f916750bde04e8a9f05ee2a5214bc1891bf637e404e800905020a5c125877f0f060e941d1828505fe395c949848b028a16b4bbb8a39148e2b6c20784190ad60f043ed42ff813a002414096312c820b3c6fe89b7028a3632167c8750922572214bd1ad059e0a5c50a81890d1e37e404e828505fe16d42328a1902864c6c52342ff83120b3c3bb82971bf60274380948d05fd0b3e8d68297252628546fc809d02920a1214bd1ad1bf60a040048189013a10a4126820f1bf20a147078dcd052e0b3a707c2810012062404e8dfb0d2a1a3c00582892b360654af38da90df6246a704c5e72829381626384cd1c03179c9ac4dfd87720c9431995a49bf737e404e82812d7e58820adc15b0821374e6e9824c9bf31a5c0c44df58cae108cb228779291e1b9c3e795e90d31027604e80e89be708e47cd4d4d8c5e4d1a4f8c42300f627c2678c7cf2fda200a535c6570c6d27c6b9c92ce813b02740c484858f06546204ed645013a29ac14089f1031200246a680c70cae2efcbf682e127c618bc67884849a9b0274409818914d6031c14080eb00124f8c3178d4c81d703acb8b4d4d831210a417092d50cea50346a649098d1621f452a8414824756643118908813b5b4c6f98a6b28fa027405580a705020624004869112121c7420795f52e8a048a6f9ca6b28fa02ac14089f1031200242028c951be61c5c36d887d082937ce535947d03120a0404e86911212370cb844de7ae860492535d50514d5378632886552f36414a6edca411f25375e78f8475195d374e33a97249b9f2b242084dcd8c5e01ecbef92d4879710a49df8701053718bc96a42898b7e0a6c14483ca9b870b3c0a186c49b5f1ff43c44a6ba9be29aa3d3c7a70f56315a6d0d2b525e93616ad18a54961319ccc3b4ac9884a200c9778ac884e72c249748bd70ede088c13993e09a9b59f414d8d3d9a9a122c248920a9a471e9c1e74b73891612448c34a49a316121c8d24a19947211d45248a3908ea5f4c14d8eae940f4c3c6c249c996f21e123d6d5f5150518dea4786e685331eb4b0f428396e60a0c14c8e62859f0b3c84f828320050b3e14d960a83130b3c3908da11a46062431b865d059e0a04569800b036e18b44e484bb27e9272616781890e3e1bd400495c313f211a414180171a7a430231bc1891a460a046d08ad30cd20b3c211800b00121b643688b790f0e1e1421b86371392286450386f50b6a5d42503c71f059d272625f89c913f118de50394cb0c6e5c546d78017003e073c40181410b1e2a226ded2f529113686b5e8da09b5f0f0413c4da1859e2a3e36d8a8e9a4703a405582cf0e4203a416786db059e348c0c494cd00120a046b4c41703ca55dc04e80a728fe28ac38f80ed079e57d406281f90051348e00482cf050255fa531c72113b251fc36d8a2b0832348c12881e5141126feb738c8f16fd0b3e167818914c658cc691818914c60b3cb1980091ad20ff44df818905020944aa7954d1431367e6e792e69ad30624531963304ae0b3c6b48009086e50026b4c18914c658cc1678d230312298cb19825714c606241408009082e58cc16784371ad226fc1678423031200241288e57077e0f045044d6980120a0420b8281307200241678437031258cc4df842304a2553cb9283bf1431298e07489bf937e06241678a631a4658ca4dfc2cf03ca108c4df84bd2bf1348e1cf825694c7298c92a82ce94e735b42354a638312) (ReplayFast.packedGroup 6 0x334c38d86f119b6222a20dd3a516564ec4365409d813a02b4bd243e1ae225c021b5c23920950b7ea0b809da80a110404e41ada84a4e3a051c47b2309027604e8bbf0d2e0daa04eca8f2c8a028c04e81ad178e1a5c5ef8b3505be106c38e42df978e1a5c04e80a3166a291c5ec8a8f2c8a2f7c0d6871705be2f6c1c98d9d21be469483783e110bd2f1e547824f035a2a3cb2280a3013a2f7c59a871f083701741cc90de835b2a3cb2280a3013a06b45e392dd1a061c745ef8b3517d62f645f0805d03b603049ec95190b6a4da42f38be517122f9c099841a978f02745e3871f00ba57948824bc78146027434b8bc705be2f6a5e3c697013a028c59a8a8f2c8a2f7c345839327b254640f385b50976503c2329665090e46123b5c76b10052d160ff8b1128fe49da1b5d3d903ce11049e5867506d509260858248951f12145df4a29951e5d2c62049fbaede0c8a4ccc9991f9208c47d049b7ad66288c1a68838934f1bdcb0e4999847227ea4afcb7913921f1c4014877877a0c92173c9a713320b9a141cb4521c1028e1418427013a028c379805d03ce03a44bc882a814721dc07440998132028c014490991de4182463c8c720190b7e345869129c61d942138717291e03a4ac684bf097202ac5148909151a26dca2c895f070e1e0c6ab89b285072efc14184852c890a0e11282df013a0a0a5dfc36b27b10b7ea0282de968b08e47fe42dfa6d202745e0842b044a0b7c9db93d92a325d142d2836b0f065fd4175971317362d14b308c2286d70274390871f00ba12ec88242df83ea0dac9f086f710262efc9e692a713520b7a5e0c39d07222d1a1f2c3e518612cce1eb8ce495931fe43f04a8f87d60fa45d64a638a8a14c48e24a5f94be124423d91d294bf477c23f91ce948f1694a8c48f391e6106250acb11046a285251cc73314c1286623d901a942b2c441158d1693e32f7c59a839317b50a66a8b8517053127160ff821d131f2c449cc448f99de29ca141d663169506460c88d7884e30a64afa8514813b027436d80e9013a002425f97cf013a03a42478271136e533414189d928fe4d5433997e5131e077c1ea49b78cae4edc33a89c48507123c00480e9013a12fc14190ea93130c7c1d34829afc227e414590c0845b08b410247bd981e0e5463f447988f244d2247c829013a0a0436d87bd0e3e4c740749739091d20b6a7d90e4891f02ac6b444798902443a23bc82d08ee26248fd8479243111dec0c8477091d20a604e80090502195c38b80e9097e02ac36d86d11052105c4d48c3d2f9d26a65bc887c934f442c87e847122351ef607480ab0f79258621281ce8f7b1ef44b04999890611dc87d47bd8db6027604e87208e17008c66d87dc8abb469c2498487231d0bfe917847b092648ea14dc55d08b90276004828101d21a44409809d05361c7437886f52e72575cba88c3d1fb6135c00697c10f7a117424382fe85370274409828101d2002438e9739134e3f3a091c999205211fc81b409d81d2002404e8123053612cc243910685370a0440989a91b6a0a6c9c7800d187a1a2c23281230d221c7437897c10f7a121c22e870a85374e3c00b8fad053526a604e8123001211ec8894123813a0024890409d902603a404e89a9136e4b7409149b7902627c4074807d136d27c64d4881301d202746da89f102474e3c00b800d187a1a2c232828f0d220a04004871d02461bc4be087bd08ba121c84349f1a71e005c40980e9136f0274140812309ad26a614080e900121c74409973912a6269e23d84d68e170024385499ba71e119400685b308b92666248977287c7011422e856b09910f860fb86910d161ddc96a8ac90d6a09e214dc1f70d160a6c232876310f90f561f083d517760f8c5e3495f884e18fc3b694590275251635a8802927f43647e482a521cd24be0048cc51afa0a9c68848cba1ea123487547ad9b1e4a6a385c2ff220d0f561ea83ef17811a4e12e8b3287c30fb41fc83e1190d0a6e13c82770c56467a141c48721dd027604e82718e420a6c07440eb9e0a0d4c87c409d813a03a425f868d13b200240f3882a813b0a04138824b276e03ac0049091013a03a2138c0e901d6008c12b824d0d261a3438584bf0e2e2714ac687ad04e21b4414147ad8012553cbe7470b849a03a407580090502424403d97df0e391b167e784751f99172e0048d4b051634421d7c3e707e60fd45e3420780120ebc10382a305223ec2103c009040d09ce1408d0d04e50ebe00494d8863700244978fcb1ce60a9c87b40eb81d203ac9f08281063602ac531431b81d2002434689d9063612fc05586db12c20794415431ba8fe1a4c07480eb0502534405380ab280a105c20c83cf03ca1c740fc87ad01d90bfe00497b885cf4404237910c84e700246a594db198903ae07580e9299a4edc139824b053712fc004910484e7591412b828101d203aca6693b70422084c37b8db100f61ab468681f70d2609cc31f84c12c365224c3193530db60eba01ec03d1da10a0e1c182e70ffa4a9a075c81301d50626327900081d703a4140809dae721c72004c189013a03ac14d82832c6624fc00482ff07425fb46a842ff80120a0c04e829b031203ac49f9633262606fcbf692c880130a0c04e829b050200240c480eb2c6610a432b800b0d5a552c5bc8cf085ef269c4af8944850b01dcacd4283ad7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26941c64405947210123decb37152910160bf84051b5e520a202c581080a1a2c34882df00161ef421389a50e6629847ae47bda35a0e32202cb730d222f5c022800f001a1ef416f800b02fe4c8c96e840529064e3c6c68daf2ee22124248886697af160422e4b7396e62922584cb090c7e2f5c61e4ce5a2863fd419e919284df09bc31f4a398d220b7c0058cd31026259c38e92c5027628e43c44b7589163392418c831238d2cde59d82f1166d2dbe08e8a848d27196ca9a44fd8c9e13f40fe438d871a2ce2029c0530365097612e869316ea0f5c5b7417f82fe54646c34a1785be361a482c1451e6505fe4828df700122fdc482817f2fda46b4a8c86152eee183c00581c1142e3bdc7d84a17942e081a482c9051f661ef47db4fb3920a3ed25e3c56d1eb24b8a482d1ad1f66196c3de831b178e1e246d7876112092f1ebbb860f0fae10623dec4bd0c1d0e463de8391178d3edea79849525253ed60048bf69f6700246e745978b2e041233dd8790cf53e163e9860e9dfb3e148a34eef9dfa3bba7d8c6570d5a552c5bc87891d4657a466d4f8188d6606cb014cf383ee33ca77bc6ad0d221a2c64a8cf30f113b8e93e8ee31dee43e2141c28304823e024cccfd3047a437a2d1c5a3048226623b6c76d070919eea5084652bbe19ec1c24fa98ec611aa7d2d7550926121c90c4fa3890240aa682c6751a09171600b80190b8a35b27d0c65b05953e7e09d92c49f3b4fbcbc44f9b8d621ad49714f95b09e4cb4ad44f8b8012615a21ac1db08693e261a7917a83d71d840f54b3997f62ce27c2d1ab067a3fe27c0c23d1fa93dae93b94029ebb1dc452a985d1aed3d6639787c91aed3cd697392a50b36167433e96a09093196453088490e625efc09146178cb20b2a09ec61704364d3c10e813d30ed3c9e00490e09e43196cc1041eb8ebe07aa78fc0c72e290f3608183cc9dfb4fdc80883452091264e4c98ff29def0d247e54eef9ffa45f41a791b69ddb21cc194493f801224fa771d27d21b13b3e54584e08b4f169c7ad463d867645422d3d02106764572043d273010e14dc31e4087a4e6169c0434ecb9eb63dfc2938f869b87370c5204ec9899a131c2e3889a9c1f18cc7074ec3a2d60cec81d4ec1869e5e5275fd305067d3ade2a2903e9d5f5fdc80f46c18d8252ea736d20d14430cf48ad433f94420cfa2f7c5ef098d399e3e38d58986b1c04bb3418b8326062c0e74a6f85be309c02e8dc882bf057c5374b698e0e3c524e8d11b1cda44ba365ce671da117ce61a89d11f890dde0fa83770be5106e20d86cb0a862da2756c11900413a9e1d387650f092ce659c838b16753a96727846297f70e6c5fd4ea38cba523c3e386e69cbb08643404b61857a39741604961aec61ccc08180ff12c20c92490c9211f923c0c1a990e8872f0d3419d90d0871b0e6c1cb838d16c13a764c1830714053a6e1a98f0a9d33179c9ec4e97a86a2d0273ec6e5057a0b04201955a9cf31ccc3ab46b39f923c0c19d90ce8d5f1abc35949f3896227ca287c50f1cd539de02e93e3184d39c63998d329cdf226caed98809cdb1c1c898497783f63b42490c9771241399e1a88fdc92e725cc7854e4d9c9a3f62731c7cb1c253986c408b849cbb099c20940eb81d63f2a72dc74f14a9396627184e129ba06fc0e4976a9caf35441944e539e160d4c8914e4f8d6a1ac45074e4d9e260d4c89e4249884e1d94a4741f1849207c26acc4271ab12d9e8f08eb302e23dda1c8c39d07222d9a725d54529b92f1e5e387bc9c8b4efc9c392c69783073c16989ba93e32f044f847bf8c56188c3df4e438c56188c34c4bc1978230ac1ca8b4a9c5748647c4854524cd388671098029c4f3c2c2a191229c271fdc3c24e099c121332707c6250dcd2fb617a8bec9bfb37f4177830715e537f659182ed18f137ee54584e69bf329e4170484fa9862a12332c665109d37de25d860e8b834d3c33f85c09be73c4c7ec833b21a91fc631687f0830b55e40c2427583ee09d24a9c00912a51266370849884cb0fdc13246399bae18e22c2c1d30b09376e004908e94530f9cb0043af875e28a2525c53d149529d63678a7492d30ac46fe419b85a6066a04ec09d12d132b6a938cac960f188c5834d3b8012424253fc0091a75295e6eb8a7e90ef375c52b430b80120c2a188c00906210c3e004830e8e771cec43b41eb813a07aa50ec0091439142609c8508813b02740054dd7ae3a002a4c7c1ff131d1e461fb87908b0b04cc2c2430d80120c32442c64d1109323e28e8c8e850f0a1c6fb4cc3854e330a427c447109d1a9e353981e9b9f5fccbee405d801201726e6c34d069e3cfa6e1c5331b8529066e68a412169373690b921d0a863d6a2e8c5d12435370e29c8dda8ba3408483d92050ba242c26d4ce171b511efe31987be9b6b44247e683531e0d36a66d48c0885ef0bdca904da995960bc45fa4d9d82a252f26c7c3832e7629426c6c2bd1aa209fa5b4c52b16d248526b4c2391ff1354615e83b905810bee0fc871705f533c6530988086ff0dfc1c281f90ed92c7eb9d8b1e99cb11fc8c24c7fa31611d48cd4c3db0c6167a616c40304fd2f9666d878897b33384a3293168f7b1ef45ba4bc7985a2d0a5dfc3a508251446191851106492caeae68f4b20220cec8a94a8f900e4aa4480472d8e5a4912523d54f04a1217e527859e8883) (ReplayFast.packedGroup 6 0xe8c1288b6f2c9e1cecb3b42879ca62be41b496f12ae5097e24790370f720acc37284b1056e0f44005865f05021aec1c482c3277e325c25d858126d2183c309845d08261e0c2da81bf00220ea49648a7927de145437487231352097c33297c306a63c2212fd2712466097c20f85291631097e6508eab04be0a1a4d4ceb3245226a4294904a9f3b3e74982505586a63f4a7f7d04b0a8614a47b947b9a06e123c64d86e5096212fc0d2860f0f0616dc15c8fef135a1ee40758a5d09e25b245e24fef834a3fbc1d688c713063b5c7198f4f1e8a08e432489489c4f084c1284c9b8976123a5d7c309175d1ee63dc90ee89d34a9496384e897a7389c88e4b19a46614acb8f8f6c94131cec1dd8a08883f326c20f85db16311ee67859123223a1ee42a18bd29ca7394c7e95051962e13ac58547b9a2461ee488e405189c2138c02896b6a0273c9424995c88ccb44f48498fdd222a446432486649e133c4c2408f08994342fc24990c8933b404c4ce41ef83de328460c504fa096490c2988f76a09b449c78885312271412e7be92490a56494a823cf8724c614c492d5037891e2a1625d865f2a6a159430749cf84222a124c6c9cf131a471a7f7c72d04ce31a2760c4b50c1d26a620f8b19127e26a42ed8fef1d8140be7a08353239939b6736901ca0571094191502984d2205a78dcf5f0676457a247d417091d325601880689047325caa7451186a6288a247c48f0a221e0c6e74511891e208c28882b30f061dfc1d183a51366325c30785812b2a32526fec24b0595123e28882b3220a570c64b8b6f1322108c1fd8437080e0e846fe873b07763c6c2474fb98b6e04926fed3430b6e1e040928a3a97f337f45fc8c1905ea2b42288cfb91046092c3c1877f07460e946e789b30c1e5ddc2c084c1024a0ae464a8267295206cc9c7851106ce0cfa64ad573192a0bf27dcd35f20524414bf086e526d231a27dacfb5090e3ee257ccaf92ef13ebe7d78838992f4efc64b5029ab863e94812c5b52047606c06780d308cd407e7ab848d1ef1325e64b98790c425a4a80dc0dd2cf5405e7ee822b20c910161d684049cb3556c72c501382ea05dc71b45718ae215ea807d0ef22460d3c7e94d81a5320dcc804475d8eba360482849fb95a22ab4a1d8aca85b355a4c3682d913f53aa606d8ea8a0175c941285009a95e07c2800c17302ee3d3a759cf771d66260a40bc81705b52ff664b934e948f0e7c5234bed97da2ff2759d11d01b63aca634cc6914b93fbe1848bd09faf07dc10982d513712dbe12883a32a9d02be08f8b6e813f027c05780289fab0dccab44fd1866e0e5c7e34ca5a9124b9caa74c8387a62e32559cc8307ba2f0a26cc58b0a2d0f8626c83e103de0c1c5594c97a77e61e443b983b05b512962529366962b09441d197248a3f147c87f441f994a2c5464b841f19693f3eb678fc59fa608fc88f4fc3902e4b227dfcfd7047e44d2673cce7024e294407d83869f4b3e9424a8491091648227dec22b21013ee6249922290471e0c3cc89b28e5b208cb88872c89d34d3c10d961d00a213a2381c70310053ed6b0392569f5f572c1a796b29e3761b428884df13f53bde1a6834f1ec5339e0078ce68e07263c3814ec197a22f0c0ee95589953294c3ef4c9b97a22f0c55b841f1791144e3d085129633326c65b8ca9083e2c6274ac5b508cd39ce2469266846f414411b8fae9ce30c94b47986c987b30f473883392c2d39c68b88335209130f68f79153067a40423b5c7f70ffa1ffc3b548c7987a231a64ac911089d30f6760903f06a23b720b4c21d131e1e8c0ff8b11043a086c58d898f002e00640b44c33a4c2484c7c1852d1ebd2ede00b9562943328641a583331e3528667a9833122b1281e06d8e94932b294c3ee45618ac213321d6c0e10759101673980dd21dd0fe6b4286c887df0044b1f4395890e2862138d715140d097613886df04b90e463b196c484bb09c49b486db235a106413886d905be002c12e86d1136a160436d83911ce226921c8c27104ba46b436d9369080a09544f883912fc20fbc1fc8995165a0e545db4c0f88ce199cb6249e1a5e23a324d4cbc3192e176c64d493f956e2c542ed8b18880b09742ae43c98a7e1ed41e442718e420976126827104ba46b438b82df00161b4464a893e84bb09c48d686570e2e0b7c00593690db61b7c36889a914661054569825c84e34b7434b84050b6a1c74ba882711f720174be74271a6d24b7434b84050b6a1c74ba8881304e21ddc3be91ad05be27847da805d1ded2786be78c3d0f7a018c619493f8d2e0e3421389a5137604dc78c42718d2e10143be91ad127e3ee48d68697080a1df4409893f0e3a59349b485b50d2216dc09289e10562303c68d851704e2104a607c2df1b52303a4f0c71d0d2e10143be92dd0b6a5d4495c89e1069e2fc249fc71d05be4da4b268419127d3ee696e8e0505793ede5ba8c7e9f531d847d44fb5814202cc58f4fb38f9628d27d8cb2707262e7278cc2df001621f4adf4ef78e3a4b74be795d706ce248249fc93f1b0d30ce6198ac684bb43641f0806704b930f612097ce9677018c59d43c9879223fa52ed7812f422ad252cca5d1e5a296479f49459a8a2514ad24c0fa1b6121c86f4b738f46103a59bc33906a23c6251ccc0107be303a1e4d30b07911016202872086570caca9690c69093)) (q (ReplayFast.packedGroup 6 0x2c9c7ba86f91746017440087f90b6a16dc5d3983f06c5420e2c184f71d322ea27bacf750dfa2e8c40087f919de2c9c02e90830b6a16dc5d38363ac7604941b150839eea1bf45d1908117561ff43c5838920e618d62fa97412b4e18d2839cb27174a16b48394f759eea16dc593805d2c7604947854f75964e1ff44de878508c658ec0928ba50b5a3dd2840c2df20f72abc0318b26a0e70174b1d81251e1d137659384dd27b2415a26ecb2709ba12dcad0905780c62aba817cbab205b0b7c557500b808203a2803c013004a049a53bc323064a007c53b49edae760e04399863e8d4f1a9c6b842f385e65ed44f64f8b8566552a5f2c1d90da62f9274ac05d1385379e86d8fc921c643a429f89809a5344244c08fdc995310247054a47862a56ccac095109373195c4dc45cf8bca141469486110fee173a522c03703f906161698184942701748824635974218d45574969a1aa08fc7e3460d8bf61b8465445719d5640b21bcd4a90e020de2090c969024218343c180e90156130425f974f0ae20492090c0e92a0a25a402080ad0156048409283670a123a54c1683af14261e0ca9e8a5e94270944a4489a28c1b03a44b480ab1bce02ac0568969280a049420c83af0c1a1594bf04407880e0b02508c6b504f525a6242896894130b7c2c7811520c9281650282f31425161e3ac858692d303a40558a09074625a405682511422291c522954f2b85291616f821327c6291482b4a47897e12f43f14a0ba05e401a4b4ca09015a541420787a3074609444c78a4712d23e2c505888b064e4f8cab34f8b8746291c4b48251141202b4a82840f0f4627d402e8f8b104649b27c5c4bf20e5291e50480ad2a0a103c3d1825103ea51fcc2c807b2fbe27d440181d90fb612f47d24a0994124d541288a47074602b450482df2696402c4ac98391f15282652380ad083209441b981e5263a2822523c33f015a106498e8a4712f2570a805c1e72696402a83ac677262941be249847b247141b6249847b2479413e92b848124613fbe7f7904ea0d716c4bc45067ad66144628895caa05b11fc8164f01892a3c027e5c7f90c5e4f8a618d58f187d28a6384830e8b1f00247e58ba087b728a41ed8c30820b163c0824f899f123c1a620c3e51881419600482df213541861d789229f4f00247d3489b8226226c3ed46058c0a068a805d47f2015017e118805ea0bb193cbea8cc0a0b74624c134471a1da43ac23890f093bf198472789dea0b333bc23550578046198c4ca504b8f461f7281bd5e3091d36263518d8881470e5481b80a306920cbc237c48722c1028e5f880a3067a11bc8a25037af0a3bf2815cc4d09d6310a73bc2df1ced374e6e982569f97592c5d54fa7ac863132100c20122ee414c19d8f989bc3378499f4fa383ea01640144f8bab86268c25e87e3075d2dce3ed8b730fc5191e0118ca882071ccc08146458c8e1914911864b24411916321864524493e262468f129b13192c6c44f2b9f4a54f44d9463d8c7a401a433cfbb1f4e0b147e9484590ce2112157c2af2a293b1e8ce96b30692572a618cc3107ba2e82751c7f71d453aee75d8ec686d709141b54f0188fe444275dc49508fe3aea763d2371d8e3acc8224ec79d560cf424091629d7740b491e833d22c93ace19e916e9b1b108c07381a7163525be6a8896f1b193aae24a8fa29d2b106420785ff0f461f6a5f7cc0317de0bd45624e878b8a11b273ac437039d172e2e58d6a9ccb0cd47804b8180ba2e04b104e5d841e52a271dc05d2c4210a440143979d720d4c71b41599e0a0e5c7e540b7801600a40ac80b6915f40ac4574df9830e0482536ca6d05c10bb60048b9b05da2e22596d5b9165935a68c9833d228526664cc82411ad133ee29d852119f537d675c80db2245375e36f848e9b9b336c5bc845a9b8701040934ab9931e088a2ebc5d71571334e36f825e99432ddc5bf84ef154505660ac810884c70d44a99927a846708cc1314395872a59c2643d4d306a1313e2d28dc280a34b1c02840878b4a021a37fc6ff1cb930de6eb8df882bf00940af49fb93f630da497c8071f15143e09c850e84e709cc497419b838a066a318c63119a52c1e6eb8b0685af1ac416b4bbb806200b4728498b83f2262a517c1f7145d284e00582df14252d9ea828df48feb1bac3fa401583ea0052415c9d91055266e339899a92c707e44b1405b83ea016a0b2d3ef0f420594ab14b1998824b3462a4ac186a24a7493d4a5ba1de39d40bb911c943326c40bb81751c6114c671d8ec70a623aea1edc3f314520f6c5dd49fb87ce0f6c1fa8c86823b047c08e8028879b0c9c1e68324933b26745b349b19e5645fc0b98e869327017416e962082070c9c1928103271525ee4bd8993158126a62f48a5a85af0b5cb8a433986723f1a4c9c2a3051639924bdce511f760a4480647698c5a1da409d48c594f24b22381c2f515f50d461a88703118a26c476b48c5868a0d0c77443519326373480283511da91ee63dc953b068a0d2480647b9aa763e247fc4703868e0d041a48f528ccb2864b9142b790e60c8a143c28712f65ca477042879e962314808425f891e197c81b87b90dca12c412f84bb0c1e184c3c1877b0b6e16d40df81c103c61174a478413001a0a1c15b841f1d2a07c41de8703253209444fd84f1189e3c2220fc4e509c61bf423542b79322) (q (ReplayFast.packedGroup 6 0x2fb45614a4fa8d22b2452a4a31978a2ebc55a4a118c0632724edc7f70ffa28d24dec1c10c2a07042db8125032e184a4cacb1103fe4c6c49cc78304b924ce66a8b1092570554a4848ed8aca0492448c5ad2cc120862b197cc903f207c2a0853b2259207e78785331e2101fe03f82d714224d1a40dc4bb0e4120663bb8a6a901f36fc9e040f981f237e2146c037051a5582405c037054e3524660476781f628c4a594739822a2e4a346c375115d166e1d089da89ef507c49542f9810a0b0204ed37326ca3982029c60f013a13dc3468717096a12ec02989b2813b183c27b87390e2e195c16f800b013a1b4425a98630ece0be42cd44f79bee13dc4d942e385be002c17147bbb0be2edc68247398382185227bc2df0dbe13dc2118429000a2b4c2488d7489ef195c0bf87790efe1c5c16f800b268e523c27b87391d820be6339805305f22c22237c05d19590f2e41686750b45089e3308563199d07b61258fa0822315bc9c2410f808a15949c2408f8cba60c4ba68a0e80f745b403d849322e901ee8b6846f127245b4237807b20d2012c7f8822b1e5245b41e59169011e45cc25e84bb1d0a45dc06e82a7021d023e79483cb22d2111c03d906900963fc411582270a3a00ec8b681ed2f9a3a1406e807302e6023c40f8821101620640888c94879701ec8348ff1045645b425884b30795089e11390d6879712bc742917722e6037432782a72ebd089e03d90691fe2002411383cb130245821e5cf2900f641a47f88227001245b4070804b079645a40878e85097e45dc3508506821f111c01d81ed00e624f440f88211016206408743cb80f641a48b680e11fe2089c00484b31d0a12c48bb864f10360454b3c40fd856a325a03dc07b132a45d203dd0d700f6203c742407b8f76365c448916700f6092c9a78bcb2c263534964407b9122459c02c867508d661e43dd81f51fe2453c97a954f104601ec1a38f29008200a452780fd079639aa3ddc7bb22ee12fc49947bba2b2435c0048ff10c9e23b48b084bd22da45cc386803104721eec9934995892645b2407c80f12674584476c48722d9203e407917701b63fc411c88ed12663ca449cd31b22e212448b64933a29e0d1c7f848ed8cae002412582cb05be1b7c55f480f81b63fc411c80090062193cc0e967910b221540b5881d104a22dc4408091000e01a4407914f049623b4161830f0e0a1e0c7d0917109164582407cff10062050c79481250a3a23fc0a4880f22c123b69a79167112311ec8b64853952e0e3c56a480f8d2615948b8461b9982330c429861b101d21ee43d848b1ce521ee911849524391b2e5378ad281d703ac43d86ca8eab49dcc2f462780ba2244b1594ff0c4e1d5246fd3690feb4d0c9b593f48c4f2244a7f962b00ba189c3fa8a328c4f383cc1c8a2f0cbe1ab46b8889129fe58ac02e82d30fea4e1c313489180ba03a425c84bf11221ab4a668d71018e189c6e4489181d251dc73b47f58012285c02e87f5112258ac3aad2c91b361d52448d47701d11fd63fa81e5263a1ab4a6697028feb4d7cb1598390d5a35c47078a2f0cba1fd4a548e1508460f041dc91ad00ba5a5c4fa8eba8feb58ac21182d326be0efc8d692b11ce91c669528ec68df32cdcb9b8f3e8c6b008c34786951329171e77b8a0a8b7b56942de458f8fb6163c3cf879d18ad16f6040819e8b1f055c3ed4587806e54e452245839a6e519430f44f7951a384a271c207135a018226ec41920c1117e12b817e82c32444a8b816080bf017c82f444d84be60c221ac153279d0d8e0ff8b1103ea396a030c061164d0bbe3b2948c85db0ef420b406180c62abc176940500c10bb60319745155d01860318aaf05be2eac5d6880505de0bb40308b9b08be2e9c0998ba50b520d8c5d180c12a0a2e2434387f486c72e940318aaf05be2eac177843508be2e9c1b193612a324f642ea849708461d041b18781146a10ec3c785c707a24dc45d4893909ee16f2177cba120ae0b7c5d5845f174e16acba282ed08be2e9c099963b07321132176c06117360bb45d0858f05e240b2176c0612d7e2e6c5c482ed05de40ba21ac0611736018c55782df175610d42c782ef2a0a2e2221ac4dd00c62abc16f8bab0b022e940308b9b08be2e9c1b189bd00ce2e24a828ba103b610d47d884270eca6204ae887870d0654f434a868f184a29545d48dd1175a13dc3d38b9f082a0f648e8847b05e510d60318aaf00ce2e24a828ba103b613740308b9b05be2eac376845f174e16045d285a9026610d445388e109c624cc34184810b0e1e1a271c47b210513760318aaf05be2eac22f8ba70b022e942d481330712019c5c483a5174258ec22641eb8f0e07ac38c4061a0ae138c0308ba108be2e9c09983631b92083c0ff8b9d1f6216ac3ad95071122238cb2b86f880c307a41b19503171213740308aae89bb10a4a8c964509ba27d2271c06717111376a8281e72c8a031c9af83a105c23f2c6c6445f8b6a18d21b1c80106c62c9c7ba8ba30dea1bf45d584f1155e079ca8c8da72e8a4f6406494051d3213742d28ba7174a17545d68ba909c604cc27b845f14e6160c0a688df11da4e527bac4ed09d640ba37cd41117450d8e83d8b2706c61a0c8408bab00ba1ba40338b892a0a2e840ed8399126518d6a8c905686c742045d587fd1eea1be45d183630f160e2431a907306c7) (ReplayFast.packedGroup 6 0x2154984882510a24afcb3d8841144908b64de87fb084a10a4211822d10f217543ff89330fb64fb42084933932a014a3ffc9bd2662108c3ff87fb1c7621e42ea8425085224cc24793ec9267108c4de9331085224cc4c8435b9622344c1ad8d1690f308b44de8d4f10f2331c65f833d19c521e61168d4f10f2110c6958e1f067a3642221c4250846110a43cc261045a218400489bd084a10a42118de110f206642078413057a1ec4aad8a7b1a623484afe8073122a20944234a7b8012260428e959490f31fec21288010ffe10a421188790fb634ac0b584110b0e0af4aad8dea845b00244de826116221094400842914f608b46798d2b143a214442c92bf104a33dc70e8b2f293a356a67bc1cb084a0704214842304e21f546ad841302d62892679c26110c2002467989810efe109c2118d1712660e32679c2610a661df40024cbd84c235ec0048cf31a9e364c67b8cbd1c3234b443089810a6600143c0832f1b4533de6968e2319e6353c19e8d9299e734b46808cf31c46358419d8d9299e734b41a98d0082e305c4030422d845a33b64de8204913310940e081c708460674396484183aa4c44af58cdd144a187c2ee880511322104a8d4ce999d20d4c6b14ce78f92263a66cc6751f3d33562c58ddc87eb0fd41fb80928c8f335434a868f0bfe191a66ac5ff0fbe16dc7094ccd8ed6217a0b8c1711ea238fc0bb8f908b833cd42e04a6385be2d020bac0e115c105c6531817502e23b12531ce9f02e647c23a1ca6323d1024604887430a8614ac92e4a4b9482292c627854124c532ce5ce871e985b44143cc97ce983705c46b54c0f9c7a3c4c7c7800920020182590d01f2f6e124c80f4abd927e2af42ec8b2097db00c40178edc97970b7c19183bb1ce203fcade4bc787461cec4fa423d847a3c4c11f8ed0847b3b4411e8f030f063c3c2488f0a978b4e04973832692574c649e5479b8f3624aa5e0c0452b1110d62ec84348b2f06f42cb4a7b997a2f1a462c9bd14f51a363fe868c8b9f16c42e7421b844218b40fa8621118a086a58acb1504ad0dde2138376976f19647ae4b6785be2d9a5d6c4291fad2eae8038ce696df2dbc12b4ba9a71e303a5d3c42917810b66ab582d8974b0f447e84285937a0a122cbc1c90b2d021e0438eca974319646794b9f8cba399a5caccdb0fb52e462db861097130b044cd82b88153077c05480e7081a181216bcf012fdd0a760228559279105960b285b51711059637086ad03ee2e7c3fc829d1b9a059214ecb9f05ae017414e85fb17121ab4a66827b0106005c20f8c4902ca4f9c4cd86bb05924b7c9af8251135a4a645c88b97155a2e3c5ca846110123e525cfc6e11a1a1ab40fb8b9f288e1e8c66c4b9f82ca1b8435681f70f8e37325cdc3ef1999146e835851a936b074c0ea81d7153d059614e85fb0dc24f9c5c48d0d13361ab40fb940127ea06fc5cf87df136a2de42db845113ea38ec5cd8ba10772116c53c8f810e7e0594258926c974741b48274ba18d5a533413d8b9381062e4a5cfc5fb0f4616045cd45318a622e7c034852b1d792e7e29485431c71145682085151dd214ac82145158a52150c76f429d971216d42fd86e127ce2e24686899b0d5a07dc14e87d50f9e57a43bb8e950b6e4b545178b9b07721cfc0b284b101061c040d997ce82cb059428a801107de5e1a5cdcdb1270e558c5c9c00f2f0d0a76a0081bf0bf61b8468686ad03ee0a744dc862d0ce619d4af48dfb0f4628cc5c94b89960a2e225c9cd0d0d5a07dca2398170f4657a44dc4b898d5a35c4aa5865f1f49266e9a5899a8b2316448114b379b62604250cd1231fa60d2486f49b1943226c474781711e71266ea6680e884e31ab41598cb304e1199eb74843a852339547e082913025167ec3c824e8b3b167c333859c8f9b1bf465184e48953446c249912e89430d4c911428d858230b415e42418f9a184a0b6c991091e10e2048c743208d01a60348f7c80d70a9c4c0406980d2121c7b140699efa2e4c7be8b3700d212cc72080dd095e3e4c2588f991a12196c23d8f6d1336136c96a84a901223cfc0358ee909420a9cb3d96791dfe05dc7a99025216501a659b865b1efa11ec7b680690ce61a640488f7102da093211ad25f25ca0a320b6cb370cb611ec7b6899b099e024479f806b291216cc78b8ee92f9a1864720406b966e196c0348225046a01aa048c783166d01ae1658ef280d32e6c78b8b891c82036c016800904823e643828d0b1a0e3ba411c84a1303a214442c885501de2074412888126120c4418782c3173e3e4c166967b2cf2000c04886c90c3a1a6c77f816d02de001c035806d04fe09ec03483a91aa201ec0f98ced29d12e7e78b82411f322e247208ee9183612bc7b84b9389223e325c4cee91e2e08e40048241094200c40fe885526123e643828b89262e3dc25c4cb8909663d8a120cf17172609141208f971e7e2e763c1805297272e4c72084bf17372e247b14b938dbe2e4c59bcb371f2d2e4e16f86971e2e3df400480df157d2e262438f7c966f124c7be4b27865e01ea584c5b530852abe445871e89c706942714a7399ee0d4c70345cb8012172a537c1a500c1016632e80590cfe11ac2c884692aa207d4a47863f0e5e1ccca2f87010d4904163988104870707241c1830091af01042fc88d68a3f29bc28f910094df149c299912494d7)))) (q (q (ReplayFast.packedGroup 6 0x2e1249bc005141d24ce00289f4924f001458d48f1800a270a472c00524ed00560028014913300146b64879800a33e2434c00519dd21860028a3490af0014c364841800a523a418c005299d20ae0028cd0902300144344803800a4b52400c005126d1ffe00295be80ef001403b47fb800a61723d6c0052e491b2e00295e88d870014a6a469b800a4d1a311c00514a9181600292e28bfb001496945f3800a200a0e7c005039d172e24a96528b071c8434b85828b0f50bc1d3458385be160c0328b3a8b072b1c0338a9e8afb32d465b8c990fe62f422bcc00505aa33e2138c54104e114261a38f1c8a07158ca2244f7869201a224cc00509310f561ea80611666310226bc1492ea5128e0048fd9054a44ea22ac1d32d95112630885f50bfa0492223c005072216d43614427801e109a221c78b0d2a246a214c20f291609a458f4427803e40a2212c9cf1959108e2d9876303410f96008831d1b1d0f1e18d89ad14dd030e39680c3075d0eae29c853b00d10d6e00286570ee21a3ca478cdb0c6d0be6418847f09164702162c40b186e264215fd4890a123e8a139c2731ea23b5c7a382bf1e8a1a842838f04857f09d47a084b31c663b5c1398f51057e607478242bf90b220941398f511e8e23c477c8ed7054e193c01b8d951e8a03740018d0f10ae246442888d304ea3d0415f8f4f0cb612447a5847b1e8619cc9cf8723058a003422e84af1b3214747a6954100d10b1615f8f4f04ea3d04a9e953f0afa3d2422485030bb212bc7a642bf89263d1a119d2bf10ba08ca154c25d13210a3e1478db884e314fc03441ad835a02b45c481ad9e8e3c1413881ad09263d3a0d6c05d01d212cc23d93611e86079c0d642739e8e09c425d827309623d147a384bf1c66197c782849308f63d3c7a1857308ba003476b938f047209de267861884eb121c7a342739e8e09c62438f40846b134411a426186820cb41a18ed283c313b42788ca6839b2a1c6a1419b9dce3b443848ee48187099c1e381c509ed029e00282df03c20a040e68f1f018e390c13082df0502073478f81e11c8607240cd824b0c06031c14081cd1e3e030c0cd8277018a029a130c07f0499029e053827483c300240f08fd3045b124c7ec41e18502073478f86230c56031c061827703ee002406481c9037e07144158ccf2d2e010c16b82ff150615942a682a502120ee44d141cd89ae073426b80c9037e06b423d8952839b124c6ed41cb83c20e9a0dac1b5038f046c59241c1aa6a18949c9419d888e01cc40840df936a5b1c5964005800a037c0e09552800b06740e681c10852108c0e3800501da2642002cb1103fe001412841c7800a200438f4005800a0b7c0ce88012906072a002c19d162207fc0e681c10852108c0768de3132255cc12685ad0f0600120cec2731a22353c6b280df28f20cf46bf40df81be1234130416d87ba2bea06fc0df033a071c0b68d5d04e2337c21484252ab637b44308d2d1b9625246ff416d845a0aa41388429084a556c0b68dab199609844308d190caa25246d6416d82da0b04372889882db4cc458881ff038210a4160893302da123c12642a9845a0ae4138c08519d908b64ec81cb88522c440ff842304e21b2a0e3c19d01be098421284291ad6352caad8d73038e511c6a282791afa331434d864d0552109421188611a22161c82e83f107c9071e0e389bd039608166eb82c0839735ac0e38d671a9e0cb46b241c7838e375c17c8204838f0a040e3822d0409071e21484252ab635cc13082051a22285432a8586833b072c12c80df162207fc21281c1038e10a421182050b9602140ce82b900c208b416286cb183a307c1eb8db3266209c634b96208397072c12c80df04c2109421189bd10c2172c15c82711af635ac6888cc51afa24cc32a88e52cf601c442c882528ae05ac2f984f11ae909c64de8b11084a07040e3842908460b1460e8c1f04e20f5c1ec80610c0a30a2138c9bd0852108c6d98db7266224ccb1041cb8d76037c12c8271137a1eb415f810b04c22c44212842910c20d6c1628c1d0396128c66583ab198d072e212842916220b1460e8423183e193401c87fb039634641ec858286b71aec06f82590f5a098468887fb198909c635d825901be09840e081c70576081469d8085033a01840e5822d983633aa0e5cb11084a10a421182c5165e307c60e92bf07ae214450e8d1881bf32f41168443039607042148423040a021499887ff108209c436f8927091e1b9443c835b2a62037c2bc957281bf081413084551b8233a4b3d80df14e50d6e214842315f2109c5728927040a02140048261084a0704587835b02d625ac32a89810e8a161c25a8df090f321043ff86df1ac2081404293310016002413084270852108c4c8892715ca123c1ad86d513021df462b80050e6233ea420c7ff040a02142128429057a556c1028085098d1ffe1028085266210a4211962110022c440ff98230d95110e116827399d609cc6b08d7f06a63442139cd6506763442116ccbd045a10a40e081cb0ffe35f41388d4b137a33141308d110caa218401c827303fa21644128a2502d624cc6a78d65084a108c207841308860cbc24787d51bcd1ffe1308cbd045a344432a8861137a331401c827303fa2154984810b084a10a421187fb1a96556c6b985872a6e57f23fdc655007207f442c88b726de) (q (ReplayFast.packedGroup 6 0x1b3c4af40ed91324e3a053c0a701d901fe9a5807e835b11fc88540c587320e2c5b140b982420932054c3e907ce018203fc0c500fe10ac16f80a91f4e31cc5ad81db07325db445588cd0171031605483d100fe10ac16f8fa707d24a1c5d840a9835a0314611807f03f62ec405483eb18e907ee0d683e900fd06b603f8b5b03b60b7c63993e9115623340628c2301730b7c6399519015a5ebc2da9615017231bc9ee8c6a818b01fc16f8c7310122d6c0ed80c527d2229449293d91d3250142ea8c710d8231d2062c3e700ff094c0d6950517ea079403f9833184600240fd843f087a4a8462c8a7318be0c547e3407f84a62dc40d6950517ea0e6c16f8c7303ca09f40429645087e10f407294c918b2363406480c5253231ac3c18779271e1bac2d08c6f00fe56bc1fd8c752062317a03fc1ad03ca10f4b22825318462d9c03f929684fb094c5b88bb1022a04940d6950517ea079421f827d1b1a38b41188e2884fb094c5b88bb1022a04945fa80ad184600244bb427b91ca254a129d31d035b318c4358c3b29be2f0c09295b507e643340d6424787ba3672089cb05022604ae3be812a847b2084307412b84f6543c089823d280a002c9f385fb286e1d443a49479199e1174007801125d609f41c88cff160a276c1e586af0c2606ec0df812b095a2a446fd89f510c226bc1298247109226c45c68b8f07a65dea1e5c6e50bf6132213ec1130f022c1213dc5fb04f6044c307877d0bf61b6ca02800b0e3e60bc37986f1172909ee58281130f02044c2fd827b044e183a13dc11328f209ec13e87d50f9608f4a0293e7160a158c430877d0796094c22cd2971b0d0f2e02e929704ae5c6c5fe8f088643263c55c863f14f21ae213dc11304fa1f2c582886104fa2c14089823d280a1ac43e5800b0a06003c6e6827a84fb044c11e85fb064205943f0879f0f4609f40078503055e1172190c23d280a002c9f385fb286e0c841e587e10da612fc3098207037a06fc030824d0b461db410c8a5b157e27c49ba43cb8642044c11e940500164f9c2fd94370ff226b43d187a114a60b7469d962100c209340bf83cb0ac62f8c5ee8bdf17ce0f5c2ec43218226501400585fb06421f844c786d319b50c86089823d280a002c2fd9437135a294c33a8321008a010c12b94ff078d0c8611e94050016294c33a845f0a06044a156d04d0f823c3429480688433017496496208227086428e823d08ba004419082ad0dca543c0898830855b0c8410c851d047a17ec22e801127ce50dc5b984b10db605943098e1b03760ab4bc488f28643086428e823d0bf60c8422e8011001a5f349f38125286e501428a845916e61b6c0b28fef0a361fe43d187cf0ffe0cfa28dc51d024a14c406e898300d2194c04886cb0b6a5fac51b822508f659ec77d4459843214742fd8321047a117400797cd280a002c37287db12fe1e743398b0d11361322048c4590122148c034432186424f9c10c851d024a08f4a0285fb286e333c22e800d13521e8ca8787df0fb612c40b2860f0c26386c0dd88f30a363fbc228851d024a14c406e898300d228dc317847b092614a491c49f79ab222ba4d4c2190a3a08f422e801127ce04942fd9437135220c428a8b0f081e27dc3ff8886961f17ec9f382190a3a049411e845d00221b94ad187ff202526a69f3943702262c3c4d44831a7ce17eca1b8831055a5934587c6e5081d2c36b798dfa8643530438f4129864204a4034828d867601ea094c33d0251086611e940500164f9c2fd9437161a06a4667845d001e004458787e30fb6568c4bf879f0f461ffc2079401037a543410c828c961f06a49f38125161d00d606d8034961b17ec2b98b0d047a501400593e70bf650dc667812508ba003c58787e30fb625fc3cf87a30e76103c14681f112ba1a3c7134b0f847a11740068b0d0bf650dca0286e509622b6c30786130b6a06fc20f86e11ca52c36a608dc48dc3078482843b5a5f60ed40a88bce8c5f3e0c2408f6488b3024482380690a523dfa11ec6e10bf619843ed87e3047a18bc22c84c895f74f9c0924a8786e61cea3e0d04d0a56150c89544598dc217ec33087db0fc608f431794370f464f9c20781131cfa4d6454394dc847b50dc37085fb0cc21f8c3ed87a327ce103c32d957707a2568c22c9405057a02142598613037e4b2427281250cc2196c11e899104a2095c7ea9012847b0494330865b047a094412b8fd503e108f6330865b15f608f46088c1518121f04565423d824a196c11e898303c23f1257dc12517a6124c7264a878cb6198422890228bb317648794a83822a09ca53dcb0d0d9100160028bc694e700145e54105800a041203fc00500fd276e00289da9033001440c4241800a0902527c005149d29be0028d6e94ab00146a9408f800a023a353c0050d4d0b8e00282e2813b001404e4755800a1d52090c005024126e600289b8946f001482c4379800a0de251ac0051b0928960028dd293bf00144ef4a1d800a3a9215bc005056d28560028e86941f001458a4a01800a3c624fac0051f65165e002859693b300147b549cf800a2eda4e1c0051dd9171600285c4937b00145d049b5800a3e6a439c00510e5062e002818a8c6f001431b49ad800a3a8a4d1c0051c9d1abe00286ae85f7001417d4995800a28024afc00512bd1466002851892d7001451b4953800a) (ReplayFast.packedGroup 6 0x1d3c17187510e664f9c239840307de0c9c1dc87d70f9607e4c408a9114f2130c03e8e6f20ea080c14c42e38ea20b8a244c98f043d11ce08987330652007c3eb9605064a07e426187cb31022a447374383964227e41a697e0865b0b7c0058a6082f70b0c0bd8a7885c719846674025804a4d5a06cc02501b106e601281b885730094494403d8f9617ca01dc03b007a3f3201dc03f00763c1a0acc159174a399476842b59316363a14ed39d14d909c636986731371090e0f88373124108a60bd8009140908268dc8fff067a452a0e0cc4f1482292c1388f86828f1bdc3b4961d04b903d625f80f50dbe284c38f40f585be002c34b868b00a61c5c25f87830eee21f44208db105f609741c192c919b103ce32c87fb0c7d0256571806316a9009607a883b004a1df404a402581ea20ec4e58025091a274a012c0f3004904066de882281eb122c4e98101004a12f44e0860b097e12cc07a8931125a51cc95e82b8820327bc24581c113a503d604a8661004a333c2ab890681e7010c281809480e7197436988690c7d0096039894b012a00944f780f30ada040449880f5132e07e494587330eca1234114829c81eb01cc0808453098e04044988095004a27bc07980731296082448380f5102a22d49b7852110761df40a3422993961abc6bb8f5902ef1b2c66d4147891a272a080c095004a27bc079955f132e04041148073028e122c41d4147812a1e04196897c8203025470889ee81e700944f78073012a181c30480f3126204040bb82290faa051c4aa8907191622c446984fb0e4615cc699417782022704039894b0c0e05dc12141478ab61cc427c4101938201cc29389070a6620ec01289ef012a1cc49c9847510d903ce039845327f500964a580730072181c0a38931004a27042a082e311fd00960398025139603cc244883a81e7051c01289cb020221b404a80f3120e154c039873108a6162cab884c6820311cc0394025812a01cc012853b0efa20ea012c0950cb203cc4838553129601cc0a389310c9a1cc430586070a6224b467e9571004a040499b84a70ed618fc3be86730b41051e04a8073129618240a389cb056a12d4496877d0efe127441d897d117e14ec2e442b5929601cc30389c10a8205cc121c2b50bc1051e246807281e7252c039852f01e6235440a88bd11f222d49b789310c0e127449684b5310e2702039c94b012a274ca3c8661028e27bc4e5849b08ba090c4aa8011090220ec11f886d19aa241c03989c1097612bc14e893080e714ac0b9860700e6178449688fd0962216c660893089370254303851d0ad2155c4e08d8b120d090e24a89ca828f02544e9824328f2252c25789ef138205cc04a86070c121df43bf883b12fa14dc0a385e10b5e239c47b42439296090c496429d925a0a744aa447d935a0eceba68860857314ac079429d8c160ecc461885b104e0a9c6608065127908be2f5815d03c6067a0e0d479012903d639580f51309025604a88ad12960704117829d120e0ae44e9854520c627ba15cc095129612f40e0429d8a5a0a72117c1c1012a252c117829d897a274a117c1c1115a08bc498864b012a252c4aa803f08ae22c4961849b096e24b20e0c8ad045e24c44e081c1053a274c68e82b591f622d4291429d812a252c4e081c1045e24c445684b311ea24b20e0c22f126222b43da864b012a252c29f85350a86274c41d89ef2636272c259892d1b8e1c244f14095845e22b44988095138225540e0835313dd070615a883b0f6a0ae44e985d9120e156414e81c110d90ad62ec89070a6a347447d8913069e31b419e822912e21ca44cb429d8bb2241c3da82b913a6156414e883b08fa1a4c4e5429da63612044e54095915a08bc49885d9120e0a7441d854b12aa02544e982b5125a170c19e8996856b192c30582b50a610256257809512590a764aa829d010a169429c892d0bb2241c1a989ef067a1554294429d895e24b44aa80958c160ecc46188270bb2241c01b82a706a6025414e89ee8bb317644e9862f125a177c25789c08c5f182c1d988bf102a33d415a89548bb300e46d2429d82d60a7215ac64b054e3322039c0730c16181cc4285d8845f08bc15a824393c6002412142b5856a252a29cc94b13a620ec32885390a6108be117892c8bb3181cc4345c9828e23a42d742e3916a05cc697422f845e0ad4456894b05c612c44e942e385c6272c2ec89031172216c4aa956513c50b8e35586070c5e35c425a805313c627041718009120614fc45888b511a623ec67a85e1120e05cc2e489ef0aa2312a317c7b10572176625a89c08573181c481853f301d08be15a89e3045e0a044a584b1125a090e039849d25ca211a117c9e30572375c4e9897d0486272c32b85d90dbe089411782cb133d090e15c89d31bae25f44f182430bb30a044c089548a63127445d95fe85730ad445689d30a7e270415c853104520d3c4aa4531856625c215cc5450a720ae411489ef2d8220ea15cc25907a20ae2294c5c3132d127e2da804e856b22b415a84b9098212fc4b8892d13a6270424f853f258622c4291cc8b12a90ad64f18009299a0ad4305860709724b2c6228db109824fba28dc009047207f228ad635204d05b60b68ab4895b38844ae82c300fd0f9e6d486972ae50f2e03f8aeb00c62d6a1c5c4f52f6109f624782c084a7315c9b941fb8dae))) (q (ReplayFast.packedGroup 6 0x36bc42744d18882195401f867500aa08841bd8137027e1b34252927b00364cac28d885908ea22dca4495ff1d11129602a94030392120e32c85790e9605ec9644459816e05fc2b3801a88834da40924187830e063c0e7443f8b6a5dda21ec4fb2f05105eb73812504e50ffe16080b7078d0ff616f81211e410f56aa7857910450f0e72988c1012e1c241ddc35324b10ede2f983bd0ffd0ce600c939086233cf44a891be86030d341a7806885b30d2459342d7927e2af42ee85d684f7537472c42418f4e200a114d489049905d6004870d02e908763c18154843702d415e41fb890e462a0b4c151037222741db4155a79a032e0298812818f0024610406f9e66121c79680cb0cb601bc7188ccf090e3cb406580c7129e0552063c06f1c62121c79680cb018e01a4410815589223cda063c0c709ea1d044d540c7890e3cb403784bd1c6101be76a80c71e763c0c2438f2d047201bc329864f00d23cf42588f310c32133c2688f2f30f21df412680531e4101be78182390012037401684871e5a146c23d894910b22154798882511a2220498484b11e7a1c349908d0f0d8e1b24188806d0d3a075c1f8890100de13ca065cf3b018f124c79940b78012017405b80cb0e0a020459a815503d246b49af843f07120f445ed8131018e4a841ff80610c4e2fac0e98115029620d441f801d17ce4bb43bd87790c225d1c2f29594818f02dc040800903d210fc5ed935f07a246b41c48b3500ba2f7442b8315018e4f9c2fc8beb17c604643a28bcd00f62f9c3c0888c82ab02dc04080090b4a05fc1d08bdb02d22f7459a81e926be18441e885d503f62f9c0aa94b7113a210ca5e977700c107ee2f58713082d05a605b8081001216940bf8b3501960174950806103a604540f4935f0c220ffc5f5880502d22f9c97685e50eea2f8c09281a78e8a01a20b4cbeb02a61e543c885f517c5032e00480cb17d22cd416f8063157d032e04080b6818f02dc9af9437082d02de05b82df2696309a05bd4ff15a608a402e871f0d16204c53a80531966200c50f86a9146612ac3dd82fb10fe180c9b481bd082a0f5430984bb13c902c60fd844080cb01942d19689253101969af8225010201949b19313105a05fc0df877d05ae2482032c22526be020421b806507fa02dc06381c505ae02c40f840c7844a4d7c21b80b700ca0ff4952875504f602c4040896903e218ec709833d11da1b1205bc73b077609ea058c225254a02043bf824080cb4d7c21b822501020b640b493e700ca07c410e822527ce4d7c21b82d903ea069c0e281c9019e031c18080cb04f64d9c6df85ed033e02c4014850b016d069e3c081a700aa062c30841a7a7ce254c110821b0c564d9c6df85ed0b790196112935f086e02040b481870eaa0b644b48927032a069c032416985b207d420b816905da07c41b3812505ae254c94a80c70f9e235c22c42ed8eea00f43a4874f14f10b5e1b38cbb12a661cc10d42418f020b5a066c34f067102061128241019a4a64241843d05da20b49af92a500ba10dc0408e451c1a58aa040c4e907fe02049df821d843a249c1e189c481031adc04083c104f50bb621e805d019a1d9433483a12b0e56dcc40803d26c60bb221ec0cd087a0e84b82443d84820894066929909d2177c21e8409131e0fec252443d8482033494c8225254a177c37e98710879177e11280cd25320904725821c89070334c248240819b46b43048241044a0e842418e4b0199120e65992dc819b089472185df081658ac00582410906196c7908ecf019a12cc4f9460980ba090438086f50ffa0894c06840b090610ec2d183fb235e336400c8328890708941d08783258a251c02f848311dd181e3b886af01e5177e12080c92601090612085df30de1c82032c06700ca32422efc5df2a121fd48d686090f06181c118987903da148a303c6070bbe5424afd8a028c0f46b4304877f044a102c3c183a10bbe0c1c303935507f60c9498e92c512120bf479098748c0f46b42ef95090c0e260a304c5df2a12182430595fb1d3a18be12296ee8c174a648d683a10bbe08940f280ad1b1918262ef95090fe9181e9af843726fd177e8d683a100ba4d0c9fa935f0f021e0c49996c10e764022120c2250bbe181c02e8627235a4d0c0f4877b0481181e2ef91ad0bc3326c9fa45df8dbe017465991ac89f7121c27d45d993760e322e4c1332db916be3e485f281a31e9c9b9402789ca034401345a18356200a2b6c4b12345011e09280468ab3339c6df45438012250201ac0090069138e20c84e28a8324e46e7453998920af229bc7eb0e625b5a29ac739164a046c59f4533903e3c1c29b91008a630ebc20c975a8a5f122c24a922083030b7c0058a610dea4e3c02b81808003000453d452b9dc215148244529922215d2293c4131aa21062291d451091611fc7aa417180120b040d2817089f7483423d920089ef234c392442f885e304a25ac3d130562972253cd51100112761a384f6854b44847e98281054a25b4b2090ee8937235c1f7927488e71944c024375975e5e2a118c23904623b320b6c3d1063a0b8cb7d8307060a05b218ed4ff289e2642171c2e3171e0f7460042e387d2320a14cc01f063a09fa0fcc37506fa093203ec7d500fa1f5c9ec407d822601f43eb84cc80fb1ccc9f3847308060fbc19387cb03f201f43a78cf080fb) (q (ReplayFast.packedGroup 6 0x186a0d6c2732ef60d1c1988fe081ab03540d641758e6601f43ab40d581aa05d40e1877f2245070e7e980d51d3506b688f81c3092a446a088c045022103560e1911b01aa125488f40d58386373c06a911d0cb6038e2b5953481ab07347e981c32236038c029947922460d2486f80d5035a03ec346865b008a0ff479083a52afa210412f93e70dcd038e07194792245038e7e991210f6a1d041a490df00621754071870505be1a5c4b382a509fa017c06a837301f6269c50040e39fa6070c3a0834921be196c022911b01aa403c07180fb0d1a11fc885867307fa3c8451a82a507461d9c04a41cd838643f4245911a8387073478581c30f061df450c41cda0aa073489141c3a23e5f9c0e1810f01a9070e0e68f0b28f2070a0e6c10b12e61e0486f41c38efa5fa20c0c6732cd505d64b990de82df5d4c26b890482d31f1c2f9414180a61c5c2d040efae3604940374071868a0d0c034406d81960b2a016d1a503f6438401691a5096612fc8d191b50d42141c7fe402da34a03bc8d98169005a014cbf5824d050643847fe8e8d090e462c036919b096261e413b91a280db01b484e8ffd1d1a121c8c5816913c208d42b6402d9d1a01b484e8071050643847938ffd005a03bc8d986730cea41f48388def041901b607791b302821a3c0364141828205a4159843b133645f435681f713c23ff40b786550ca6462c8db94790976336c25a416f81de46cc0b480530282266cbf5824d056610ec8be81f713c243847fe8e8d005a146c42c882502de0b546248daf15220fd457c416f937a3bba0b4cf271ffa3a3401680ef236620348da864f149201b41128cc110aa4694984901b1b2a11ec84e91a3233607dc35b86730c7e1fc426d89bd236e43842a184af236105060b48141236905a64f090e101de46cc0bf8697044a3c9c7fe8e8d02d212c48d280e923462b84275861882d3438407791b302fe1a5c02e96ed13c208947fe8e8d101a462c32a84752cf6466c138954b2139050687080ef236605fc34b91a501d205d2084c7f1273d03be24991a480db20345249759234a11ec8cd8f210302014c38e4003800601b400c801f002207d43be877107aa5c6400dc01b18fd000e03680030cb20064c2f8675044600440fa845d0ee21d2c2bc855708c6120c42086af14f2071435c81090f4e34e2036c06d2a4103961a9806e80db0044036809f8cb62f5a036c06f090e016e8c983531fe900ae0658698803754f45ba400380061b340de837b00aa072443981410b6a0c9c39b89610f11000e00d877d0036196400181bd039200ac07286970d9a070c33a809f2a0605a40b7806f0d665b340e6805b00da1eb46f1813f01dd016e0e481bd0386004400f845d0c72016a0e6c6cd0036027c0b7806f16ea5b320b7c6cd01ee2f047db4169800606f400d869703921b34015809f2a0603940b486b321c203dc5e08b7482d3017443c8218813f015433a953d0b2a4b9c1ea401b80061b3433a812901ee027c00d816925f211fc7fb859530f232943808425008a05ae2458ce482d304a407b8e032cd6597200dc6cd0006027c09480f70cea006c0b48e032cd6339423a91a082d304a497c816908fe46820b4c0f70b2a61e46528701091610940228d688037027c3668003025219d419e812d228a59ac97c848b1ad2196c6af8045003616642148ca4825b04a423a847f1ad24c6c97c401b813e1b34001802b003604a402a81c9037a070c0fa882b144a04b43fe87f9147a07345348dae825b0cf409480f7084a0114672848b08ea4be42c99144813f1b34001802b003604a40de81c901ca1a5c02a81c300ba027c10792c9025a20aa09cd79701b63a0419e8e48825b1d8c223409f803602668d6962080571b3404c812901ee00aa04cc6cd013203dc03780110cea06f40e481c3003e016c09c86590efa522424196cd199e2dd204dc9832b6a0c244df409980061a5c02a86cd039206f40e1867503ea1df4a81809b013e1acc02e89cf090602643d6409f9b862f04995974f118a1d444d089fb13b9026603786b317020264504409b800606f434b86752a061df402a86cd038607d404d809f2e9e01bc359806d1bc61eb42df813f10c603be2d58c6480db1df432c80550392083c52b814107aa1cc43f5402b82524cac93d40038d9a000c33a802b00aa08841bd94030392120c09440038cea00ac268805504420dec09b835928061b340e4812d08b212947e4828124f64cac724814f2592213c12c82b3008a400c06d802d200a3f7c39392811a2a14747fa936f116222e445980ef11a6209c984809319c2000c42381f300da05a4104879b0aaa14047fd416982de250c34f8168829f19d437b97eb147900ae268867500aa08841bd81370d9a07240de84e9102204946e184f3200a3f24015804502d63924672927b0012036caca8209029e11ca274c4d10cea0154110837b026e04fca0186cd037a01bc0948fc91bba13a47fd86f726261df425685251ff913a633a81f5139d1346268867500aa08841bd81370d9a07240de81f509d213cc03786b3067602dc11c84fb013e14d227dc0e51d02036c5658119152913ce33a8055044204dca0186cd1b861df40aa857902fe5fac15e44e98cea134402a822106f61b34220812889a319d402a822106f604dca0186cd0a3a129400d8129016e13446b48565008a) (ReplayFast.packedGroup 6 0x24cc307444798aa0a445a940d796a6111c8d68c3f185e0e4c077852118a2127c3a880d718a914868d68c3f072616ac2db802c888f2d4c9f3829118a9109606a82bd016d0dee77e837b2cbd04a609484250692111a038c0710cc9147e7de82368a372de43c541b58e7206d2285d6a927f113a621a87ed09d1141ea0b80b684671a8c53f8233121d14061229408831b065c0c6861283d7350c0f542b7a9ca0ada0cac2bb032a0af227dd43716e513ce16c8974819b0334941427789b609da0f2c3dd03c900761fb801c818f136c06344e98b521722147c64f051d01c603886f889bb00c428d43e5803e0f92082c54f0209136e9a5906489af044c38844d18e6a165a264cd81105912d61c48848894b008c30644a38b4a15c2241c1f713bd11661188eea820b0724082445583ee2872223c33308530d2c769442580d201ec1988128880f17d426443fd89e203521becad916810de6a2983f128de1f0a053c0a701d10be64c48d2285cb26740d2897b00c10abe20893e7081d09d6329864f24b109c683f90c30d1248fa124c02d0a7601ba120c55326ed08361a3834104e906661a583491dcd064628f9127225a1484881416b8f0644120aacdbd1349053ebbb891b024904b62c0844081631ac435a869a809f2b1460083091805006e0e48d1e80270114009801b1bae0104009804f00360114007800d05821334b60819926860af416080b11aa2099c0968fa51e56092c6bc412d83223caa058c7bf099a104c13f85ef0fa20de2009d1ad0026013c022804100220034058812d04ba0df40aa9403029e28020aac12d0e421b7c00d412d816201040748013003601144c8812d2b8615744fc8c970692099caa18fb4825b004c00d80410022102c72b95330cae099c1658876816301040748013009e011400692f50162264479590232b861df405140b180361b7c00d80410582004c022800d04ba18c410f81552d821332009c257049a19d40278013041a02c43b28125049216dc22140b180360104160804f049a083c00782bd2166095c106867500261a5409298810b6e1ac448d404f809e006c0228dd7016205ac128804f2d7e006c022804100260b0415e820d024a16dc096821316c209c4731963c82d7013c058801b008a004c34b877f0d2a1a3c3bc848f041a04940b596910c4505ae092804f0036011402080b10d2e09f424787790efe5afc0098bbf0a4e0b943d38c570e7e1554266404f81625afc00d80410026003412682570cea1a54111820d024a013c2db8b610daa246a096d54f08ed02c605891ad008a006c6eb80b10036010420381250b6e006c02082c1016210dc22440b1874e0be40588241132102c600d804101620af41358267058204b4009816b041a104a0b5c7cb0e9e3732096c0110036010405882bd04ce0c8c1c68045025a05ac016412d85f2006c02080b1057a0114008800d071a04b495285a32016264413394a906464e3c1578139159e2b145619191062a1c248a642af80360104160800d0ace1dcc2348677007a36fa096c38d05f2006c02080b1057a004400682af30be168c805899104ce0c8c3be8139158a2b0c18a8fdf025a451217cc0b1008a00341d3825d134e617c38d40b1874e003402280b104ba4a94c2f82af871a01148ce40b1808a006c247800d055e617c11092a5016211dc310862d0cfa19e40b485670ead0abe1208991008a006c24785a3055e325c16e97ed16724672157c2411322011400d848f0b46083413382b305c6321c157879925be248a157c8390efa0be2120d41700350836009800f001a047422040b1b0be1c62027c04f15f502561358bac809f006c2db86e5055d006e0228013001a02dc02e88df012a02c434b900b04ee1a54347829104121d4408f8a530c46083434d8803009e3ea41c7801a823f1d9434a862281cf1dfc09040b1812a02dc022825704a202c49a581210f02156c65284768163025408f88df008a02c42d2984d0a6102c605b8257074609440ff83890012025408f806111be0114009810b01ce090426e805d0162324c106875908aa04c4b5842418b6e0252073c277018e16dc0aa409591be017405b800904820e2407383fd024a4f9c499878f012a09dc5a58a97169e2d54a9281dd0e8a0fac35d8a8e812b0024148809487fb5ddc09240e7848202dc02080e72696048409281df27ce36fc3bf8a0e8483090405b82570d2e093446f8045008200340749621041e3cac4d983f587aa127a120c04101d202dc12b824d0d2e237c02e80450082004c00796210482200c9df85d31d910f1e0f486132d824d0a1d6ca4d1d063d8429e922486f70b6477e43458ec21e2a1a1c68f139d0a96330873306590a8e3a58a8b0c090a469b480d78012018408a83f7016e1ec4b5f841904e6049406b9745022a0fdc56b83992d56201c4558843003a2b7c2e78add051716ac01040d799761ec420c80d7292a0eb2141c11500c10836004820d15a909de004965516a509c64d18cda80cb01948d64241848252fc401423584821ddc4a2420d98560c24617420980122c62032d41700c907960a894b480cb0e8403281e52a0a0b7c5f480b728222f8427580d483cb03a4104899b03ca029a104c1e50412029c94b420981d212fc00482df2a0a30b20fdd81305220a2c1518e6883e7002425190f4839b0b041e341c38c9e))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c93a41a38d2e1dfc3be825d019633620ceced113023c1a0bcc02f1db105764c880d4823f050c7ab40958cae0252051c7652589025633a814103ea028c32d8fa103da25fc31a84bd08060af404a955b07c6057408f8daf0c52003c14d415daa9e55a4b2740a382ba5224051824b093d0576051824b087a26cc1ca81f5298a163c1a4835326d601ba051c0a32912584c6ab876302ba14645c1415d8fc612dc16040a38282102c4d9878302ba100c21e839501460d241a9953300dd057621e8395069e27920a0c15d0cea05040bc82df00161a442fd897e82f30b7c0058cdb0de204ba0a0c2df001605020aec2df001605742d0815d09ae1c5c3be95a3097a09743c1815d85be002c0d5868b0d22014c26b86970e3a1bd43788cdb0afe2e5438584bd0a8226cc05b97510812161a097c2df001606ac302410d8806518a05fd1ad074a019a03fcb7f00fe018c58b408d824a26fc037407f80ca505c05f93e7017e077c055808d02ba17c40d180ef16fe32640ed8cb7125e104445588cd0be201fc9f893ef194e125cae7847b28b902fe04680ef16fe32640ed807f05862f44a028cb7125e228c44a944b191a02fc04185e727dd02fe046807f01de2f44a028cb719322dfc0ed892f11462254a258c8d0832377a046d4df280a32d45e88153193203bc1f6807f05863e9c5bf81db08422a0465b857d125e105c2ed808d1156228c6ec884326660a549d78865021a067409780bf037105ae0a8839903ae0fa4098831505a210c43f287e710de07920b2c7e50fde1c520a7c03d082503d681d835324ad009e9b480270dbe009c36d814f01ea009c34b8a133045053e01380f50d2e375451582df0016197c25f9823279a06dc420805d09764fd43078cb909c63eb413c800f002e117428181790a9a4a1439f4079859201e2047c3ab249d009e01389ff27b2009e013808f040e123a047c08f004e1e047c2408f811e009e013865f022612ec9fa8cd3089a5d34290402781ea0e942478027160a50040df8165043205aa013c48f307207ec0a7977708a2222c20c83af004e11944c640279d82009a0fdc48f10324da420c81fa82b710640f1815a83f70ebcbf040f583f61b940fd80f5016e044c61641fb81ea07ec04781fb01ea1a9c05b821d0ef618dc32f8c2c843b4d0c75341fb81ea123c0fd820789760e2a0fdc0f509aa178412f40f581ea12ec36f80b705ce02dc88240f58dbe4da436d84d527ea03d45ce8a2b279a122400b8883299610641038d8681eb184c0df93f50dbe4da436886db09aa4b6407a8279082a08740fd8d8681eb184c0df92d90376183c9fa86d90dbe135400587830b6e03d40db82f91726532a1b5c36b1f7d135616f903709a90f6e1ed87a3075d07ee41484bf03f625ea26ac0e9097e02dc16f8c2c85cf2e743cc878305cd11d61fb8a8288db127428a834b1db611d476c44478f3e1e7462b815686db04944c1806e80cf111c033836c888f2b2c0cfc063167d056e300819f02b65d220fdc49303f50d6e36597ea829f014c35340c3903e14cc88140a58d2e0d6c3b88841014a002c62b872f0efa1dfc32c80c31f16258c8d697770c2a104c0dd83ce814b1a5c32c835b0ee218dc05280c38d2e19641ad87710c6e505c1ad87711082008c347877d0efe19644fe89632eee053c6fb8697035a030c6348dce86b71a5c37287d500460d6a084c673021110d644c84df08d910b615e8992870b1d941c281bd0c25108e92c8eb9207e2474920437d86f24da4b4493430b6e04940da93f510362c821abc3990e8a0464a7488a711120d5c45289251156210c40385dd0f8a5bf4132879319850de61be837900ca30321bcd5190b6e30540f38a630c264da428394010bce2e5c60c8c1702a60de220bc50b28a5085e0068017042e2c7a1bac3751461103eb5a80ee86eb0dd455d4407a4fe31841788afe8673162c19c953e8727004c9c2427f8c660c7c13f421d8f06014c10e8697142d087669d831b05020e4c10e9598872702c469d438b8f02183a129c7a50f52094a012c1510f2e009206bc7090012035a0e9c64f1f55071e39c81c682cf1194233862d0671042e32e8b9f0dcd03be5a9936901de5014b3740ef98aa2d4c030840f187e30c40778c531d3259ba077c80701ae2d4c0e98433114a249445588a11086229c47080ef18a2054c2ed89c709d25ec40be8741189a13d40858a4281df2d4c21f806103a603bc62a840f187e30c40b38c2f07260e2c4488c4c87170e2c06b9453115622843f985db1bb24fe404286bb092e101a0b3c0ef18aa018406b840f187e514c45588a1027e105c2d9842302cd105e077840f1862106420b440f921a46b21c5c5cf18a5059e973838b18a503be07785b1309903be03080d7189a03bc617838f286e30fc2c685b517aa314a077c0ef015250dc61f40efa86e105c3b78c4d00c2074c06b8c3f081e0e6421687a30b1a22ac2f98c53119a1ba40b3968d092e501457095ab188e02f427684d481af02dc06b8b5307461d94b5f805d291a58846d38c510b5630fc1cc8291005a31542db93e701dd035e05b844727ce035c9af8c3f16a602a420b87510c8d035e05b96b907a2111c9f3806101ae0e2402e842b03ae103c3d185f30a4a17542fb85e9189a314c08d89d7107a20fc47588a508621f9421a876318a1149606b805d0a43) (q (ReplayFast.packedGroup 6 0x106202fd31b0d2615ac3074045805601b402f89991f9e089469286cd0cea07d43bf865b004e011405588cf1f4102ae07d83732afa29940e582b680db02ac112802b1f9e266402f865b0f0601b2055c0ab04720352055c2251dba02ac81d899900be1dfc962903f06e6397a055c6831f9d013613f826f06510126338866f132a60e2015c0d5019e03cc08f82c301fa19cc0268c972046099c08e802b0c82189432c920d203a08e426e885110ba1d8c055987908d241e4024820b06b20cac51040ab81e6035406780fd0ce6047c08e802b0292195c9058659241a013481180ab1c9652a406992cb027e166c04a81ef0f6a1edc90391c3096e062c5b04149819e03cc07e8673023e0474015865725ba21fa08ec0fd0efa0472079c0fd01e6461c3c180fd01e6461c125811f019e19cc02694a92d2e0b8464b826720f2012c161822501aa009c3bf933d203a1374428885d04160d6490697bf2a5a2882079c11f009a05249df80cf01fa407433980ab00161c0413580f303010526067838930f2093208fc0d50156033c08f83890292059c80e80fd00160134126954f042a0d241a38341065e48347ab91c322b60294aa180fb1aa210041de988103564e3a0b3d34f05510526bcc811f81fa461c3bf811da41a407409683531ead03f6026942b019e013406a811f01fa4b440139187192e0acc8e18341203903f607e811f2412035408e82251d420b0c80e956510aa220406d830e81fb01340a482b12386407408f82672412035406780fd25a20474112920b0c860b0c01884dd061a21544408a2900c62db41eb83d916624f9c5c34149819e325c08f411d823a035208fc11f23864074096834d1ead047e80e8149019e013408f84c7057a41d4aad8d510782456c1978e6d126e461a08fc1492416033c08f816712b239b43c08fa482cf013415890af2412035411990788293009c08fc257019e02ac06a934f13224a641bc808325a104761bc823b2039033e80e80cf230e47e423f8481240a48243be818081e32cec56340cfa3f212049048783136502e6a3f9319144902aea0b804c8133035405b805d3045013602680d5016e059c17c920a8107009c8d6404d8172035405b804d04961a5c04c80b901aa02dc80e80cf2416193c125918701e221549848009010642bc30f87b110a24afc07480ab00c2047425b920305264db48e183a9235a105208ed2070f6a48343be9740819f013406a80b70172092c33a869703ea033c04c88192a31033e02e86d31371020e02680d5016e1a5c04186572a9617ec1444083809a020c261804d01aa020c26380b9016e092c8c380cf023a065c08f814926d6481208fc0b72a0a136a08ec0d5016e02e480e824b023a461a067c04d01aa02dc05c824b0d2e0262026c0d5016e02e480e824b230e03c433a869703ea017406794dd23f2013423f920504aa047c11a8e01098d047e06a805d017207d405b8697049619d48c3901d01e2013412a934b099a061408f81ce84ab195c35688f081e313741a4864f241a0294905404d81aa017496481c9037e42bc05c80b7019e47e4026844526964074018824b230e1a5c428847f240a1df490681cf023e004c7e180f119563a84142834f2385073e8d6827683030d2490640cf81aa017406781bf259202e405b820f2696092c8c380090302047c0c28ea101b6214a0c0c0d500ba06fc964934b017202dc1259187203a002454b80db1d42061408ec3471ead033e05c80d5016e092c8c38697019e0604902814901aa02dca818276819f035402e80cf259202e405b82110496461c34b81f5039e04742558163077e004c21c811f04ed0476c3c80b8819f02e406a80b70422034c9c740b981aa02dc112805d001241e412a901d01720b0ca5482e1037e0724067811d004e1dfc99e804b00623204336938f23f1047680e80d5230e0d1c7ab801305ce0cbc8ad40b981aa02dc12a80b90d2e58848d680d5016e095434b80b92c4240743bf920d26be0d4c1e38f568173047405c425581aa02dc0b3920b004e093a0b3c6bb01aa482439080d6821b0eac76c853d204d04160048370810f147422040718a3a021c038825502ce106a043d621020a2be437281191322044c0868611010e0f8c0de85ad260a3c8c18a8ae50746180a12ac10515f226443be8781022616d412a94892b85059e082811315f1041608c89910e8a01a4082860e80e316d428b8c6509ea55cc6f1816727ce01c41ba875909a216141c48a1082cf04b41b4957313222be43a28069020b1df43c0825680e3588409683690016144c2f980710baa1b9408995a315221df40b38a2280e34f9c06f812d09ea16941b495731bc616d46328517026601c40a58389193a180c0de8105025101c69f3837513225884419883511ba20fc46c825b048e151c57283e30e820e8c201807087db54b49c0832287c7101c62e8703080e32121c5c48b00590a26a66828885f3009c12b40f581ea3de20d3c119034d0b9e07d898b14de205a168d24f011e483429e8f56859332bc1d5887485375be433a8a3d012a188a14ac44f0aee02fa13cc18d2e9d097e01382c0847b3fa41999048823b1dfc1264057830e015c08e421d892211fc8cb4207865e3c8a0efc77f0efa077a0fbc68f0ee21dfc3be81f7136a110a0fdc4bd0479077e01681b7828a01ba0d5c7f90cb2) (ReplayFast.packedGroup 6 0xa040298705005e00fc0d580ab011240f481c903f177628fc48a8825116e11cc01b803501a902260a3803f015606ac02980990502042413a8045148a21644128089006e05cc04983531be9022601f8147015604b401795b0807f08d404480d5005e014c01f9251028e026414080530472122c4c0924d0a7e1df492c403f811208d401f809901aa0ac4017814705021c1413080cf0472122c27e90bd0efa4312067c705019d098606790be846b022404c82b1005e014c81e90391f761a8c029903d08a6051c3828033079208d4b3e4089805e022430740cf8d460b32044c04500560264158802f028e0a04029877d2f9a12cc2a68037019e022481e40cf81320a04029870504ea304c428885511a64c24130923f24b249443929246806f014c04c812d17da011401782810e0a3ddc76e8f7b09fa01a2017c02f006e026401780d50562033c32a84dd10a2215495f9309096e195422980530132340c140870504c25aec6ab8270806f12f4015402f819e00bc0a3805301320a0438281ab0156042401b82750056011409681fd1ef621549849317095e3dba067c02f025a3b72017c0530132340c1408705005e0ac406a84bd096e00ac067903d20663eec44282c310ce4d3c1ca40cf86a600ac32a814701320a04029870509ba2154984826124b21df469e402f828e014c055802f077640f2017c1470156014c382810900560114257842306a6192c01781ab01320a043829033019e2f62130d317051e42ea127c5cb2495074e27b890e8213051c229810881e7192407941ad80a6204a084c05310261a5c0d692c5021209720d6c1ad02131e0c348869700a64b7421284c7021226ca0d6c7650d2202ac34b805304ba06b4a01801700322804212827f065906b634b825d2aea4b120d1c16f0f7902ae34b80d5016e0b7c0058053084a0b040558733136a2a32055c77f00a6259c0d180ab108906ae0968e3703563ae41a98e50835704b471b8e5103561dfc0d641ab9d6a06ac24a8eb0835704b40d581d30f023a2a0e9ce37068e39420d6c3471d1506ae728812d072d05de03280d4828f014c390410580a6340a080c0270fa60404aab807900221ccc24c8385064d040636980232b85038600f8b9a80471f5401187c702ed014e080860f00a6038425d95c282031b7c07081052b8604140a38079054a04020a3c71f020b009c34b877d016e041498d8920820b1a5c05b97cf01c3051c0708105004e61e433d825d2aae0034008889700f1038608280e1035604020a3c10501c2009c0a3856330f209720a3c0e1035a1df432e81050db6009c6998dbf1cf211a438f800d0a06051a0d6c0e10efa0414013859e820b041434b82f8820b1bd4c2480e1004e200c35482fb02aa4a9403c825c81c3014ca1580e1004e05fa070c05301c26124c3c40e1804e014c12740498226160432f845d002201e425d84b10092383c07093ef0651038625d80490cbe5d34c18810527ea1174006955d00f24da425880272f120384965962112410386ba69831020a0384c1c8469004e183c40c8257016e11e2082c8610c1d038616b80e109e201fa070c0e10559012632f80791cf2557401383510daa12ec9fa807926d212c420983bd27de183c25d93f52aba4da4013810504ae0124490809b01c211ec16b8f68820b197c005802716f204143c34101804e07aa03cc027150a04a408081d3035a1f5425d826109f21cbc9fa861326d206ec03c4261950a009c09485631bed040632f80270202014c65c877d02510406013810104b704b4422425583a606b2080c1011a4a0b7c005865f28f22a2438f41d384c201bc1a683371fbd0406a15871f00ba124c6f940498ce6127c2b9846b001a551a01cc25b1fce09547f6804903a600e440c84911fd1012636f826f0092009c136824d1fca5224c3c810102aa1a94a4382b3190d09be12a8fed0f323f94136c47b1fcd012612a8fed0efa02940298fe90f3211fc7f2403984aa3fb413780390f8e02941ad40398dca09b4355807b04de1ec400582551fda12e42588e471fc617ec01c86511fd611cc29f88b51232195c01387470e4649ec024863e84df09547f686dd03a509b6136807b004e3f7c9f384a50fb21b9408984c5093610a2136c2551fda009c31686710cea19bc1c089951581096e0328fc684ab124c7f341d38d2e02dc7e34143b01a222a082c65b2e2e200a073c7750ad219842d787fb062e36fc31f40c98ca6074a063cec31ef102b64b782bd04da3552032d34b01d20b7c00480ad016e01740778065018e032407381431c1a04142758255025a05ba12ac0c9015a002416f80ef00ca01740a18e0d020a13ac05b80e70efa0dec17b8d3f0f71050e06486730243079c4ea40c9815a050c05b825130f2032402e84e509663e9412b80b70f0204820a1c0ad00ca031c00482df01de02dcae184bf025a23040a18145235259b411381208477099c63e97b2826304c406cc11507ba036211ac77d207d08ce3a18272821b043411c97f883eb38ac1d58e24839f3ed42a28b20821b043429590208397104c3968272835716cc0d9413b871a1ff409d86790969065e201904a83175d1c78741858532395a0c0c7630a6d05263da836a827f1404a7e411f9d56128c822411d80ba035207ec0270f1903ce321903c819f036c06a40ab86de4c6c307406d96c2))) (q (ReplayFast.packedGroup 6 0x22610f808881d35ecc13383671f86058c07d83ce81b30c8c19280191b0501568d680b700aa2c1c0a080e901b21ff433780f10cb227b41dd838d024a026c03740f181b203c46d740d982820f1c0748055016e0b74170825904ce07244dd85d90b460de4171804f035e05e406c83092e1503c60a083c700aa168c076c0f1073206aa074c141016e015411d83c701d20e6c59c85d9096a13fc0e4840b138503a607480550282168c0d580f081d3061c0a080b700aa08eca548daf05ba0b840e281bf03922e9c1c683c7005a050405b840b01da16ac1929843016a03a409c832a830f4f9c02a81410cb2102c162875703920e5c2ec81df078d01568d680550282185a02ac12d016e050433a97eb00aa0af40c780a1030d063e0a080b7012a0b2a0c3c141016e19d4bf5826300aa061c09482bd082602cc533985f0032102c1934187843602da02ac14104c602dc33a97eb04d209ac13382d30562083416b8fa1012a2d8400a81291386064c26640158026061c0c780550029098e0a080b70cea5fac9af831d1bd20aec2bc824584c60d4493d8c870ebe004c10b898a841b050420540e9841a03a41828270841b0c0c1838c9e835f0c341848b8e8283014c4098721028206bc040858305d60c0c15a93690b02098415b83c9073a22420d7c0530e0a06bc2c1837d235906be02987210b024da40a088130856091420883e7041a0c342d685dd100e06ba122c2f1005e014c276881325ba2fca0d5c379078e0c240d593e703de0fac1bc8809061216942da85b706563ab425641ab8b6e0db2044c37b04ce0de401b82450e1e009c6d8848d0d0a0224503917905f60e641e340898012022425891d9080a25340d54245a0b60de210fc245006d05e618682fb061e054440481d708620c541d840a381f609e2020c7830d2e4c6c12e817900824da4409957d014505e634b931b04ba19d40bc871d0dee55bc10f4179a6361582019cb6901a900c6019803102f11216ada8ab304e511e619a8f1c8593113c98282c882bb5e74b3a400b8016178a032c06502b9038603280e081cf002c07340578016015a026c00b009903c603280f086cb01941b2429580ca0a52038c06500e111ce005851a885b0194216436d80ca0db205fc065017d111e005844684a7002c129446b80ca126a085c00b0215103e032840e8687002c1a1404f80ca013a151c00b05450826032820881a3002c068446580ca328204dc0650135118e005860685db002c176416d80ca05b218ec06506390c86005832087cf01941f34459801627da10cc065043101ce0058072889b0194370406780ca019a06fc06501bd0b1603282c4888b002c66641638016058a221c06514d507be03281ee8883002c527443d80162f9221cc0651939076600581d8885301945f7442580ca38ea211c06515f110860328e96882f01945fc4415801627221f0c06507c10fbe03283ee882301943de440780ca29721fcc00b10bd0f8e0058a7087b301944c143d780ca58821e4c0651c2d0f1e03289168783002c66b43bf8016315a1ddc00b08c50eae0058c24872f002c5bd439580162de21c2c00b15210e060328ada86f701944c8437580ca55ca1b8c0651bc50dbe0058a8a86d7002c3a64369801629421adc06515450d2e0328aa886930194573433980ca256a19bc06512ad00a6005802886570194566430f80ca2b0a186c06515590bee0328ac685cf019454b42df80ca2a7216bc00b0c7d0b360328aee856f019455842b580ca2bca159c06515d10ab60328b128553019455042a580ca2aaa14cc06516150a4e0328ab6851f0194565428580ca2bda13fc065160109d60328afc84e3019458e426f80ca2a52136c06515d909860328a9884930194552423580ca2a6a106c06515a107ce0328af483cf019454941a380ca2c8a0bbc06515e104860328a9e81d3019458140b980ca2a9a005c0650015029e3b28baa80ef26bc2f94065a7b203a403b8065097a441203bc48500ed02662a5833880ef068c03b867f024101de0f9809900ee1ddc12b407783e6505c07481e70c26130403289791b4e5d1404c81a302ee0b7c12b958d017250445a280a70efa01dc301902b0a2e4d1402082b483e75d0407484bd136502660d181e728fe4c64495892713b219e4ba286130ab202620d1c1a32b1a26ea0d1c24d01d201940f386132a32505c4bc84c1235a51fca0880a714aa27c486e416792ce204c66c40a3814633620abc34704e500feaf1803e8213405c1a98458819f05040a340cb80a64b72062c5a926f102ae0628b71071e31ea04cc1573101024e24a80368113024c04490108127026413989cd012600da04cd00d2636124c01b40938efa40643c1834b1fe50226248900c8093099c4e14037806e051c8f1808923ea0124bf04089ac521aec0a3901521ea07cc82d80ef059a0b0435084b323b500fe0298048806f019487a4035a92e14b42a28f72805f022401a803f0112051c0298d03025a00bc16f877f0156208421d8036807f04b4017814701320a04015803f130202243bf877d041a0922044c12d005e231a01fc053207a00bc0a380531a060b7c01f877f0efa10ec06a80cb02ce588a01fc02b025a02641408705007e40fc04487b727420fe2044c02f201900fe015812d1d6e3b7201bc0d50196068a01ac1470efe2662017c1470132) (q (ReplayFast.packedGroup 6 0xdea00dc12d028200541bd808108420e842218027004202dc023840907f6006c20b84291d225e4a023c141002a02dc1bd80810842008408a847504e6105c1ee8197085100860a0801506f602041bc80b72a122e2c17a830c8037050400a837b0102108405b8409082e069c2db80be802b005400d9776802b011c0108015028202dc027804900f20152044c72f0f560b5a03cc2ed04f9012605b8015008e013c0248055804e2d82024c0550092006c0108141008e02dc20196d9059212b202ac04f004200540a0827d016d013e0238015004e05040b6801b0042005405b804f0efe01541588c9708ed015600a804f0efe011c0a08027016e022415d404f808e0504024801b00420054013804f24f212b42bb831d1d7d013e05b82b10166013c256857705fa1bbc0838816809f009c08683ad00aa0b42024c0a7002a006c010804f08ee012403c867f0b82115409240798282011c00a8027009e01240b687750036008423b8013016e109c1fc807913d64c0c61a4079816e0b74133814f0111012600d802108ee012400d888b1c26008423b94a931024a92027c013016e013c38094a9277e034c1348125057e139a027c015008e006c01083a706ce4b9c17489b2808f006c0108015016e5424023877f0ef24d7c21b804f0cde02bc14a8013197603e42fe83f9086a01e2057c04f0e02011c337801526be10dc3bf80b7289a542400d8021014e02bc03c80e9017e07042e2938e81d3141450a857a815f013c3808015008e4d7c21b801b0282102c9bf97d700f1029e0099648809f00541d08047009e01e600d8021002a4d7c21b8081016e5424224937f036a148a027d2a50ce652a44f34047802a0e8405b944d2a12006c0108477254a2c1ca5480490eea013c03c85f30ff60b8416e8e0b19521ebc0e482b10a1e06840238cac80f3005400d802108ee0e8495294a9009227acbdf873108ee4a94a5495a703d21fa2027c01b0042408c23b40498f0a384c44587630539006e05b80492a12050400a877b0f0216dc1d383c727ce07bc01380b7095a069c0098393031a0654093801b0d860b02024c0150f021e0c0108fb9009216cc81190668093005402480b7289a050401080811f7200c41bc87830f0219a421580270c8a0b0c00480bf036a01a40cd874503fa0c0442a8273110210241858b4317fe30140988b98809305040248379035e3ee40a083c7028200543c18021204a16dc25681171445012600a83a7002a1e0c3c08fb90991008600a80490042013c03c87830f0223b426440798282005402483a100f216042564079809e008400a8049074205041e38765004e02dc28e8119024a18bc118877f0c1e069c25e829b03dd013e010801500920e840a093e70bf207bc25687452eee1e0c3c0875c8043005402483a102820f1c3b28027016e044c0f780210bf2078c25697770f02069c009810f014e55bc0ca801b06ed0086089814106f2005402483a1078e00842d285ab009e4b9ca5889871e421142010c141002a01241d083c706f206bc08a80b70226009c5b084b3010a037c0b681ef100a0e2403c8203258e013c099802102964f5c17d8c07106606c44b2884a80f33c8481280271d4e2df40c540498092196c03c81412e2d01e60a080150092196c6fe801500921e0c65182e0809f302c184832a8093013c02440578eba052409f40558e1a0de2027c015004e050405b950901020de49a188ed118216dc0da4049874e005605b805501da005403c804f0ea6158c09c804f00f203b42b1855700924b9c811404f802a03b402a80b700f21d2c3a9817b10c2013c69a8138809f005407680790e961d4c0bd886100aa013c693838c809f05041e3801501da01e43a5875302f6218401681b7028203b403c875103de00543a5875302f621840248055016e004c074882d009e0f7c4ee8413072e02bc00b805680f30124076814100f20f1c256811901e201bc0099385024a55bc09393e701ee36fc30192a5054103c603c8049002a01541c68765042e349c2da8a3680f3012402a9313037e40949b28d352575012602a95c3002a03b4078804900f2254c006850280f3050402a801501da03c43b9845b10c21bec416837907760f8c3308e792b0e180c1e384ad026e01e408c8bc1118104e69b2878b0f6609ac1ca40f181da015423b866126ca012405b80f10ad204e4135847282734b240df8b9081e3198422e8345001a349c110404981da015405b8b07009211cc3308476809305040768015016e2c1c3b985b708b6012433089ed235a0f1c256838d023250fc0374049a35a02dc0768141078e03c45fd85d9096a13fc0e4873300920b6a078c055233900560768055016e1fe43978015160e0b840df81c9262603c434082d70bb219848ce40f180aa4dcc00a94a90ff20b840e281bf14a9005602a93730b6e005407880ed0e5e015405b98790eae19840968163267204e20b1c141078e12b408c8a2282731cbc41687570cc2049429a8a22802b02dc9df826b04ce03b439780f10f5e09a40698055027254242fc814103de02dc4078015011220b41f58a38802b02dc1588015045d04e68d680b7277e099c078805502820f8405b8413011103c602a93730ff21fdc0768141016e4f9c15583630e9e1d444d792df078e026c37f8bfb00dd03b602a91ad02821e341e3882d01d9) (ReplayFast.packedGroup 6 0x97409e9489136500f62db803d00865f34a2281ea807b16d4082801504ba5224be740238226198a00fc01f0016009c163401f803e002c2238892803f044c00f85b7002a002c2fd93e710e2019a00fc00b004660b400593e7002a0494075400b8ea21d3c02485fb003e1df4027800b15921f8422083430f4219cc00a81810a26064434997cd07fd002e00f80710e921d3c3b8803d02f61df400585fb00921d449f38113024a022a038c01f0efe46b200fc01f1872007c3c091ac803f01c43b98077003e0e140b4407780e21e0412b882d010a17ec3a4874f0ea24f9c03b87e110c201f40bd809b8a6a04ec037407780e21e0412b882d010a01243a893e70f961e8c17181c704e501c6042800b0bf601243a4874f0226030c00a807108ee095c128817b0eea01da045c0c300e301c41b84085a7ce1d440924049813601244308b0480931d440248b71017e018c13f40498ea202fc9f380490baa037c3a7874906de007c04d87e100fa0f440bd832d06ea01fc1e587fd101210cc4519333010a0a4c14c835b277221941cc81ff04b20db43c08611037606f4c2c838704ea05ac14240858ea202fc9f380490baa037c092874f0e920dbc00f809b0fc20f44196817b01160f2c03f80bb0baa044c0f082f32a521a0c0428173099641d4511408b8e9e1d241b7801f013601242ea87e107a21d44196807f27ce02a2024c751017e012413f806316e1012605580490ea202fc3a4874f02f60cb41ba807f07960dbc9f381d727d622ac45188432666022c14c886504b204941ec827302fa4ed403e814d30b209d2045c0ab00921d443a4874f065a01fc05f817b06ea4fac455884310120dbc37480af011620bc0c184648117022c621950f1912091c5bb40afa7d622ac46684ef2b5212046f240ab80921d4405f87490e9e0cb403f836f27ce0a4c5e180a9944e2f22024c751017e4f9c0248bc3015e543c05440498ea202fc9f383e907e62acca87804880171d243a7832d025e002a04dc0ab112a228c3d187cb0ea202fc9f380cf024a037c070807f015e2024139809b086502ae3d087a30f961e3c3a880bf27ce049407080af04e6034c05583b50662033c074812504e6026c86c83a300cd03a65dc8b6281c3049424240d396d604545de40af87a60fa45de40ab83ca52dc5e7409d8cc2158c3ab409587460bba005c0530015023632c809481071a0c1e14081834a303a032c6590545016649a909280ab06ec2e64049817e30ea01cc0490072009c02340498072007c01180530efa0274380808305f2019201cc027235a4da401180390efa00fcae1865d00a6009c2db80590ee60c5c6df812d13da15745908055015500e69b4803f003e008c01385b70b6a049402484f1080e0db41ec849d004201a40e582730eca0a7c19983e50cae00e41db831f06dd01260928053004e01fc04689bf093a01a419980390a2e3aba00fc01f00a6012401f80230b6e4da42da812d015e1df404040af889a0154034874500e701cc0d184ed196101ce27884eb0559015664784f107b1012600f93e7007e008c2fd86e5280206ec024846b024a32ec2a88a1a809350040df8049004e199c372805302520d4402a821912410126013801f27ce00fc011865d0faa1f4c3e38613037a4b7c37282550e6601cc3698499015e01241bf836b0512040a02ac7d90772044c59b401f803e009c02a8047016f19743ea80d2803f007c070865f0cae02dc0298e0f307201540748327003211a4ae140e981c2197c32b80270cf6570a070c0e1004603a465c88c681d302dc0298e0f00aa60c4aa583cd004e008c33d88192b85007e05b80550bf603a43ce87a3065254cc00f956305ca4f9c1f740e98fbe038605b80550046014c39989ad01d201cc0248563023a02be07486d327ce02bc02989ad0cba042c22c816101c103a602989ad0cba0ecc01140d3804616dc73c40b7825a015401180270f721df439983830ac61b9469940af80461ccc2af8d40814f16dc01140819b7e5b9202ac02704b5012608080548047020c0538657009e008c0298027016e36bc3c4849f0ebe1d84517804900120f5c0408b51015d01260538027009e127c02987890ec25fac11486570ebe28bc44780b70106008c21e9777009257b41d78470816f013c01387890ebe1d841e040af805a13cc11e40a781fa013e02786e500a6029c05297eb0b0236fa053c02726ca02763fd85811a65020696481bf26fd008e0118081064e1cdcbb180270f1102060118911004e004407d8081013a4d0c12b8003014a290caab80a6813b020400c802330be009c04e40a7889e02aa040c0ff0032004401189110102029c057803f099e1674233809f049d020600c801f0022008c48886ab0962020437184451e5502be07d80270022008c48880a7007e555cbf184bb02de15d4399824d02fe2cf43e683c08103009c040817e814f3e9407f80190046244401380a71f6e39aca9e40a7804602049a1838c8103009c1264023804e349c01386570eca1e244208733004636ea03cc6010ae90156029865d08f9013e013817f014a117a024c03f01a9011e09682f680671c04b5b402186ca0e641c781f2803723040198f12802b050400a837b235a050400a80b706f602042108021022a0e241d0844300361d0402383d108120fec20b8a470851011e0a0801526be)))) (q (q (ReplayFast.packedGroup 6 0x1bac05e880503a201841e88024801b03e407180ed001a53740078046801b03e432d80e901da025433a8223001a027a04acdaf0b360254069800681db03e402f81290cb603a407681f90f1103b607c8daf00be04a407680f9008d03b601f8581013e5f3400884a681bf087401640c9819207f2059c08d07d602ca065c2b507d60aca01cc0230071021e04380ca818300545fb40bb888e1ad41d589e8817314bc6a34097891a12542d340839e4a125443a404180820c4203aceaf060208ca02ad36903ce015405c8153017601dc09080df101216041ad802308960a9202ac08300aa02ecad584eb0551015603b936903ce008c15283f70176015413086ed0b720cdc19c812101be030ca29942105e622ac45186bf0d7a233499988950bce56ac15480c110ca517424b807527de213416f83192a21015602a80230549015605d95ab05521bac2f3809726d2079c076807702420fc46f286830d0e09bc02a85cf08a20e441ad80850bba0f6478840edab56179c00a80550b6a184428681bd037e295c584869530f2094202ac077024202ecad582a90dd6179c04b936903ce0924b9f823500aa22ac01096aa80ab04d43ad846111c62334a16858909a6169427a849700aa184204bc0bb09d64fcc154408381c60b9a012c79702a21074012836106be06e449d40258f2e107415c8025113e0d74a88402583aa009203bc1e926260e94039c015000d008e0d485fb17064f9c09281130bf601cc011800b0fb6144c20d4023822617ec03984cd003e01dc15893e7024a50040df94370016568c96480cb07962484027807f050204943d88389004608940ce8d2907b256d41a994991b123f3203bc5fb00e64f9c00584fa80e7007c089943727ce1b943e787d5035204940ec80f100910116071804501dd015e07180ee808b1c3c03b400989423d7a000c05701aa114c02b8045096612f425f8009025e01cc2b185650a9a03d40798083012e56c42298045096612fc0768f6f1dba3dec7b987b509fa16ec00040ed89660d4c9609033206a074c51f4097a48240fc92c842f00d101ce021845d025e015c25f8661025a01cc04b801b06a659d2039c057025a12cc25e807f1fde3e74ae440578086027c0398113044e014c25e93f501da015c25f8b6f022d01ce02b8251097e12f4259822702264b2cc3c811700e5015e25f84bd044e014c08993f5025a03f409380570215049ebce8127012d04be2db97cc824f0d4c00d411785fe2e8c3da906e81c7002400340dd830a0af2003c0e3220a049c08b80d5007e013c2498e7b01ba08b4097864f025a20b40038f12825f038c09380d5092604b43c08e4c824f035407184910951038e0938783024e373c06a813101fe196c3bf86150c1e06f407183a3013e0034a9e8e6b122207c2093c0d5024e373c30a85810c1e06f4aa385e7001a0044097953d0263124423d910c825f127c1208e6a824f04b43be8920822f089c029410facda2742007c00f081d0436007814280ff003c03f410b801e0de2084c00f0859035e00780d681df003c0774105801e09da081c00f04110406007853881ff003c79040fd801e07ba07cc00f03d903de007843881e3003c21240ed801e108a074c00f05950386007840a81b3003c5b240d3801e0f5a067c00f070103360078c488197003c1ba40c3801e0dc205fc00f0d3102ee007834a8167003c63340af801e2d72055c00f18ed02a60078176814f003c5d9409b801e316a046c00f18f10216b1281250f021dfc2b78fa480a7014c0968e4c80e7003c039403b86a600ea03bc707009d016618d82c100ee01841fb808501d6049402c935f075d0216007935f04120f6c3ee407785824f9c9af938913f501669f385ff286e029c5b9404980ee36d201dc03b00ee442201dc03b03e224847ee80270092035402c8e7f097a02143c183a30a525f32042c00f1e421e0c88a847f2265016649080271fba062407581f100d2037400382250212090c06c83a907720162003c2a71982202cb3c8859000e045440e8c9480770354249913c8047002c013808500760234011403b810a009c011809b010a06a420480150166028420182810cb600ea04dc1a92b15021620681a9024a100c042809b002a07c2042c1a9081a02cc22e8409002a02842018281024a00ee013804f0f62378401d83a70eca0da41c39305268a02140cf828e810b405c4a38457010a22d430e92ae81370dcc06c408b83c6529a042c64d261a23fa03dc00f04120a4413b4071819a28b4033c33500f5013e0278077220e01c4898931b00cd01de24380d4809f3f6c03380499e2a013c3bf804880e3124406a4067a276014e24980d4809f439c78a83471fb501261a9913e808312740cc9052807b1e0423b402f891a00da00bc237047e147a007c0cb002e051c3c1805300821df400783510f0646b49b480cf007a014c15e8418801f005c3c191ad00a601043be81050b024da4067803d1c0a551c007835108260ee40d681670b4642cc04d8802802f012400b800d009e00bc00b800d08f6041400a8049271e443200bc581009200bc03380170366027caee40679f4a5114557404f945625ac9254049892200ba00bc615037a183c2f396d5007a014c5848a0d271e5e440068017013e382201ec03d028e1e0c30784bd1b9e041400a403d820a00f430781ad097a) (q (ReplayFast.packedGroup 6 0xc0068257004e001416080ef00b200dc09680eb0e1253da002c003001a095c01382510dde04b4004800500a6000425e805f00c100265438373001a1ccc330801300fa567c3ab8937003227ac55c40058006003412b825106e6009c11280e324e2032442892bf000a0abc00483a9002e0414011815b0206069c0674005800a000c006825704a20dcc01380ad057a354413595970c4a1052002c0e30006003412b8027044a49c40648851257e09441b98015055e00241d48005002f013c01d8ef519ba38b200ac373150e009c05682bd05aa24ca009c12b013900261dc8a76800701cc00180130efe0214013801500125cf469c944f00f600aa009c073002e000c013801505860024112824b006203ec019802f002611ba019c0fb04f20812018cde101c600c418085c703fa09cc428835310ba41dc245804b04160a1c1ac80330069005e004812d002d000e0018072801f091477140038012003c00a824d041e011c945976300ae000a017c12d01d5005600a80728057232c1a68f88803f007c73c4015805e0054004803d025a1dfc3c1802a807b0054004825112b200f47d7402f825a089400a8009005e00d43bf85c709160a1a01ac0e30efa26042e3402f802a00241288959136d00ae1809278802f0c040178a0a802b01cc004843b0012095c008812d00ae0e2c00a40118efa011a004c12d0056002400b877f00220302015c009002e1dfc0088251150e1dfc128959f00320dcc3778733126e2f1455c8c3508ed005e039807700121ccc03e80b704ae093432c8d77077e1dc40fb86af002e522c108873b0641005e004807d0e66095c6bb851d044a038c0088981002b021c0618f07068e436a008c0090f0200243be800f84ae01ca004c0350012038c024800f1302089400a400f890e023a004c0171b6a003c01a8009002a092c0158023002100ae6da8027056200ac24885d0800b01740024035809208e400b80e3006a26043c181ce806b010400bc035090e0bda007c03f01c601540078049002a089400b839f1222016a00bc055001e009c01f801700920054112824b01c60424394805b889e260201fc0170f06003a00bc055001e009c00b80490172232443d83530c5e01ac24681f4802f038c02a800f004e0124288801712b22a1c51e85910be5005e288848d00b6260401f8353002d016e28e84d9186501560078db500aa00541d280272eee008c2934009801221ec24a83531eb5015600780418f060024249802a806b1274072952e801f00e40208035044a003a01acde101c600c40fe8859116e00d4645404180822484043805501b63aa41a98e34808300e424e8921008201bc11c835300b602047494035806a1332040c06b17e2123452c8d1b010246f2043d3492fb1020639e8098806b147426385c3090e00d203fc2c1039a05c406b808080f7008c9af807a80f3008c03d40758016261a031c353051901862ba809100fd017e0ae83531181015e1a0815680a301441a6863c80a311e4139401d80ee0074159806316b100769b4801d00a2018c594405180ea014400e830903ba008c5da93e91152247c4528925114e236c02b880902361d1413285dd09e2059424a848d0a91007602b842b0046032c02a81db073253a44538837003a0adc2fc843f079609b408c80c4803b53a44558843073201444048115003a0b3444883cb0b9e0a2c136405780460ad40318b5e80a30144011808c80a302a40ee805700e602bc02880a700be0f442008061073253a44538837111217e41e581190e8a03141aa95b301560c4c335809a80bf014405385f90796014405380af00f204643a2805f2eed01e61e580af0f6210ac0598119073201bc04390d880a30fc4057805106ae01d62c083ca80db0e8c6cf40618692018c5ab405f8f0204b40344051844a01ca023c12d06a100fe772822b1de100ce19f891100e90096096806e801b00340038023004a00469a1807a801b0034008877f049a01ca008c025006636bc447805f0252027cc408011115d00ce012805f059e011c012805f00665f342ba800712220e8c00a4033808e009c019802500be196c16082bd1aa202c4394803f0aea038422e83a32195011e3bc80270066009402f84bd008e0e8c1678d510646004404f4047804a017c07f810d052e048c1808a5f0a32009402f865b017e043436583b7077a0044083841300f2117201fc329064a4c14008845d0aea12f42ff8601058201b406e4033a68600963c1877d001a017c126800f802a2482006c00d291216d407c800f001a127ca44400f801a5224c3c865b01d203e41ea815525ce1ccc2ab836f2f12094c302400d81f200343be80470cb603e4074800d00be1df40948351001e000401f82bd004646b453e400f8efa19d41dc827b01760334401400d81f219d402f800d004a00cc4de846309c2003c06a816f00a1003e32d80e9014a038c00781fb0579014632d80e9041e03e48d680c280670094a58865b01d20854006865b006603a4052860f0c2a07ec25781bf083e0402019c05d000d009600680e3004a00cc028800f023900ce3fc865b00660194ace40518cb603a405280610201009632d80e9001a029407c86750c0a26f423180df01a2014401282bd00c31604be640258016017c07c80e301de003c06a816f020a01545a38b4d16aa2d2498993630876) (ReplayFast.packedGroup 4 0x1e04b57800d000612440634005800a1a0cb5e4005801200140968003091a0142002c0090d06000c005800100320214002809318790066004800b0006000424a8b2a80170024013800304be002c0428071000a035c8ab833d23ed002e004825f004e000c0ac888701ae0174073817080130064005801b0d06021424a80088037002c00c8003012d002e09680190d06009c071800b01de011400d810f01aa0514082400b8032007c330868304a2000c0158043056202d4050802304260844014815f0016104a011c07500460cec016402b803e1a0c1288027057a00ac10982d5090500ae00c801f00560cec00c801f005b01d43418251090212546528f66805701d4011c68304a2000c2408495194a458a00fc649004e000c10081f129f2137200cc683025a00643c08003147500660968027044a00043c0800300c608040f880690e120cf40e18e2e802f0cbc19d806e8027000c431820700590026001975d091a3acc43d400580060d3c033400380e60014001800d2d79001603980050006003412b825106e600240518013097a567c69c801701160fba00bd59f00320dcc69c80270576513c1e296b7126d004e0018001000600341808093050d00260028003001a095c01380e3058200243308111003e15a40e6807f034a0a0c082400981c6))) (q (ReplayFast.packedGroup 3 0x3812010c257006600ac01083fd01b100ce34a868f0eca57440118229175205542da849f00da05d40448064804700344d9812d0efa008a018c3f50451008e2368022803b513c00e400f801e0072001c003023d00be161804c805b15e400e402b858603da014ce5d003900961618b6e8047000cb2e401f800627e200dc0032cf90066a45801c802f000c7fa401384d20072005c2d5003900260018ff8800b099c00e400380e604b40028257001a00243be80130916005c00185092285002600182d900c60092002c12d0012000c002877f00c632bc03484872b8d001600280031e36121c0634009825a001400680031e4a) (q (ReplayFast.packedGroup 2 0x600487810f06003c000812d004e0b0412880152025003e0048783003d00260078257001a005c2438008801f5afc12b8019002200e415d8013003a003c016824c8023006401c82bb04ae00446f486950d1e09340118229121605546d0802e8033008412b8019049a00c401140198072003400c80290562) (ReplayFast.packedGroup 1 0x77000201e4003400180e604b40008003001a006a001c0010006003c0008009074609440128823291219fc002800b07da120c041400f9f4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36625 : (runProg 6 (evenMask 217) (s36625,get4 s36625 0) p36625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h26 h36 h68 h76 h82 h88 h90 h100 h102 h104 h112 h124
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u124 (R u112 Z3296 112) 124) 127)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36625 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3261 127),(R Z7235 u82 82),(R u1 Z4 1)⟩,⟨Z922,Z4262,Z7740,Z922⟩,⟨Z1534,Z5247,Z1534,Z1534⟩,⟨(R u102 Z2392 102),(R Z6643 u104 104),(R u102 Z2392 102),(R u102 Z2392 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3547,Z7396,(R u65 Z237 65)⟩,⟨Z1076,Z4661,Z1076,Z1076⟩,⟨(R u36 (R u4 Z1828 4) 36),Z5626,(R u36 (R u4 Z1828 4) 36),(R u36 (R u4 Z1828 4) 36)⟩,⟨Z2645,Z6959,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z447 65),Z3763,(R Z7526 u88 88),(R u65 Z447 65)⟩,⟨Z1198,Z4852,Z1198,Z1198⟩,⟨Z2108,Z6158,Z2108,Z2108⟩,⟨(R u127 Z2852 127),(R Z7082 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z696,Z4032,Z7641,Z696⟩,⟨Z1389,(R Z5041 u76 76),Z1389,Z1389⟩,⟨Z2209,Z6402,Z2209,Z2209⟩,⟨(R u124 Z3113 124),Z7159,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3373,(R Z7252 u82 82),(R u65 Z29 65)⟩,⟨Z967,Z4338,Z7766,Z967⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5319,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),Z6703,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u102 Z283 102),Z3613,Z7434,(R u102 Z283 102)⟩,⟨Z1092,(R Z4743 u76 76),Z1092,Z1092⟩,⟨(R Z1896 u38 38),Z5751,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2706 49),(R Z6994 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z3830,(R (R Z7550 u88 88) u104 104),(R (R Z506 u76 76) u90 90)⟩,⟨Z1280,Z4897,Z1280,Z1280⟩,⟨Z2138,(R Z6202 u82 82),Z2138,Z2138⟩,⟨(R (R (R Z2911 u88 88) u104 104) u128 128),(R Z7100 u104 104),(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R (R Z2911 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z720,(R Z4076 u76 76),Z7659,Z720⟩,⟨(R u124 Z1427 124),Z5077,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R Z2240 u111 111),Z6474,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3153 127),(R Z7176 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3455,(R Z7279 u82 82),(R u65 Z66 65)⟩,⟨(R u4 Z987 4),Z4466,(R Z7802 u104 104),(R u4 Z987 4)⟩,⟨Z1659,Z5372,Z1659,Z1659⟩,⟨Z2541,Z6900,Z2541,Z2541⟩⟩,⟨⟨(R u15 Z320 15),Z3668,(R Z7471 u104 104),(R u15 Z320 15)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4769,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u102 Z1970 102),Z6038,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2768,Z7029,Z2768,Z2768⟩⟩,⟨⟨(R Z562 u76 76),Z3882,Z7567,(R Z562 u76 76)⟩,⟨(R u26 Z1299 26),(R Z4934 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2154,Z6262,Z2154,Z2154⟩,⟨Z2965,Z7118,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z745 79),Z4138,Z7688,(R u79 Z745 79)⟩,⟨Z1482,Z5137,Z1482,Z1482⟩,⟨Z2319,(R Z6542 u104 104),Z2319,Z2319⟩,⟨Z3201,(R Z7199 u82 82),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3510,(R Z7315 u88 88),(R u4 Z158 4)⟩,⟨Z1045,Z4532,Z7841,Z1045⟩,⟨(R u36 Z1770 36),Z5451,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2575 113),Z6935,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u4 Z372 4),Z3719,(R Z7507 u88 88),(R u4 Z372 4)⟩,⟨(R Z1180 u88 88),Z4796,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6094,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u102 Z2796 102),(R Z7048 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u79 Z657 79),Z3980,Z7596,(R u79 Z657 79)⟩,⟨Z1351,(R Z4980 u76 76),Z1351,Z1351⟩,⟨Z2175,Z6342,Z2175,Z2175⟩,⟨(R u127 (R u124 Z3049 124) 127),Z7135,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4206,(R Z7714 u104 104),(R u79 Z787 79)⟩,⟨Z1508,Z5200,Z1508,Z1508⟩,⟨(R (R Z2370 u38 38) u48 48),Z6594,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R Z3227 u128 128),(R Z7216 u82 82),(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3273 63),(R Z7239 u82 82),(R u1 Z12 1)⟩,⟨Z936,Z4282,(R Z7751 u104 104),Z936⟩,⟨Z1541,Z5261,Z1541,Z1541⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6651 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨Z258,Z3566,(R Z7402 u88 88),Z258⟩,⟨Z1080,Z4682,Z1080,Z1080⟩,⟨(R u36 Z1832 36),Z5680,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2669 u60 60),Z6973,(R Z2669 u60 60),(R Z2669 u60 60)⟩⟩,⟨⟨Z455,Z3774,(R Z7530 u88 88),Z455⟩,⟨Z1202,Z4858,Z1202,Z1202⟩,⟨Z2113,Z6166,Z2113,Z2113⟩,⟨Z2872,(R Z7086 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z705,Z4048,Z7646,Z705⟩,⟨Z1394,Z5057,Z1394,Z1394⟩,⟨Z2215,Z6414,Z2215,Z2215⟩,⟨(R (R u124 Z3120 124) u128 128),Z7164,(R (R u124 Z3120 124) u128 128),(R (R u124 Z3120 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3392,(R (R Z7258 u82 82) u104 104),(R u65 Z34 65)⟩,⟨Z972,Z4366,(R Z7776 u104 104),Z972⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5326,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),Z6885,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z287,Z3617,Z7442,Z287⟩,⟨Z1096,(R Z4748 u76 76),Z1096,Z1096⟩,⟨(R u102 Z1901 102),Z5822,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2731 113),Z7000,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z510 u90 90),Z3856,(R Z7555 u88 88),(R Z510 u90 90)⟩,⟨(R Z1286 u90 90),(R Z4906 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2142,(R Z6214 u82 82),Z2142,Z2142⟩,⟨(R u49 Z2926 49),Z7106,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4092 u76 76),(R Z7671 u104 104),(R u15 Z726 15)⟩,⟨Z1447,Z5083,Z1447,Z1447⟩,⟨Z2246,Z6495,Z2246,Z2246⟩,⟨(R u127 Z3164 127),(R Z7183 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨Z88,Z3462,(R Z7286 u82 82),Z88⟩,⟨Z992,Z4484,(R Z7822 u104 104),Z992⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5397,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2545 49),(R Z6905 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3683,Z7483,(R u79 Z335 79)⟩,⟨Z1141,Z4776,Z1141,Z1141⟩,⟨(R (R u102 Z1974 102) u104 104),Z6054,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z2777 u38 38),Z7034,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u4 Z585 4),Z3895,Z7573,(R u4 Z585 4)⟩,⟨(R u26 Z1303 26),(R Z4940 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2162,Z6290,Z2162,Z2162⟩,⟨(R u124 Z2992 124),Z7122,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u79 Z751 79),Z4158,Z7694,(R u79 Z751 79)⟩,⟨Z1495,Z5165,Z1495,Z1495⟩,⟨Z2338,Z6551,Z2338,Z2338⟩,⟨Z3209,(R (R Z7203 u82 82) u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z162 4),Z3525,Z7331,(R u4 Z162 4)⟩,⟨Z1052,Z4544,Z7848,Z1052⟩,⟨(R Z1814 u100 100),Z5463,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2608 49),Z6943,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3729,(R Z7511 u88 88),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1186,Z4802,Z1186,Z1186⟩,⟨(R Z2029 u111 111),Z6110,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2806,(R Z7052 u82 82),Z2806,Z2806⟩⟩,⟨⟨Z669,Z3988,Z7611,Z669⟩,⟨Z1361,(R Z4991 u76 76),Z1361,Z1361⟩,⟨Z2179,(R Z6355 u88 88),Z2179,Z2179⟩,⟨(R u127 Z3057 127),Z7141,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z4224,Z7722,(R u112 (R u79 Z794 79) 112)⟩,⟨(R u26 Z1512 26),Z5205,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u112 Z2377 112),Z6610,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3234 63),(R Z7222 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3321,(R Z7243 u82 82),(R u65 Z21 65)⟩,⟨Z949,Z4301,Z7755,Z949⟩,⟨(R Z1548 u90 90),Z5285,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R (R u112 (R Z2503 u111 111) 112) u128 128),Z6674,(R (R u112 (R Z2503 u111 111) 112) u128 128),(R (R u112 (R Z2503 u111 111) 112) u128 128)⟩⟩,⟨⟨(R Z270 u38 38),Z3578,(R Z7409 u88 88),(R Z270 u38 38)⟩,⟨Z1084,Z4726,Z1084,Z1084⟩,⟨(R u36 (R u4 Z1836 4) 36),Z5726,(R u36 (R u4 Z1836 4) 36),(R u36 (R u4 Z1836 4) 36)⟩,⟨(R u124 Z2684 124),Z6980,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨Z463,Z3813,(R Z7536 u88 88),Z463⟩,⟨Z1208,Z4880,Z1208,Z1208⟩,⟨Z2125,(R (R Z6178 u82 82) u88 88),Z2125,Z2125⟩,⟨Z2881,(R Z7091 u88 88),Z2881,Z2881⟩⟩,⟨⟨Z711,(R Z4056 u76 76),Z7650,Z711⟩,⟨Z1399,Z5065,Z1399,Z1399⟩,⟨Z2223,Z6434,Z2223,Z2223⟩,⟨(R u63 Z3125 63),Z7168,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3399,(R Z7264 u82 82),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),Z4428,(R Z7781 u104 104),(R u4 Z976 4)⟩,⟨Z1629,Z5352,Z1629,Z1629⟩,⟨(R u113 Z2533 113),Z6889,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3632,Z7448,(R u102 Z291 102)⟩,⟨Z1110,Z4753,Z1110,Z1110⟩,⟨(R u102 Z1956 102),Z5836,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2739 113),(R Z7017 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3873,(R Z7559 u88 88),(R u15 Z518 15)⟩,⟨(R u26 Z1291 26),(R Z4918 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2146,(R Z6226 u82 82),Z2146,Z2146⟩,⟨(R u113 Z2946 113),Z7110,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4110 u76 76),Z7678,(R u15 Z732 15)⟩,⟨Z1468,Z5095,Z1468,Z1468⟩,⟨(R u112 Z2269 112),Z6514,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3177,(R (R Z7188 u82 82) u88 88),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3488,(R Z7291 u82 82),(R u65 Z126 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z4496,(R Z7828 u104 104),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5405,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),(R (R Z6910 u82 82) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3694,(R Z7490 u88 88),(R u79 Z344 79)⟩,⟨Z1155,Z4783,Z1155,Z1155⟩,⟨Z1978,Z6066,Z1978,Z1978⟩,⟨(R u102 Z2782 102),(R (R Z7039 u82 82) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u15 Z621 15),Z3943,Z7578,(R u15 Z621 15)⟩,⟨(R u26 Z1307 26),(R Z4946 u76 76),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2166,Z6310,Z2166,Z2166⟩,⟨(R u124 Z3003 124),Z7126,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩,⟨⟨Z758,Z4170,Z7699,Z758⟩,⟨Z1500,Z5175,Z1500,Z1500⟩,⟨(R Z2345 u111 111),Z6563,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3213,(R (R Z7207 u82 82) u88 88),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3531,Z7338,(R u1 Z200 1)⟩,⟨Z1063,Z4626,Z1063,Z1063⟩,⟨(R u36 Z1820 36),Z5489,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2622 113),(R Z6947 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z406,Z3739,(R Z7517 u88 88),Z406⟩,⟨Z1190,Z4810,Z1190,Z1190⟩,⟨(R u36 Z2049 36),Z6126,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z2834 127),Z7065,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z688,Z4004,Z7626,Z688⟩,⟨Z1366,(R Z5005 u76 76),Z1366,Z1366⟩,⟨Z2183,(R Z6366 u88 88),Z2183,Z2183⟩,⟨(R u124 Z3099 124),Z7151,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4234,Z7728,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1516,Z5211,Z1516,Z1516⟩,⟨(R u102 Z2383 102),Z6626,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3239 63),(R Z7226 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3326,(R Z7247 u82 82),(R u65 Z25 65)⟩,⟨Z961,Z4318,Z7760,Z961⟩,⟨(R Z1552 u90 90),Z5311,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2510 49),Z6690,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨Z275,Z3593,Z7425,Z275⟩,⟨Z1088,(R Z4736 u76 76),Z1088,Z1088⟩,⟨Z1886,Z5735,Z1886,Z1886⟩,⟨(R Z2696 u100 100),Z6984,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u26 Z475 26),Z3823,(R Z7545 u88 88),(R u26 Z475 26)⟩,⟨(R u26 Z1242 26),Z4888,(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2134,(R Z6190 u82 82),Z2134,Z2134⟩,⟨(R (R Z2906 u104 104) u128 128),Z7095,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z716,(R Z4064 u76 76),Z7654,Z716⟩,⟨(R u26 Z1406 26),Z5072,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨Z2235,Z6454,Z2235,Z2235⟩,⟨(R u63 Z3137 63),Z7172,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3437,(R (R Z7274 u82 82) u104 104),(R u1 Z42 1)⟩,⟨(R u4 Z982 4),Z4446,Z7791,(R u4 Z982 4)⟩,⟨(R Z1653 u88 88),Z5365,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2537 113),Z6895,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z300,Z3641,Z7459,Z300⟩,⟨(R (R Z1123 u82 82) u88 88),Z4763,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u102 Z1960 102),Z5854,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2750,(R Z7021 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z551 79),Z3878,(R Z7563 u88 88),(R u79 Z551 79)⟩,⟨(R u26 Z1295 26),(R Z4924 u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2150,Z6242,Z2150,Z2150⟩,⟨(R u113 Z2955 113),Z7114,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z741 15),Z4122,Z7684,(R u15 Z741 15)⟩,⟨Z1478,Z5120,Z1478,Z1478⟩,⟨Z2295,Z6530,Z2295,Z2295⟩,⟨Z3196,(R Z7193 u82 82),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,(R Z7308 u88 88),(R u65 Z130 65)⟩,⟨Z1023,Z4522,(R Z7832 u104 104),Z1023⟩,⟨(R u102 Z1755 102),Z5436,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2569 113),(R Z6916 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u4 Z359 4),Z3708,(R Z7501 u88 88),(R u4 Z359 4)⟩,⟨Z1174,Z4791,Z1174,Z1174⟩,⟨Z2003,Z6078,Z2003,Z2003⟩,⟨(R u102 Z2791 102),(R Z7043 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z646 79),(R Z3974 u76 76),Z7587,(R u79 Z646 79)⟩,⟨Z1341,(R Z4955 u76 76),Z1341,Z1341⟩,⟨Z2171,Z6330,Z2171,Z2171⟩,⟨Z3018,Z7131,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z763 15),Z4190,(R Z7705 u104 104),(R u15 Z763 15)⟩,⟨Z1504,Z5193,Z1504,Z1504⟩,⟨Z2355,(R Z6574 u104 104),Z2355,Z2355⟩,⟨Z3223,(R (R Z7212 u82 82) u88 88),Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3540,(R Z7355 u104 104),(R u65 Z225 65)⟩,⟨Z1071,Z4648,Z1071,Z1071⟩,⟨(R u36 Z1824 36),Z5507,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2633 113),(R Z6955 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3745,(R Z7521 u88 88),(R u65 Z437 65)⟩,⟨Z1194,Z4835,Z1194,Z1194⟩,⟨Z2087,(R Z6143 u104 104),Z2087,Z2087⟩,⟨(R u127 Z2846 127),Z7071,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z692,Z4022,Z7633,Z692⟩,⟨Z1376,(R Z5030 u76 76),Z1376,Z1376⟩,⟨Z2187,(R Z6382 u88 88),Z2187,Z2187⟩,⟨(R u124 Z3106 124),(R Z7155 u104 104),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4250,(R Z7734 u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1520,Z5221,Z1520,Z1520⟩,⟨(R u112 Z2387 112),(R Z6635 u104 104),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u127 Z3254 127),(R (R Z7231 u82 82) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z7236 u82 82),(R u1 Z5 1)⟩,⟨Z925,Z4266,(R Z7741 u104 104),Z925⟩,⟨Z1535,Z5255,Z1535,Z1535⟩,⟨Z2393,(R Z6646 u104 104),Z2393,Z2393⟩⟩,⟨⟨(R u65 Z239 65),Z3551,(R Z7399 u88 88),(R u65 Z239 65)⟩,⟨Z1077,Z4662,Z1077,Z1077⟩,⟨(R u36 Z1829 36),Z5656,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2647,Z6969,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z449 65),Z3765,(R Z7527 u88 88),(R u65 Z449 65)⟩,⟨Z1199,Z4853,Z1199,Z1199⟩,⟨Z2109,Z6159,Z2109,Z2109⟩,⟨Z2855,(R Z7083 u88 88),Z2855,Z2855⟩⟩,⟨⟨Z697,Z4038,Z7642,Z697⟩,⟨Z1390,(R Z5042 u76 76),Z1390,Z1390⟩,⟨Z2211,Z6406,Z2211,Z2211⟩,⟨(R u124 Z3117 124),Z7160,(R u124 Z3117 124),(R u124 Z3117 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3375,(R Z7254 u82 82),(R u65 Z30 65)⟩,⟨Z969,Z4342,Z7767,Z969⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5320,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),Z6706,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z284,Z3614,(R Z7437 u104 104),Z284⟩,⟨Z1093,(R Z4744 u76 76),Z1093,Z1093⟩,⟨Z1897,Z5817,Z1897,Z1897⟩,⟨(R u49 Z2707 49),Z6996,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z507 u76 76),Z3832,(R (R Z7551 u88 88) u104 104),(R Z507 u76 76)⟩,⟨(R Z1282 u90 90),Z4902,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2139,(R (R Z6206 u82 82) u104 104),Z2139,Z2139⟩,⟨Z2912,Z7102,Z2912,Z2912⟩⟩,⟨⟨Z721,(R Z4078 u76 76),Z7662,Z721⟩,⟨(R u124 Z1429 124),Z5080,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2241 u111 111),Z6482,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3154 127),(R Z7177 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3456,(R Z7282 u82 82),(R u65 Z68 65)⟩,⟨Z988,Z4468,(R Z7819 u104 104),Z988⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5390,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6902 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3670,(R Z7472 u104 104),(R u79 Z328 79)⟩,⟨Z1129,Z4771,Z1129,Z1129⟩,⟨(R (R u102 Z1971 102) u104 104),Z6042,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R Z2774 u38 38),Z7031,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u4 Z579 4),Z3884,Z7568,(R u4 Z579 4)⟩,⟨(R u26 Z1300 26),(R Z4936 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2155,(R Z6267 u104 104),Z2155,Z2155⟩,⟨Z2971,Z7119,Z2971,Z2971⟩⟩,⟨⟨(R u79 Z747 79),Z4142,(R Z7690 u104 104),(R u79 Z747 79)⟩,⟨Z1483,Z5141,Z1483,Z1483⟩,⟨Z2326,(R Z6543 u104 104),Z2326,Z2326⟩,⟨Z3202,(R Z7200 u82 82),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z159 4) 36),Z3517,(R Z7317 u88 88),(R u36 (R u4 Z159 4) 36)⟩,⟨Z1046,Z4534,Z7845,Z1046⟩,⟨Z1808,Z5457,Z1808,Z1808⟩,⟨(R Z2593 u82 82),Z6937,(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨Z377,Z3722,(R Z7508 u88 88),Z377⟩,⟨Z1183,Z4798,Z1183,Z1183⟩,⟨(R (R Z2025 u104 104) u111 111),Z6098,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u102 Z2798 102),(R Z7049 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u79 Z658 79),Z3982,Z7600,(R u79 Z658 79)⟩,⟨Z1355,(R Z4984 u76 76),Z1355,Z1355⟩,⟨Z2176,Z6346,Z2176,Z2176⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7136,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4208,(R Z7715 u104 104),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1509,Z5201,Z1509,Z1509⟩,⟨(R (R Z2374 u38 38) u48 48),Z6598,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R Z3229 u128 128),(R Z7217 u82 82),(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,(R Z7240 u82 82),(R u1 Z18 1)⟩,⟨Z938,Z4286,(R Z7752 u104 104),Z938⟩,⟨Z1542,Z5262,Z1542,Z1542⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6654,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨Z261,Z3572,(R (R Z7404 u88 88) u104 104),Z261⟩,⟨Z1081,Z4690,Z1081,Z1081⟩,⟨(R u36 (R u4 Z1833 4) 36),Z5688,(R u36 (R u4 Z1833 4) 36),(R u36 (R u4 Z1833 4) 36)⟩,⟨(R u124 Z2678 124),(R Z6975 u104 104),(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨Z459,Z3794,(R (R Z7532 u88 88) u104 104),Z459⟩,⟨Z1203,Z4876,Z1203,Z1203⟩,⟨Z2116,Z6167,Z2116,Z2116⟩,⟨Z2874,(R (R Z7088 u88 88) u104 104),Z2874,Z2874⟩⟩,⟨⟨Z707,(R Z4050 u76 76),Z7647,Z707⟩,⟨(R u26 Z1395 26),Z5058,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2217,(R Z6422 u104 104),Z2217,Z2217⟩,⟨(R (R u124 Z3122 124) u128 128),Z7165,(R (R u124 Z3122 124) u128 128),(R (R u124 Z3122 124) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3393,(R Z7260 u82 82),Z35⟩,⟨(R u4 Z973 4),Z4422,(R Z7777 u104 104),(R u4 Z973 4)⟩,⟨Z1606,Z5341,Z1606,Z1606⟩,⟨(R u113 Z2530 113),Z6886,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3618,Z7443,(R u102 Z288 102)⟩,⟨Z1098,(R Z4750 u76 76),Z1098,Z1098⟩,⟨(R u102 Z1906 102),Z5823,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2732 113),Z7005,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z3861,(R Z7556 u88 88),(R (R Z511 u76 76) u90 90)⟩,⟨Z1287,(R Z4909 u76 76),Z1287,Z1287⟩,⟨Z2143,(R Z6218 u82 82),Z2143,Z2143⟩,⟨(R u49 Z2932 49),Z7107,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4096 u76 76),(R Z7672 u104 104),(R u15 Z728 15)⟩,⟨Z1452,Z5085,Z1452,Z1452⟩,⟨(R u36 Z2251 36),Z6502,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u127 Z3165 127),(R Z7185 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3464,(R Z7287 u82 82),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1005,Z4486,(R Z7824 u104 104),Z1005⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5398,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6906 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3684,Z7486,(R u79 Z340 79)⟩,⟨Z1142,Z4777,Z1142,Z1142⟩,⟨(R u102 Z1975 102),Z6058,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2778 u38 38),Z7036,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z588,(R Z3899 u76 76),Z7574,Z588⟩,⟨(R u26 Z1304 26),(R Z4941 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2163,(R Z6294 u88 88),Z2163,Z2163⟩,⟨(R u124 Z2994 124),Z7123,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u79 Z752 79),Z4162,Z7695,(R u79 Z752 79)⟩,⟨Z1496,Z5166,Z1496,Z1496⟩,⟨(R Z2342 u111 111),Z6558,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3210,(R (R Z7204 u82 82) u88 88),Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z194,Z3527,Z7332,Z194⟩,⟨Z1053,Z4550,Z7852,Z1053⟩,⟨(R Z1815 u100 100),Z5481,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2609 49),Z6944,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3733,(R Z7512 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨Z1187,Z4806,Z1187,Z1187⟩,⟨(R u36 Z2036 36),(R Z6114 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z2814 63),(R Z7054 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z671,Z3990,(R Z7615 u104 104),Z671⟩,⟨Z1362,(R Z4995 u76 76),Z1362,Z1362⟩,⟨Z2180,(R Z6358 u88 88),Z2180,Z2180⟩,⟨(R u127 Z3061 127),Z7142,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z811,Z4226,Z7724,Z811⟩,⟨(R u26 Z1513 26),Z5207,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u112 Z2378 112),Z6614,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3235 63),(R Z7223 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3322,(R Z7244 u82 82),(R u65 Z22 65)⟩,⟨Z950,Z4302,Z7756,Z950⟩,⟨(R Z1549 u90 90),Z5289,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),Z6682,(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2504 u104 104) u111 111) 112) u128 128)⟩⟩,⟨⟨(R Z271 u38 38),Z3579,(R Z7410 u88 88),(R Z271 u38 38)⟩,⟨Z1085,(R Z4733 u76 76),Z1085,Z1085⟩,⟨(R u36 (R u4 Z1837 4) 36),Z5727,(R u36 (R u4 Z1837 4) 36),(R u36 (R u4 Z1837 4) 36)⟩,⟨Z2686,Z6981,Z2686,Z2686⟩⟩,⟨⟨(R u26 Z465 26),Z3814,(R Z7537 u88 88),(R u26 Z465 26)⟩,⟨Z1235,Z4882,Z1235,Z1235⟩,⟨Z2130,(R Z6182 u82 82),Z2130,Z2130⟩,⟨Z2883,(R Z7092 u88 88),Z2883,Z2883⟩⟩,⟨⟨Z713,(R Z4058 u76 76),Z7651,Z713⟩,⟨Z1400,Z5066,Z1400,Z1400⟩,⟨Z2224,Z6438,Z2224,Z2224⟩,⟨(R u63 Z3126 63),Z7169,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3432,(R (R Z7265 u82 82) u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨Z977,Z4438,Z7784,Z977⟩,⟨Z1630,Z5356,Z1630,Z1630⟩,⟨(R u113 Z2534 113),Z6890,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3635,Z7450,(R u102 Z292 102)⟩,⟨Z1111,Z4756,Z1111,Z1111⟩,⟨(R u102 Z1957 102),Z5838,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2743 113),(R Z7018 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3874,(R Z7560 u88 88),(R u15 Z519 15)⟩,⟨(R u26 Z1292 26),(R Z4920 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2147,(R Z6230 u82 82),Z2147,Z2147⟩,⟨(R u113 Z2947 113),(R Z7111 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4112 u76 76),Z7679,(R u15 Z734 15)⟩,⟨Z1469,Z5099,Z1469,Z1469⟩,⟨(R u124 Z2271 124),Z6522,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3186,(R Z7190 u82 82),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3489,(R Z7292 u82 82),(R u65 Z127 65)⟩,⟨(R (R Z1020 u68 68) u82 82),Z4502,(R Z7829 u104 104),(R (R Z1020 u68 68) u82 82)⟩,⟨Z1712,Z5409,Z1712,Z1712⟩,⟨(R u49 Z2550 49),(R Z6912 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3697,(R (R Z7494 u88 88) u104 104),(R u79 Z346 79)⟩,⟨Z1167,Z4784,Z1167,Z1167⟩,⟨Z1998,Z6070,Z1998,Z1998⟩,⟨(R u102 Z2787 102),(R Z7040 u82 82),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z622 15),Z3951,Z7583,(R u15 Z622 15)⟩,⟨(R u26 Z1308 26),(R Z4949 u76 76),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2168,Z6314,Z2168,Z2168⟩,⟨(R u124 Z3005 124),Z7127,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u15 Z759 15),Z4178,Z7700,(R u15 Z759 15)⟩,⟨(R u26 Z1501 26),Z5177,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2347 u111 111),Z6566,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3220,(R (R (R Z7208 u82 82) u88 88) u104 104),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3536,Z7340,(R u1 Z201 1)⟩,⟨Z1064,Z4630,Z1064,Z1064⟩,⟨(R u36 Z1821 36),Z5491,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2623 113),(R Z6948 u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3741,(R Z7518 u88 88),(R u1 Z415 1)⟩,⟨Z1191,Z4812,Z1191,Z1191⟩,⟨(R (R Z2054 u38 38) u48 48),Z6130,(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨(R u127 Z2837 127),Z7067,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z689,Z4006,Z7629,Z689⟩,⟨Z1369,(R Z5009 u76 76),Z1369,Z1369⟩,⟨Z2184,(R Z6370 u88 88),Z2184,Z2184⟩,⟨(R u124 Z3100 124),(R Z7152 u104 104),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4236,Z7729,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u26 Z1517 26),Z5214,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2384,(R Z6630 u104 104),Z2384,Z2384⟩,⟨(R u63 Z3241 63),(R Z7227 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,(R Z7248 u82 82),(R u65 Z26 65)⟩,⟨Z964,Z4322,Z7761,Z964⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5314,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2514 49),Z6691,(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z276,Z3594,(R Z7427 u104 104),Z276⟩,⟨Z1089,(R Z4738 u76 76),Z1089,Z1089⟩,⟨(R Z1892 u38 38),Z5737,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2700,(R Z6985 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u26 Z478 26),Z3826,(R (R Z7547 u88 88) u104 104),(R u26 Z478 26)⟩,⟨Z1261,Z4889,Z1261,Z1261⟩,⟨Z2135,(R Z6194 u82 82),Z2135,Z2135⟩,⟨(R (R Z2907 u88 88) u128 128),Z7096,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨Z717,(R Z4070 u76 76),Z7655,Z717⟩,⟨(R u26 Z1408 26),Z5073,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R Z2236 u111 111),Z6455,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u63 Z3140 63),(R Z7173 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3439,(R (R Z7275 u82 82) u104 104),(R u1 Z43 1)⟩,⟨Z983,Z4448,Z7794,Z983⟩,⟨(R Z1655 u128 128),Z5366,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u113 Z2538 113),Z6897,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3661,(R Z7461 u104 104),(R u15 Z308 15)⟩,⟨(R (R Z1124 u82 82) u88 88),Z4765,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u102 Z1967 102),Z5856,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2753,Z7023,Z2753,Z2753⟩⟩,⟨⟨(R u79 Z555 79),Z3879,(R Z7564 u88 88),(R u79 Z555 79)⟩,⟨(R u26 Z1296 26),(R Z4926 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2151,Z6246,Z2151,Z2151⟩,⟨(R u113 Z2956 113),Z7115,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z742 79),Z4124,Z7685,(R u79 Z742 79)⟩,⟨Z1479,Z5127,Z1479,Z1479⟩,⟨Z2300,Z6534,Z2300,Z2300⟩,⟨Z3197,(R (R Z7195 u82 82) u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3496,(R Z7309 u88 88),(R Z139 u68 68)⟩,⟨Z1025,Z4524,Z7833,Z1025⟩,⟨(R u102 Z1757 102),Z5440,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2570 113),Z6921,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u4 Z365 4),Z3710,(R Z7502 u88 88),(R u4 Z365 4)⟩,⟨(R Z1176 u88 88),Z4792,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2015,Z6082,Z2015,Z2015⟩,⟨(R u102 Z2793 102),(R Z7044 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u79 Z647 79),(R Z3975 u76 76),(R Z7590 u104 104),(R u79 Z647 79)⟩,⟨Z1343,(R Z4959 u76 76),Z1343,Z1343⟩,⟨Z2172,Z6334,Z2172,Z2172⟩,⟨(R u63 Z3037 63),Z7132,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4192,Z7709,(R u15 Z764 15)⟩,⟨(R u26 Z1505 26),Z5195,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2358,(R Z6575 u104 104),Z2358,Z2358⟩,⟨(R Z3224 u128 128),(R (R Z7213 u82 82) u88 88),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3542,Z7357,(R u65 Z226 65)⟩,⟨Z1072,Z4650,Z1072,Z1072⟩,⟨(R u36 (R u4 Z1825 4) 36),Z5601,(R u36 (R u4 Z1825 4) 36),(R u36 (R u4 Z1825 4) 36)⟩,⟨(R u113 Z2634 113),(R Z6956 u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3746,(R Z7522 u88 88),(R u65 Z440 65)⟩,⟨Z1195,Z4838,Z1195,Z1195⟩,⟨Z2104,Z6146,Z2104,Z2104⟩,⟨(R u127 Z2847 127),Z7073,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z693,Z4024,(R Z7636 u104 104),Z693⟩,⟨Z1381,(R Z5031 u76 76),Z1381,Z1381⟩,⟨Z2188,(R Z6390 u88 88),Z2188,Z2188⟩,⟨(R u124 Z3107 124),(R Z7156 u104 104),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u26 Z875 26),Z4252,Z7736,(R u26 Z875 26)⟩,⟨Z1528,Z5236,Z1528,Z1528⟩,⟨(R u112 (R u102 Z2388 102) 112),(R Z6638 u104 104),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨(R u127 Z3256 127),(R Z7232 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3266 63),(R Z7237 u82 82),(R u1 Z6 1)⟩,⟨Z926,Z4270,(R Z7749 u104 104),Z926⟩,⟨Z1536,Z5257,Z1536,Z1536⟩,⟨(R u102 Z2394 102),(R Z6647 u104 104),(R u102 Z2394 102),(R u102 Z2394 102)⟩⟩,⟨⟨Z247,Z3553,(R Z7400 u88 88),Z247⟩,⟨Z1078,Z4670,Z1078,Z1078⟩,⟨(R u36 Z1830 36),Z5660,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2659 36),Z6970,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨(R u65 Z450 65),Z3771,(R Z7528 u88 88),(R u65 Z450 65)⟩,⟨Z1200,Z4854,Z1200,Z1200⟩,⟨Z2110,Z6162,Z2110,Z2110⟩,⟨Z2859,(R Z7084 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z702,Z4040,Z7643,Z702⟩,⟨Z1392,(R Z5048 u76 76),Z1392,Z1392⟩,⟨Z2212,Z6410,Z2212,Z2212⟩,⟨(R (R u124 Z3118 124) u128 128),Z7162,(R (R u124 Z3118 124) u128 128),(R (R u124 Z3118 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3378,(R Z7255 u82 82),(R u65 Z31 65)⟩,⟨Z970,Z4350,Z7768,Z970⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5321,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z6707,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z285,Z3615,Z7440,Z285⟩,⟨Z1094,(R Z4745 u76 76),Z1094,Z1094⟩,⟨(R u102 Z1899 102),Z5818,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2719 49),Z6998,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z3847,(R Z7552 u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨(R Z1283 u90 90),(R Z4904 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2140,(R (R Z6207 u82 82) u104 104),Z2140,Z2140⟩,⟨(R u49 Z2920 49),Z7104,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z722,(R Z4080 u76 76),(R Z7668 u104 104),Z722⟩,⟨(R u124 Z1438 124),Z5081,(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2242,Z6491,Z2242,Z2242⟩,⟨(R u127 Z3162 127),(R Z7178 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,(R Z7284 u82 82),(R u65 Z70 65)⟩,⟨(R u4 Z989 4),Z4470,(R Z7820 u104 104),(R u4 Z989 4)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5392,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2543 49),(R (R Z6903 u82 82) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3680,(R Z7473 u104 104),(R u79 Z331 79)⟩,⟨Z1130,Z4772,Z1130,Z1130⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6046 u88 88),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2775,Z7032,Z2775,Z2775⟩⟩,⟨⟨(R u4 Z580 4),Z3885,Z7569,(R u4 Z580 4)⟩,⟨(R u26 Z1301 26),(R Z4937 u76 76),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2156,Z6282,Z2156,Z2156⟩,⟨(R u26 Z2984 26),Z7120,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u79 Z748 79),Z4146,Z7691,(R u79 Z748 79)⟩,⟨Z1491,Z5145,Z1491,Z1491⟩,⟨Z2328,Z6546,Z2328,Z2328⟩,⟨Z3203,(R Z7201 u82 82),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z160 4) 36),Z3519,(R Z7319 u88 88),(R u36 (R u4 Z160 4) 36)⟩,⟨Z1048,Z4536,Z7846,Z1048⟩,⟨(R Z1812 u100 100),Z5458,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2597 49),(R Z6939 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3724,(R Z7509 u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1184,Z4800,Z1184,Z1184⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6102 u82 82),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u102 Z2799 102),(R Z7050 u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z659 79),Z3984,Z7602,(R u79 Z659 79)⟩,⟨Z1356,(R Z4988 u76 76),Z1356,Z1356⟩,⟨Z2177,(R Z6350 u88 88),Z2177,Z2177⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7139,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4210,(R Z7716 u104 104),(R u79 Z792 79)⟩,⟨Z1510,Z5202,Z1510,Z1510⟩,⟨(R u112 Z2375 112),(R Z6602 u104 104),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u63 Z3232 63),(R Z7218 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,(R (R Z7241 u82 82) u104 104),(R u65 Z19 65)⟩,⟨Z940,Z4290,(R Z7753 u104 104),Z940⟩,⟨Z1546,Z5265,Z1546,Z1546⟩,⟨(R u112 Z2493 112),Z6663,(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨Z264,Z3575,(R Z7406 u88 88),Z264⟩,⟨Z1082,Z4698,Z1082,Z1082⟩,⟨(R u36 (R u4 Z1834 4) 36),Z5690,(R u36 (R u4 Z1834 4) 36),(R u36 (R u4 Z1834 4) 36)⟩,⟨Z2680,Z6977,Z2680,Z2680⟩⟩,⟨⟨Z460,Z3800,(R Z7534 u88 88),Z460⟩,⟨Z1204,Z4877,Z1204,Z1204⟩,⟨Z2121,(R Z6170 u82 82),Z2121,Z2121⟩,⟨Z2875,(R Z7089 u88 88),Z2875,Z2875⟩⟩,⟨⟨Z708,(R Z4052 u76 76),Z7648,Z708⟩,⟨(R u26 Z1396 26),Z5061,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2218,(R Z6423 u104 104),Z2218,Z2218⟩,⟨(R (R u124 Z3123 124) u128 128),Z7166,(R (R u124 Z3123 124) u128 128),(R (R u124 Z3123 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3395,(R Z7262 u82 82),(R u4 (R u1 Z36 1) 4)⟩,⟨Z974,Z4424,(R Z7779 u104 104),Z974⟩,⟨Z1627,Z5346,Z1627,Z1627⟩,⟨(R u113 Z2531 113),(R Z6887 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3619,Z7444,(R u102 Z289 102)⟩,⟨Z1100,Z4751,Z1100,Z1100⟩,⟨Z1923,Z5827,Z1923,Z1923⟩,⟨(R u113 Z2733 113),Z7006,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z512,Z3866,(R Z7557 u88 88),Z512⟩,⟨(R u26 Z1289 26),(R Z4910 u76 76),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2144,(R Z6222 u82 82),Z2144,Z2144⟩,⟨(R u113 Z2940 113),Z7108,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4098 u76 76),Z7673,(R u15 Z730 15)⟩,⟨Z1464,Z5087,Z1464,Z1464⟩,⟨(R u36 Z2257 36),(R Z6506 u104 104),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u127 Z3166 127),(R Z7186 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3465,(R Z7289 u82 82),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z4490,(R Z7825 u104 104),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5400,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6907 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3686,Z7488,(R u79 Z341 79)⟩,⟨Z1153,Z4778,Z1153,Z1153⟩,⟨(R (R u102 Z1976 102) u104 104),Z6062,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z2779 u38 38),(R Z7037 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z618,Z3911,Z7575,Z618⟩,⟨(R u26 Z1305 26),(R Z4944 u76 76),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2164,Z6298,Z2164,Z2164⟩,⟨Z2997,Z7124,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z754 79),Z4166,Z7696,(R u79 Z754 79)⟩,⟨Z1497,Z5167,Z1497,Z1497⟩,⟨(R Z2343 u111 111),Z6559,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3211,(R (R Z7205 u82 82) u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3528,Z7334,(R u1 Z195 1)⟩,⟨Z1057,Z4552,Z1057,Z1057⟩,⟨Z1817,Z5485,Z1817,Z1817⟩,⟨(R u49 Z2610 49),Z6945,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z3735,(R Z7513 u88 88),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1188,Z4807,Z1188,Z1188⟩,⟨(R u36 Z2037 36),Z6118,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z2815 63),Z7055,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z680,Z3998,(R Z7617 u104 104),Z680⟩,⟨Z1363,(R Z4999 u76 76),Z1363,Z1363⟩,⟨Z2181,(R Z6359 u88 88),Z2181,Z2181⟩,⟨(R u127 Z3062 127),Z7144,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4228,Z7725,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1514,Z5209,Z1514,Z1514⟩,⟨Z2381,Z6618,Z2381,Z2381⟩,⟨(R u63 Z3237 63),(R Z7224 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3324,(R Z7245 u82 82),(R u65 Z23 65)⟩,⟨Z951,Z4303,Z7758,Z951⟩,⟨Z1550,Z5295,Z1550,Z1550⟩,⟨(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),Z6686,(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2505 u104 104) u111 111) 112) u128 128)⟩⟩,⟨⟨(R Z272 u38 38),Z3589,Z7412,(R Z272 u38 38)⟩,⟨Z1086,(R Z4734 u76 76),Z1086,Z1086⟩,⟨(R u36 (R u4 Z1838 4) 36),Z5729,(R u36 (R u4 Z1838 4) 36),(R u36 (R u4 Z1838 4) 36)⟩,⟨(R u124 Z2688 124),Z6982,(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R u26 Z471 26),Z3816,(R Z7538 u88 88),(R u26 Z471 26)⟩,⟨(R u26 Z1236 26),Z4884,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2131,(R Z6185 u82 82),Z2131,Z2131⟩,⟨Z2884,(R Z7093 u88 88),Z2884,Z2884⟩⟩,⟨⟨Z714,(R Z4060 u76 76),Z7652,Z714⟩,⟨Z1402,Z5067,Z1402,Z1402⟩,⟨Z2230,Z6442,Z2230,Z2230⟩,⟨(R u63 Z3127 63),Z7170,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3433,(R (R Z7272 u82 82) u104 104),(R u1 Z40 1)⟩,⟨(R u4 Z978 4),Z4440,Z7788,(R u4 Z978 4)⟩,⟨Z1631,Z5360,Z1631,Z1631⟩,⟨(R u113 Z2535 113),Z6891,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3637,Z7451,(R u102 Z293 102)⟩,⟨Z1112,Z4757,Z1112,Z1112⟩,⟨(R u102 Z1958 102),Z5844,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2744 113),(R Z7019 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3875,(R Z7561 u88 88),(R u15 Z531 15)⟩,⟨(R u26 Z1293 26),(R Z4921 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2148,(R Z6231 u82 82),Z2148,Z2148⟩,⟨(R u113 Z2952 113),Z7112,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4118 u76 76),Z7680,(R u15 Z735 15)⟩,⟨Z1470,Z5101,Z1470,Z1470⟩,⟨(R u124 (R u112 Z2274 112) 124),Z6523,(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨Z3194,(R Z7191 u82 82),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3491,Z7296,(R u65 Z128 65)⟩,⟨(R (R Z1021 u68 68) u88 88),Z4510,(R Z7830 u104 104),(R (R Z1021 u68 68) u88 88)⟩,⟨(R u36 Z1726 36),Z5416,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u49 Z2551 49),(R Z6914 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z349,Z3701,(R Z7498 u88 88),Z349⟩,⟨Z1168,Z4786,Z1168,Z1168⟩,⟨Z2001,(R Z6074 u104 104),Z2001,Z2001⟩,⟨(R u102 Z2789 102),(R Z7041 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u15 Z634 15),Z3955,Z7584,(R u15 Z634 15)⟩,⟨(R u26 Z1311 26),(R Z4951 u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2169,(R Z6322 u104 104),Z2169,Z2169⟩,⟨Z3008,Z7128,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z760 15),Z4186,Z7702,(R u15 Z760 15)⟩,⟨Z1502,Z5178,Z1502,Z1502⟩,⟨Z2348,Z6567,Z2348,Z2348⟩,⟨Z3221,(R (R Z7210 u82 82) u88 88),Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3538,Z7351,(R u1 Z213 1)⟩,⟨Z1069,Z4638,Z1069,Z1069⟩,⟨(R u36 (R u4 Z1822 4) 36),Z5493,(R u36 (R u4 Z1822 4) 36),(R u36 (R u4 Z1822 4) 36)⟩,⟨(R u113 Z2624 113),(R (R Z6952 u88 88) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3742,(R Z7519 u88 88),(R u1 Z426 1)⟩,⟨Z1192,Z4827,Z1192,Z1192⟩,⟨Z2083,Z6131,Z2083,Z2083⟩,⟨(R u127 Z2840 127),(R Z7068 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z690,Z4008,Z7631,Z690⟩,⟨Z1371,(R Z5011 u76 76),Z1371,Z1371⟩,⟨Z2185,(R (R Z6374 u88 88) u104 104),Z2185,Z2185⟩,⟨(R u124 Z3101 124),(R Z7153 u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4242,Z7730,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u26 Z1518 26),Z5215,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u112 (R u102 Z2385 102) 112),(R Z6631 u104 104),(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,⟨(R u63 Z3247 63),(R Z7228 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3357,(R (R Z7250 u82 82) u104 104),(R u65 Z27 65)⟩,⟨Z965,Z4326,Z7762,Z965⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5315,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),Z6694,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u102 Z277 102),Z3595,Z7429,(R u102 Z277 102)⟩,⟨Z1090,(R Z4739 u76 76),Z1090,Z1090⟩,⟨(R Z1893 u38 38),Z5738,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2701 49),Z6989,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z492,Z3827,(R (R Z7548 u88 88) u104 104),Z492⟩,⟨Z1273,Z4891,Z1273,Z1273⟩,⟨Z2136,(R Z6195 u82 82),Z2136,Z2136⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),Z7097,(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z718,(R Z4072 u76 76),Z7657,Z718⟩,⟨Z1411,Z5075,Z1411,Z1411⟩,⟨(R Z2237 u111 111),(R Z6466 u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u127 Z3151 127),(R (R Z7174 u82 82) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,(R (R Z7276 u82 82) u104 104),(R u1 Z44 1)⟩,⟨(R u4 Z984 4),Z4450,Z7795,(R u4 Z984 4)⟩,⟨(R (R Z1656 u88 88) u128 128),Z5367,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u113 Z2539 113),Z6898,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3665,(R Z7469 u104 104),(R u15 Z309 15)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4767,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u102 Z1968 102),Z6030,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2755,Z7026,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z556 79),Z3880,(R Z7565 u88 88),(R u79 Z556 79)⟩,⟨(R u26 Z1297 26),(R Z4929 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2152,Z6250,Z2152,Z2152⟩,⟨(R u113 Z2958 113),Z7116,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z743 79),Z4126,Z7686,(R u79 Z743 79)⟩,⟨Z1480,Z5131,Z1480,Z1480⟩,⟨Z2316,Z6535,Z2316,Z2316⟩,⟨Z3199,(R Z7196 u82 82),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z150 4) 36),Z3498,(R Z7310 u88 88),(R u36 (R u4 Z150 4) 36)⟩,⟨Z1038,Z4528,Z7836,Z1038⟩,⟨(R Z1762 u100 100),Z5443,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2572 113),(R Z6932 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u4 Z366 4),Z3716,(R Z7503 u88 88),(R u4 Z366 4)⟩,⟨(R Z1177 u88 88),Z4793,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2019,Z6086,Z2019,Z2019⟩,⟨Z2794,(R (R Z7046 u82 82) u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u79 Z648 79),(R Z3976 u76 76),Z7592,(R u79 Z648 79)⟩,⟨Z1344,(R Z4963 u76 76),Z1344,Z1344⟩,⟨Z2173,Z6338,Z2173,Z2173⟩,⟨(R Z3042 u60 60),Z7133,(R Z3042 u60 60),(R Z3042 u60 60)⟩⟩,⟨⟨(R u15 Z766 15),Z4194,Z7710,(R u15 Z766 15)⟩,⟨(R u26 Z1506 26),Z5196,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2367,Z6582,Z2367,Z2367⟩,⟨(R Z3225 u128 128),(R (R Z7214 u82 82) u88 88),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3543,Z7365,(R u65 Z227 65)⟩,⟨Z1074,Z4652,Z1074,Z1074⟩,⟨(R u36 Z1826 36),Z5605,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2635 113),(R Z6957 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3749,(R (R Z7524 u88 88) u104 104),(R u65 Z441 65)⟩,⟨Z1196,Z4842,Z1196,Z1196⟩,⟨Z2105,Z6150,Z2105,Z2105⟩,⟨(R u127 Z2849 127),Z7080,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z694,Z4026,Z7638,Z694⟩,⟨Z1382,(R Z5037 u76 76),Z1382,Z1382⟩,⟨Z2189,(R Z6394 u88 88),Z2189,Z2189⟩,⟨(R u124 Z3111 124),(R Z7157 u104 104),(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨Z887,Z4254,Z7738,Z887⟩,⟨Z1529,Z5244,Z1529,Z1529⟩,⟨(R u112 (R u102 Z2389 102) 112),(R Z6639 u104 104),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨(R u127 Z3257 127),(R Z7233 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3268 63),(R Z7238 u82 82),(R u1 Z8 1)⟩,⟨Z935,Z4272,(R Z7750 u104 104),Z935⟩,⟨Z1540,Z5260,Z1540,Z1540⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6650 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z249,Z3564,(R Z7401 u88 88),Z249⟩,⟨Z1079,Z4674,Z1079,Z1079⟩,⟨(R u36 (R u4 Z1831 4) 36),Z5662,(R u36 (R u4 Z1831 4) 36),(R u36 (R u4 Z1831 4) 36)⟩,⟨(R u36 Z2666 36),Z6971,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z452 65),Z3773,(R Z7529 u88 88),(R u65 Z452 65)⟩,⟨Z1201,Z4856,Z1201,Z1201⟩,⟨Z2112,Z6165,Z2112,Z2112⟩,⟨Z2871,(R Z7085 u88 88),Z2871,Z2871⟩⟩,⟨⟨Z703,Z4046,(R Z7645 u104 104),Z703⟩,⟨Z1393,(R Z5055 u76 76),Z1393,Z1393⟩,⟨Z2214,Z6411,Z2214,Z2214⟩,⟨(R (R u124 Z3119 124) u128 128),Z7163,(R (R u124 Z3119 124) u128 128),(R (R u124 Z3119 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3380,(R Z7256 u82 82),(R u65 Z32 65)⟩,⟨Z971,Z4358,Z7770,Z971⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5324,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),(R Z6884 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u102 Z286 102),Z3616,Z7441,(R u102 Z286 102)⟩,⟨Z1095,(R Z4746 u76 76),Z1095,Z1095⟩,⟨(R u102 Z1900 102),Z5820,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2727 113),Z6999,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z3854,(R Z7553 u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1285 u90 90),(R Z4905 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2141,(R Z6210 u82 82),Z2141,Z2141⟩,⟨(R u49 Z2921 49),Z7105,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z723,(R Z4090 u76 76),(R Z7670 u104 104),Z723⟩,⟨(R (R Z1441 u76 76) u90 90),Z5082,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u36 Z2244 36),Z6494,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3163 127),(R (R Z7181 u82 82) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3460,(R Z7285 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u4 Z990 4),Z4482,(R Z7821 u104 104),(R u4 Z990 4)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5394,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6904 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3682,Z7481,(R u79 Z334 79)⟩,⟨Z1135,Z4773,Z1135,Z1135⟩,⟨(R (R u102 Z1973 102) u104 104),Z6050,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z2776 u38 38),Z7033,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z581,Z3886,(R Z7571 u104 104),Z581⟩,⟨(R u26 Z1302 26),(R Z4939 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2159,Z6286,Z2159,Z2159⟩,⟨(R Z2986 u60 60),(R Z7121 u104 104),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u79 Z749 79),Z4148,Z7692,(R u79 Z749 79)⟩,⟨Z1494,Z5147,Z1494,Z1494⟩,⟨Z2329,Z6547,Z2329,Z2329⟩,⟨Z3208,(R (R Z7202 u82 82) u88 88),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z161 4) 36),Z3524,Z7321,(R u36 (R u4 Z161 4) 36)⟩,⟨Z1051,Z4542,Z7847,Z1051⟩,⟨(R Z1813 u100 100),Z5461,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2598 49),Z6941,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3726,(R Z7510 u88 88),(R (R Z401 u68 68) u104 104)⟩,⟨Z1185,Z4801,Z1185,Z1185⟩,⟨(R (R Z2028 u104 104) u111 111),Z6106,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z2801,(R Z7051 u82 82),Z2801,Z2801⟩⟩,⟨⟨(R u79 Z660 79),Z3986,Z7604,(R u79 Z660 79)⟩,⟨Z1357,(R Z4990 u76 76),Z1357,Z1357⟩,⟨Z2178,(R Z6354 u88 88),Z2178,Z2178⟩,⟨(R u127 Z3056 127),Z7140,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4222,(R Z7717 u104 104),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u26 Z1511 26),Z5203,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u112 (R u102 Z2376 102) 112),(R Z6603 u104 104),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨(R u63 Z3233 63),(R (R Z7220 u82 82) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3320,(R Z7242 u82 82),(R u65 Z20 65)⟩,⟨Z948,Z4294,Z7754,Z948⟩,⟨(R Z1547 u90 90),Z5267,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),Z6670,(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128),(R (R u112 (R (R Z2501 u104 104) u111 111) 112) u128 128)⟩⟩,⟨⟨(R Z269 u38 38),Z3577,(R Z7408 u88 88),(R Z269 u38 38)⟩,⟨Z1083,Z4706,Z1083,Z1083⟩,⟨(R u36 Z1835 36),Z5706,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u124 Z2682 124),Z6978,(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨(R u26 Z462 26),Z3810,(R Z7535 u88 88),(R u26 Z462 26)⟩,⟨Z1205,Z4878,Z1205,Z1205⟩,⟨Z2122,(R Z6174 u82 82),Z2122,Z2122⟩,⟨Z2878,(R Z7090 u88 88),Z2878,Z2878⟩⟩,⟨⟨Z709,(R Z4054 u76 76),Z7649,Z709⟩,⟨(R u26 Z1397 26),Z5062,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2219,Z6430,Z2219,Z2219⟩,⟨Z3124,Z7167,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3397,(R Z7263 u82 82),(R u4 (R u1 Z37 1) 4)⟩,⟨Z975,Z4426,(R Z7780 u104 104),Z975⟩,⟨Z1628,Z5349,Z1628,Z1628⟩,⟨(R u113 Z2532 113),Z6888,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨Z290,Z3620,(R Z7446 u104 104),Z290⟩,⟨Z1102,Z4752,Z1102,Z1102⟩,⟨(R u102 Z1955 102),Z5831,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2738 113),Z7007,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3868,(R Z7558 u88 88),(R u15 Z517 15)⟩,⟨(R u26 Z1290 26),(R Z4914 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2145,(R Z6223 u82 82),Z2145,Z2145⟩,⟨(R u113 Z2943 113),Z7109,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4100 u76 76),Z7677,(R u15 Z731 15)⟩,⟨Z1465,Z5091,Z1465,Z1465⟩,⟨(R (R Z2265 u48 48) u60 60),(R Z6507 u104 104),(R (R Z2265 u48 48) u60 60),(R (R Z2265 u48 48) u60 60)⟩,⟨Z3175,(R Z7187 u82 82),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3467,(R Z7290 u82 82),(R u1 Z102 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4494,(R Z7826 u104 104),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5403,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2548 49),(R Z6908 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3688,(R Z7489 u88 88),(R u79 Z343 79)⟩,⟨Z1154,Z4781,Z1154,Z1154⟩,⟨Z1977,Z6063,Z1977,Z1977⟩,⟨Z2781,(R Z7038 u82 82),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z619 15),Z3931,Z7577,(R u15 Z619 15)⟩,⟨(R u26 Z1306 26),(R Z4945 u76 76),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2165,Z6302,Z2165,Z2165⟩,⟨(R u124 Z3002 124),Z7125,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4168,(R Z7698 u104 104),(R (R u79 Z757 79) u111 111)⟩,⟨Z1499,Z5173,Z1499,Z1499⟩,⟨(R Z2344 u111 111),Z6562,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3212,(R (R Z7206 u82 82) u88 88),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3530,(R Z7336 u104 104),(R u1 Z199 1)⟩,⟨Z1058,Z4622,Z1058,Z1058⟩,⟨(R u36 Z1819 36),Z5488,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2621 113),(R Z6946 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z3738,(R (R Z7515 u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1189,Z4808,Z1189,Z1189⟩,⟨Z2040,Z6122,Z2040,Z2040⟩,⟨(R u63 Z2826 63),Z7057,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z686,Z4002,Z7624,Z686⟩,⟨Z1364,(R Z5001 u76 76),Z1364,Z1364⟩,⟨Z2182,(R Z6362 u88 88),Z2182,Z2182⟩,⟨(R u127 Z3063 127),(R Z7145 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4230,Z7726,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1515,Z5210,Z1515,Z1515⟩,⟨(R u102 Z2382 102),Z6619,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3238 63),(R Z7225 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3325,(R Z7246 u82 82),(R u65 Z24 65)⟩,⟨Z960,Z4310,Z7759,Z960⟩,⟨(R Z1551 u90 90),Z5304,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2509 49),Z6687,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R Z273 u38 38),Z3591,Z7423,(R Z273 u38 38)⟩,⟨Z1087,(R Z4735 u76 76),Z1087,Z1087⟩,⟨Z1871,Z5733,Z1871,Z1871⟩,⟨(R u124 Z2691 124),Z6983,(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨Z472,Z3817,(R Z7544 u88 88),Z472⟩,⟨(R u26 Z1241 26),Z4886,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2133,(R Z6186 u82 82),Z2133,Z2133⟩,⟨Z2886,(R Z7094 u88 88),Z2886,Z2886⟩⟩,⟨⟨Z715,(R Z4062 u76 76),(R Z7653 u104 104),Z715⟩,⟨(R u26 Z1405 26),Z5070,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2231,Z6446,Z2231,Z2231⟩,⟨(R u63 Z3128 63),Z7171,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,(R (R Z7273 u82 82) u104 104),(R u1 Z41 1)⟩,⟨(R u4 Z980 4),Z4442,Z7790,(R u4 Z980 4)⟩,⟨Z1644,Z5362,Z1644,Z1644⟩,⟨(R u113 Z2536 113),(R Z6894 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨Z294,Z3639,Z7458,Z294⟩,⟨Z1122,Z4761,Z1122,Z1122⟩,⟨(R u102 Z1959 102),Z5851,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2745 113),(R Z7020 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3877,(R Z7562 u88 88),(R u79 Z550 79)⟩,⟨(R u26 Z1294 26),(R Z4922 u76 76),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2149,Z6234,Z2149,Z2149⟩,⟨(R u113 Z2953 113),Z7113,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4120 u76 76),Z7681,(R u15 Z737 15)⟩,⟨Z1471,Z5116,Z1471,Z1471⟩,⟨(R u124 (R u112 Z2280 112) 124),Z6526,(R u124 (R u112 Z2280 112) 124),(R u124 (R u112 Z2280 112) 124)⟩,⟨Z3195,(R Z7192 u82 82),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3493,(R Z7307 u88 88),(R u65 Z129 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z4512,(R Z7831 u104 104),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R Z1737 u38 38),Z5432,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2568 113),(R Z6915 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z353,Z3703,(R Z7500 u88 88),Z353⟩,⟨Z1171,Z4788,Z1171,Z1171⟩,⟨Z2002,(R Z6075 u104 104),Z2002,Z2002⟩,⟨Z2790,(R Z7042 u82 82),Z2790,Z2790⟩⟩,⟨⟨(R u79 Z645 79),(R Z3973 u76 76),Z7586,(R u79 Z645 79)⟩,⟨(R u26 Z1314 26),(R Z4954 u76 76),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2170,(R Z6323 u104 104),Z2170,Z2170⟩,⟨(R Z3016 u90 90),(R Z7130 u104 104),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z761 15),Z4188,Z7703,(R u15 Z761 15)⟩,⟨Z1503,Z5191,Z1503,Z1503⟩,⟨Z2354,Z6570,Z2354,Z2354⟩,⟨Z3222,(R (R Z7211 u82 82) u88 88),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3539,Z7352,(R u65 Z221 65)⟩,⟨Z1070,Z4646,Z1070,Z1070⟩,⟨(R u36 Z1823 36),Z5496,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2632 113),(R Z6954 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3743,(R Z7520 u88 88),(R u65 Z434 65)⟩,⟨Z1193,Z4831,Z1193,Z1193⟩,⟨Z2084,(R Z6142 u104 104),Z2084,Z2084⟩,⟨(R u127 Z2841 127),Z7069,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z691,Z4018,Z7632,Z691⟩,⟨Z1375,(R Z5029 u76 76),Z1375,Z1375⟩,⟨Z2186,(R (R Z6375 u88 88) u104 104),Z2186,Z2186⟩,⟨(R u124 Z3105 124),(R Z7154 u104 104),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4244,Z7732,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u26 Z1519 26),Z5219,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u112 Z2386 112),(R Z6634 u104 104),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u127 Z3253 127),(R Z7229 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3372,(R Z7251 u82 82),(R u65 Z28 65)⟩,⟨Z966,Z4328,Z7765,Z966⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5316,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),Z6698,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z281,Z3596,Z7432,Z281⟩,⟨Z1091,(R Z4740 u76 76),Z1091,Z1091⟩,⟨(R Z1894 u38 38),Z5740,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2705 49),Z6990,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z503,Z3829,(R (R Z7549 u88 88) u104 104),Z503⟩,⟨Z1274,Z4895,Z1274,Z1274⟩,⟨Z2137,(R Z6198 u82 82),Z2137,Z2137⟩,⟨(R (R (R Z2910 u88 88) u104 104) u128 128),Z7098,(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R (R Z2910 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z719,(R Z4074 u76 76),Z7658,Z719⟩,⟨Z1425,Z5076,Z1425,Z1425⟩,⟨(R Z2238 u111 111),(R Z6467 u104 104),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3152 127),(R Z7175 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,(R (R Z7277 u82 82) u104 104),(R u1 Z45 1)⟩,⟨(R u4 Z986 4),Z4458,(R Z7801 u104 104),(R u4 Z986 4)⟩,⟨(R (R Z1657 u88 88) u128 128),Z5370,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u113 Z2540 113),Z6899,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3666,(R Z7470 u104 104),(R u15 Z317 15)⟩,⟨(R Z1126 u88 88),Z4768,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u102 Z1969 102),(R Z6034 u82 82),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2764,Z7028,Z2764,Z2764⟩⟩,⟨⟨(R u79 Z557 79),Z3881,(R Z7566 u88 88),(R u79 Z557 79)⟩,⟨(R u26 Z1298 26),(R Z4930 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2153,Z6255,Z2153,Z2153⟩,⟨Z2961,Z7117,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z744 79),Z4130,Z7687,(R u79 Z744 79)⟩,⟨Z1481,Z5135,Z1481,Z1481⟩,⟨Z2318,Z6538,Z2318,Z2318⟩,⟨Z3200,(R Z7197 u82 82),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u36 (R u4 Z156 4) 36),Z3500,(R (R Z7313 u88 88) u104 104),(R u36 (R u4 Z156 4) 36)⟩,⟨Z1044,Z4530,Z7839,Z1044⟩,⟨Z1765,Z5447,Z1765,Z1765⟩,⟨(R u113 Z2573 113),Z6934,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z369,Z3718,(R (R Z7505 u88 88) u104 104),Z369⟩,⟨(R Z1179 u88 88),Z4794,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2022,Z6090,Z2022,Z2022⟩,⟨(R u102 Z2795 102),(R Z7047 u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u79 Z656 79),Z3978,Z7594,(R u79 Z656 79)⟩,⟨Z1345,(R Z4965 u76 76),Z1345,Z1345⟩,⟨Z2174,Z6339,Z2174,Z2174⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7134,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4202,(R Z7713 u104 104),(R u79 Z786 79)⟩,⟨(R u26 Z1507 26),Z5197,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R (R Z2369 u38 38) u48 48),Z6590,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R Z3226 u128 128),(R Z7215 u82 82),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3546,(R Z7381 u104 104),(R u65 Z232 65)⟩,⟨Z1075,Z4654,Z1075,Z1075⟩,⟨(R u36 (R u4 Z1827 4) 36),Z5607,(R u36 (R u4 Z1827 4) 36),(R u36 (R u4 Z1827 4) 36)⟩,⟨(R u113 Z2636 113),(R Z6958 u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3756,(R Z7525 u88 88),(R u65 Z446 65)⟩,⟨Z1197,Z4846,Z1197,Z1197⟩,⟨Z2107,Z6154,Z2107,Z2107⟩,⟨(R u127 Z2850 127),Z7081,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z695,Z4030,Z7639,Z695⟩,⟨Z1388,(R Z5039 u76 76),Z1388,Z1388⟩,⟨Z2205,(R Z6398 u88 88),Z2205,Z2205⟩,⟨(R u124 Z3112 124),Z7158,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨Z917,Z4256,Z7739,Z917⟩,⟨Z1530,Z5246,Z1530,Z1530⟩,⟨(R u102 Z2391 102),(R Z6642 u104 104),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3259 127),(R Z7234 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36625 ok36625)
