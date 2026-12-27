import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s23199 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116999922857476160) (lf 57349) (lf 57349)) (node (lf 7583686673) (lf 1116992774689718326) (lf 7583686673) (lf 7583686673)) (node (lf 12987084341976450662432) (lf 105015977410616) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3285391) (lf 1044942872669356088) (lf 3285391) (lf 3285391))) (node (node (lf 11610988683) (lf 8265006115321614434320) (lf 11610988683) (lf 11610988683)) (node (lf 68723570860061) (lf 9150449851752004452406) (lf 68723570860061) (lf 68723570860061)) (node (lf 136905372803301) (lf 1044946177043005514) (lf 136905372803301) (lf 136905372803301)) (node (lf 3506497) (lf 1098999263142969436) (lf 3506497) (lf 3506497))) (node (node (lf 188431) (lf 1116998268757737496) (lf 188431) (lf 188431)) (node (lf 14698504331) (lf 105012487553032) (lf 14698504331) (lf 14698504331)) (node (lf 1675407238955417700) (lf 945832893064970252) (lf 1675407238955417700) (lf 1675407238955417700)) (lf 3482023)) (node (node (lf 57727112241189) (lf 1008923970718318620) (lf 57727112241189) (lf 57727112241189)) (node (lf 47834326425623) (lf 108858027065380) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727732084829) (lf 1044938474622779428) (lf 68727732084829) (lf 68727732084829)) (lf 123158389325852))) (node (node (node (lf 4630585349) (lf 1135020368882270286) (lf 4630585349) (lf 4630585349)) (node (lf 1548467) (lf 13825835086) (lf 1548467) (lf 1548467)) (node (lf 1876131) (lf 7248535608) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 115455969345592) (lf 3391773) (lf 3391773))) (node (node (lf 1187857) (lf 123151744991256) (lf 1187857) (lf 1187857)) (node (lf 516151) (lf 9298276008120105762874) (lf 516151) (lf 516151)) (node (lf 16846250187) (lf 1099000918718709842) (lf 16846250187) (lf 16846250187)) (lf 3195211)) (node (node (lf 8191210140627507527822) (lf 1135030259721961496) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12322920488879339945998) (lf 1004423672310235144) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121147479) (lf 1044912086343680012) (lf 8121147479) (lf 8121147479)) (lf 3391869)) (node (node (lf 128104447402121) (lf 95668786282536) (lf 128104447402121) (lf 128104447402121)) (node (lf 66526963769369) (lf 12818677796) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445872513900345000124) (lf 990902974870536228) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 1080971124227833896))) (node (node (node (lf 13356032135) (lf 1135039060579942512) (lf 13356032135) (lf 13356032135)) (node (lf 1107989974220062870) (lf 1135030262943416416) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7852630117) (lf 1004421477313478724) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 990899677409542212) (lf 3326245) (lf 3326245))) (node (node (lf 5838675991) (lf 102266124582936) (lf 5838675991) (lf 5838675991)) (node (lf 581699) (lf 117661569302606) (lf 581699) (lf 581699)) (node (lf 16175194319) (lf 1099000919389798492) (lf 16175194319) (lf 16175194319)) (lf 3211609)) (node (node (lf 303139) (lf 105564659515420) (lf 303139) (lf 303139)) (node (lf 50033618214931) (lf 882782499154460684) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528306077753) (lf 8117540246923703418892) (lf 66528306077753) (lf 66528306077753)) (lf 864780748316999696)) (node (node (lf 129204361715851) (lf 8855301938875533361192) (lf 129204361715851) (lf 129204361715851)) (node (lf 9224371956933029609626) (lf 909818390569893926) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 134148204101668) (lf 2023663) (lf 2023663)) (lf 136352529481848))) (node (node (node (lf 5033517067) (lf 783720902826508304) (lf 5033517067) (lf 5033517067)) (node (lf 67624059232299) (lf 123156980039726) (lf 67624059232299) (lf 67624059232299)) (node (lf 15638257863) (lf 1004418178912763974) (lf 15638257863) (lf 15638257863)) (node (lf 3359031) (lf 945866979670638666) (lf 3359031) (lf 3359031))) (node (node (lf 6107144219) (lf 837769590141796376) (lf 6107144219) (lf 6107144219)) (node (lf 12027664488512300269574) (lf 138555109113976) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7852679251) (lf 8560036922513145774088) (lf 7852679251) (lf 7852679251)) (lf 3162467)) (node (node (lf 88859811120682653817520134) (lf 864793387331960860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16443400389) (lf 1098955282677751820) (lf 16443400389) (lf 16443400389)) (node (lf 2056315) (lf 1044928579017981988) (lf 2056315) (lf 2056315)) (lf 117660831105048)) (node (node (lf 3154468879) (lf 837765199745728558) (lf 3154468879) (lf 3154468879)) (node (lf 16980386013) (lf 1004410480452206634) (lf 16980386013) (lf 16980386013)) (node (lf 8657838145) (lf 1044928579018096682) (lf 8657838145) (lf 8657838145)) (lf 927848737836482614)))) (node (node (node (node (lf 548869) (lf 15033720928) (lf 548869) (lf 548869)) (node (lf 7583834129) (lf 1008908582655885370) (lf 7583834129) (lf 7583834129)) (node (lf 843877) (lf 108864469516344) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 972886377069330488) (lf 3293449) (lf 3293449))) (node (node (lf 3154255887) (lf 131951059927056) (lf 3154255887) (lf 3154255887)) (node (lf 106115557187757) (lf 136351656640566) (lf 106115557187757) (lf 106115557187757)) (node (lf 1117024664621465828) (lf 1098989367538040895) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3195205)) (node (node (lf 1319055) (lf 16107044888) (lf 1319055) (lf 1319055)) (node (lf 1810635) (lf 105012487716872) (lf 1810635) (lf 1810635)) (node (lf 16980549875) (lf 76973061996556) (lf 16980549875) (lf 16980549875)) (lf 3277173)) (node (node (lf 57728185999399) (lf 783720904437121064) (lf 57728185999399) (lf 57728185999399)) (node (lf 119311441649815) (lf 115461539381284) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329235005) (lf 990899676335603748) (lf 68727329235005) (lf 68727329235005)) (lf 94569275613224))) (node (node (node (lf 1105927) (lf 1080981571400237142) (lf 1105927) (lf 1105927)) (node (lf 16376103090) (lf 16107536496) (lf 16376103090) (lf 16376103090)) (node (lf 1892515) (lf 1004410481660166204) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 118754504278072) (lf 3359007) (lf 3359007))) (node (node (lf 2214731789) (lf 94569274605592) (lf 2214731789) (lf 2214731789)) (node (lf 1564855) (lf 123158187999296) (lf 1564855) (lf 1564855)) (node (lf 13429788193594314408036) (lf 1044957723592818776) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342667)) (node (node (lf 4362346525) (lf 783718697226534940) (lf 4362346525) (lf 4362346525)) (node (lf 8781650092016033906830) (lf 74774039224328) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986667575) (lf 8560172032700990390284) (lf 7986667575) (lf 7986667575)) (lf 3359103)) (node (node (lf 127554691580040) (lf 100066832859176) (lf 127554691580040) (lf 127554691580040)) (node (lf 16711885015) (lf 134148203995172) (lf 16711885015) (lf 16711885015)) (node (lf 1056863) (lf 972892974139195428) (lf 1056863) (lf 1056863)) (lf 107214062059566))) (node (node (node (lf 79790579942186610048679940) (lf 1008885487810838544) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 66524816023607) (lf 6863008546213539004462) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852564517) (lf 1044942878508122180) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 7969903275824812474438) (lf 3309863) (lf 3309863))) (node (node (lf 14429905047) (lf 117659287601176) (lf 14429905047) (lf 14429905047)) (node (lf 1630403) (lf 119861129461846) (lf 1630403) (lf 1630403)) (node (lf 16040714415) (lf 1099005865245966440) (lf 16040714415) (lf 16040714415)) (lf 3178845)) (node (node (lf 1368227) (lf 131952938975260) (lf 1368227) (lf 1368227)) (node (lf 12470512453668770955282) (lf 909804096918732812) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445145505848) (lf 9003001976861882023948) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1080971122617221136)) (node (node (lf 8633859947400709554314) (lf 123156577386536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53332555816989) (lf 972882534013272102) (lf 53332555816989) (lf 53332555816989)) (node (lf 1958079) (lf 990883183661088806) (lf 1958079) (lf 1958079)) (lf 878307492130979886))) (node (node (node (lf 13624254603) (lf 11543904272) (lf 13624254603) (lf 13624254603)) (node (lf 94905178124558541550600218) (lf 8265105211006091182126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577781959) (lf 1044943978019749958) (lf 16577781959) (lf 16577781959)) (node (lf 3211577) (lf 9002983996548232970314) (lf 3211577) (lf 3211577))) (node (node (lf 14698373275) (lf 1135007169977434136) (lf 14698373275) (lf 14698373275)) (node (lf 1035945575865442498) (lf 8265123247394833252438) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16846332147) (lf 990866690986672136) (lf 16846332147) (lf 16846332147)) (lf 3309923)) (node (node (lf 100616656707719) (lf 12885426204) (lf 100616656707719) (lf 100616656707719)) (node (lf 1810649) (lf 105014769303588) (lf 1810649) (lf 1810649)) (node (lf 8255135803) (lf 108856349229092) (lf 8255135803) (lf 8255135803)) (lf 136350381572120)) (node (node (lf 96218744414351) (lf 1008901985586118702) (lf 96218744414351) (lf 96218744414351)) (node (lf 778327) (lf 1044940128319766570) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 846774590507515954) (lf 17249050817) (lf 17249050817)) (lf 1116999922186387510)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644333688) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1369155863667081232) (lf 12886310976) (lf 1369155863667081232) (lf 1369155863667081232)) (node (lf 942183) (lf 115461539381304) (lf 942183) (lf 942183)) (node (lf 3260685) (lf 945866977925742648) (lf 3260685) (lf 3260685))) (node (node (lf 9731956871) (lf 11542954008) (lf 9731956871) (lf 9731956871)) (node (lf 139100906021037) (lf 8855301948771138011194) (lf 139100906021037) (lf 139100906021037)) (node (lf 1117024664621449384) (lf 1004421478253002834) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3342661)) (node (node (lf 1269903) (lf 1008923970718318616) (lf 1269903) (lf 1269903)) (node (lf 1613965) (lf 1004410478170505224) (lf 1613965) (lf 1613965)) (node (lf 16712114405) (lf 765688906225369100) (lf 16712114405) (lf 16712114405)) (lf 3375481)) (node (node (lf 7046766629) (lf 11544100904) (lf 7046766629) (lf 7046766629)) (node (lf 8191327264458147414166) (lf 118753631862820) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067245789) (lf 909835981346619428) (lf 139105067245789) (lf 139105067245789)) (lf 878304193193394216))) (node (node (node (lf 9597689991) (lf 1008926176385433690) (lf 9597689991) (lf 9597689991)) (node (lf 31339772698647) (lf 1117005968829251662) (lf 31339772698647) (lf 31339772698647)) (node (lf 1990851) (lf 891820484734795844) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 127550597431352) (lf 3490079) (lf 3490079))) (node (node (lf 9731940489) (lf 864783491727163416) (lf 9731940489) (lf 9731940489)) (node (lf 4362543137) (lf 8265069192104676802624) (lf 4362543137) (lf 4362543137)) (node (lf 1639378441600868452) (lf 122610042896472) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3162451)) (node (node (lf 6509830169) (lf 963862685005709340) (lf 6509830169) (lf 6509830169)) (node (lf 16174932113) (lf 76972189581324) (lf 16174932113) (lf 16174932113)) (node (lf 16712130743) (lf 9002902897670079692812) (lf 16712130743) (lf 16712130743)) (lf 3506559)) (node (node (lf 10994736881380117200906) (lf 9297978760649094119464) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 67626072694859) (lf 1004400584578973734) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105591) (lf 990910671452045348) (lf 2105591) (lf 2105591)) (lf 107215270019136))) (node (node (node (lf 9664798854) (lf 9663905808) (lf 9664798854) (lf 9664798854)) (node (lf 35737953443865) (lf 9297978763947629002798) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443547845) (lf 107759388057668) (lf 16443547845) (lf 16443547845)) (node (lf 3309867) (lf 945864780647383110) (lf 3309867) (lf 3309867))) (node (node (lf 48932092846089) (lf 136350985551896) (lf 48932092846089) (lf 48932092846089)) (node (lf 178127595151426) (lf 123159932829786) (lf 178127595151426) (lf 178127595151426)) (node (lf 7584211049) (lf 630578718380752904) (lf 7584211049) (lf 7584211049)) (lf 3318163)) (node (node (lf 1315106069458231330) (lf 864786790262095900) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 16309248211) (lf 1004421473555382284) (lf 16309248211) (lf 16309248211)) (node (lf 136905641238745) (lf 972868784883023908) (lf 136905641238745) (lf 136905641238745)) (lf 13087637528)) (node (node (lf 103365704237196) (lf 8265105207707556298792) (lf 103365704237196) (lf 103365704237196)) (node (lf 15101305051) (lf 105014501408806) (lf 15101305051) (lf 15101305051)) (node (lf 8658067569) (lf 8117414160427787976742) (lf 8658067569) (lf 8658067569)) (lf 963877534318641198))) (node (node (node (lf 13624500363) (lf 1116987275252531216) (lf 13624500363) (lf 13624500363)) (node (lf 138001394393259) (lf 9298276001523035996206) (lf 138001394393259) (lf 138001394393259)) (node (lf 66528037642281) (lf 1099000917913403462) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440955) (lf 990907373990936658) (lf 3440955) (lf 3440955))) (node (node (lf 51131384569869) (lf 1008908577555300376) (lf 51131384569869) (lf 51131384569869)) (node (lf 8486466157489704943750) (lf 9298167937122211463254) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16309182643) (lf 7969876220142187741192) (lf 16309182643) (lf 16309182643)) (lf 3309929)) (node (node (lf 8486322024707362447522) (lf 1080969471201902620) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 16443482309) (lf 12818251812) (lf 16443482309) (lf 16443482309)) (node (lf 16980598971) (lf 120952453529636) (lf 16980598971) (lf 16980598971)) (lf 13087637532)) (node (node (lf 1071961176664260750) (lf 837769597792239670) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1827031) (lf 882803389875388466) (lf 1827031) (lf 1827031)) (node (lf 17248952545) (lf 909830483788398648) (lf 17248952545) (lf 17248952545)) (lf 981891933633462330)))) (node (node (node (node (lf 1597579) (lf 981897981551394894) (lf 1597579) (lf 1597579)) (node (lf 12550856883) (lf 1008911881190768704) (lf 12550856883) (lf 12550856883)) (node (lf 1892581) (lf 122610311200824) (lf 1892581) (lf 1892581)) (node (lf 3375385) (lf 111057922768952) (lf 3375385) (lf 3375385))) (node (node (lf 11745222791) (lf 105557411463192) (lf 11745222791) (lf 11745222791)) (node (lf 16980091053) (lf 136351925076026) (lf 16980091053) (lf 16980091053)) (node (lf 8255266859) (lf 1044957723190165586) (lf 8255266859) (lf 8255266859)) (lf 3260743)) (node (node (lf 1564823) (lf 1117012562409111576) (lf 1564823) (lf 1564823)) (node (lf 1695823) (lf 972882532000006152) (lf 1695823) (lf 1695823)) (node (lf 2072821) (lf 909804095509299212) (lf 2072821) (lf 2072821)) (lf 3539321)) (node (node (lf 3825541129) (lf 1116987276863143976) (lf 3825541129) (lf 3825541129)) (node (lf 1777753) (lf 122610311200804) (lf 1777753) (lf 1777753)) (node (lf 141304224719037) (lf 108858899480612) (lf 141304224719037) (lf 141304224719037)) (lf 13087604776))) (node (node (node (lf 11208351879) (lf 1117015863829921888) (lf 11208351879) (lf 11208351879)) (node (lf 100617327796375) (lf 1117012565899018330) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315726437) (lf 1004413780731969604) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 7969903274725300846660) (lf 3195173) (lf 3195173))) (node (node (lf 5570453523) (lf 1116985074618007576) (lf 5570453523) (lf 5570453523)) (node (lf 1153027620231151776) (lf 8855446067257749012544) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7449960527) (lf 1044957723861254236) (lf 7449960527) (lf 7449960527)) (lf 3293523)) (node (node (lf 87046201075363972785569808) (lf 1116985074618007580) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 16175079569) (lf 801717705861644300) (lf 16175079569) (lf 16175079569)) (node (lf 16577781943) (lf 9002920912068589207564) (lf 16577781943) (lf 16577781943)) (lf 756694357259911184)) (node (node (lf 102815948431499) (lf 9150422822457658785832) (lf 102815948431499) (lf 102815948431499)) (node (lf 120410684874907) (lf 882810541465698342) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 1044956066809085988) (lf 2056439) (lf 2056439)) (lf 123156846370912))) (node (node (node (lf 1138699) (lf 92368640737296) (lf 1138699) (lf 1138699)) (node (lf 11511056563710617518104) (lf 105564793733166) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 7047274535) (lf 1099000917779185732) (lf 7047274535) (lf 7047274535)) (node (lf 3244337) (lf 9003002008747719229510) (lf 3244337) (lf 3244337))) (node (node (lf 84628054252200188107210760) (lf 963865983540641816) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1459221259480481796) (lf 136354475212896) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 17248952553) (lf 972852292208590856) (lf 17248952553) (lf 17248952553)) (lf 3473761)) (node (node (lf 1368103) (lf 837769590141796380) (lf 1368103) (lf 1368103)) (node (lf 14564352197) (lf 1044912086343999500) (lf 14564352197) (lf 14564352197)) (node (lf 1153058410315284696) (lf 1098969576328445988) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 1335320)) (node (node (lf 103365704237196) (lf 9150593959243499175976) (lf 103365704237196) (lf 103365704237196)) (node (lf 16980353243) (lf 1099000915765919782) (lf 16980353243) (lf 16980353243)) (node (lf 8658034785) (lf 8560262118987189125158) (lf 8658034785) (lf 8658034785)) (lf 1135014320159031342))) (node (node (node (lf 1206980094170578948) (lf 100065222246416) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9224227823600260169882) (lf 9150422830154240180278) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196222757368004648) (lf 972888576562495562) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3350935) (lf 990910672525819992) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280076) (lf 12885426200) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12175328513094792527882) (lf 9298240000213807661152) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13724936103172250681444) (lf 76969572335628) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3260781)) (node (node (lf 1384489) (lf 15033171996) (lf 1384489) (lf 1384489)) (node (lf 1098999269854691524) (lf 107764957872164) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16846250171) (lf 882808885621522468) (lf 16846250171) (lf 16846250171)) (lf 1597468)) (node (node (lf 3154452497) (lf 963870387358842934) (lf 3154452497) (lf 3154452497)) (node (lf 12987084341976450695256) (lf 972882534818578482) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3162371) (lf 891820483057057848) (lf 3162371) (lf 3162371)) (lf 1135014320964337722))))) (node (node (node (node (node (lf 90117) (lf 13826023502) (lf 90117) (lf 90117)) (node (lf 4362412049) (lf 1135007173199233078) (lf 4362412049) (lf 4362412049)) (node (lf 15101305049) (lf 107764957872184) (lf 15101305049) (lf 15101305049)) (node (lf 3318163) (lf 107759387836472) (lf 3318163) (lf 3318163))) (node (node (lf 11611021453) (lf 113259361976336) (lf 11611021453) (lf 11611021453)) (node (lf 68723839311901) (lf 9298023804341949300790) (lf 68723839311901) (lf 68723839311901)) (node (lf 132506789388457) (lf 1044957722653294666) (lf 132506789388457) (lf 132506789388457)) (node (lf 3522881) (lf 1099005860212736104) (lf 3522881) (lf 3522881))) (node (node (lf 86441664369572614215221262) (lf 1135012667535654936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15772246155) (lf 74773166325768) (lf 15772246155) (lf 15772246155)) (node (lf 1675407239156768868) (lf 972854491231846412) (lf 1675407239156768868) (lf 1675407239156768868)) (lf 3178869)) (node (node (lf 3825541159) (lf 1135024762163740700) (lf 3825541159) (lf 3825541159)) (node (lf 103367511432038939215151126) (lf 122608834625572) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926889558109) (lf 103361341259812) (lf 70926889558109) (lf 70926889558109)) (lf 131954482479132))) (node (node (node (lf 2483134469) (lf 981902379597906006) (lf 2483134469) (lf 2483134469)) (node (lf 16443220147) (lf 14362706006) (lf 16443220147) (lf 16443220147)) (node (lf 1925351) (lf 134153237332024) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 1098993765584617528) (lf 3440925) (lf 3440925))) (node (node (lf 1140973581) (lf 131948911755288) (lf 1140973581) (lf 1140973581)) (node (lf 516143) (lf 113262583201856) (lf 516143) (lf 516143)) (node (lf 16846250155) (lf 990910678095855704) (lf 16846250155) (lf 16846250155)) (lf 3244363)) (node (node (lf 1318945) (lf 1117024657037197336) (lf 1318945) (lf 1318945)) (node (lf 12322920488879339913230) (lf 1044940126038065160) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121147447) (lf 76973062160396) (lf 8121147447) (lf 8121147447)) (lf 3416479)) (node (node (lf 11342758024) (lf 9297942731852075089960) (lf 11342758024) (lf 11342758024)) (node (lf 1549304248956297302) (lf 7248535588) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 1153060609606779068) (lf 1044946171204288548) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 1134999476013858856))) (node (node (node (lf 7305658333200028598407) (lf 94567663861776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653868811560468630) (lf 1117024660526923888) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315693637) (lf 990899682979577924) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 1044942872938086468) (lf 3162407) (lf 3162407))) (node (node (lf 5838921751) (lf 105564659515416) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 119860592590926) (lf 614467) (lf 614467)) (node (lf 16175194287) (lf 127556167499880) (lf 16175194287) (lf 16175194287)) (lf 3277145)) (node (node (lf 319523) (lf 1409052) (lf 319523) (lf 319523)) (node (lf 12470512453668972421186) (lf 1004410478438940684) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528305946681) (lf 972854492574449676) (lf 66528305946681) (lf 66528305946681)) (lf 13087408144)) (node (node (lf 129205167022219) (lf 9150449844055423057960) (lf 129205167022219) (lf 129205167022219)) (node (lf 9224371956382669815962) (lf 1004413778718703654) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023647) (lf 882796790993584166) (lf 2023647) (lf 2023647)) (lf 138551552737404))) (node (node (node (lf 9597722763) (lf 819749699845537808) (lf 9597722763) (lf 9597722763)) (node (lf 94902964506261946789871642) (lf 131953073193006) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 15638257831) (lf 972886377539240006) (lf 15638257831) (lf 15638257831)) (node (lf 3424567) (lf 9002956974950468698186) (lf 3424567) (lf 3424567))) (node (node (lf 6107389979) (lf 864791188308672536) (lf 6107389979) (lf 6107389979)) (node (lf 12027736546106338197510) (lf 8265105228598277226574) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7852679219) (lf 846751500763332616) (lf 7852679219) (lf 7852679219)) (lf 3195235)) (node (node (lf 100617059377319) (lf 12482723868) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728709) (lf 105014500835364) (lf 1728709) (lf 1728709)) (node (lf 8389615707) (lf 972875381952888868) (lf 8389615707) (lf 8389615707)) (lf 123156241842200)) (node (node (lf 3154436111) (lf 864786797510000686) (lf 3154436111) (lf 3154436111)) (node (lf 2072797) (lf 891817740988891178) (lf 2072797) (lf 2072797)) (node (lf 17249050873) (lf 93465736577066) (lf 17249050873) (lf 17249050873)) (lf 981891933365026870)))) (node (node (node (node (lf 90119) (lf 15033983072) (lf 90119) (lf 90119)) (node (lf 1369129474180055056) (lf 1080966176693944378) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 876645) (lf 108858027065400) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 990900775847247928) (lf 3326217) (lf 3326217))) (node (node (lf 5301739535) (lf 136349106503696) (lf 5301739535) (lf 5301739535)) (node (lf 139101174472891) (lf 138550679928886) (lf 139101174472891) (lf 139101174472891)) (node (lf 1080992019110461608) (lf 1098989367538212938) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3227973)) (node (node (lf 1564833) (lf 16643981336) (lf 1564833) (lf 1564833)) (node (lf 1663117) (lf 74773166489608) (lf 1663117) (lf 1663117)) (node (lf 2007283) (lf 1098955282677268492) (lf 2007283) (lf 2007283)) (lf 3309941)) (node (node (lf 57727112241161) (lf 819749701456150568) (lf 57727112241161) (lf 57727112241161)) (node (lf 118211661586583) (lf 115455096930340) (lf 118211661586583) (lf 118211661586583)) (node (lf 68726792364093) (lf 1044942872669356068) (lf 68726792364093) (lf 68726792364093)) (lf 107213927809064))) (node (node (node (lf 2617319431) (lf 1117010366271782998) (lf 2617319431) (lf 2617319431)) (node (lf 1499191) (lf 16644407416) (lf 1499191) (lf 1499191)) (node (lf 1990891) (lf 972882535489667132) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 1098997064119550008) (lf 3408159) (lf 3408159))) (node (node (lf 2214731785) (lf 783718697226534936) (lf 2214731785) (lf 2214731785)) (node (lf 1564847) (lf 131954281152576) (lf 1564847) (lf 1564847)) (node (lf 1639371844329750628) (lf 118754504278079) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3359055)) (node (node (lf 6509830173) (lf 819747494782369820) (lf 6509830173) (lf 6509830173)) (node (lf 1843407) (lf 1098983321566609416) (lf 1843407) (lf 1843407)) (node (lf 16712130803) (lf 882782500026875916) (lf 16712130803) (lf 16712130803)) (lf 3383707)) (node (node (lf 15570641032) (lf 8264961092519480180776) (lf 15570641032) (lf 15570641032)) (node (lf 16711950553) (lf 134155384815652) (lf 16711950553) (lf 16711950553)) (node (lf 1007711) (lf 990907372917112868) (lf 1007711) (lf 1007711)) (lf 107214598930486))) (node (node (node (lf 9740061023700435124228) (lf 756683904920027152) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 31339772715033) (lf 100067235512366) (lf 31339772715033) (lf 31339772715033)) (node (lf 6778560549) (lf 1044942872669577284) (lf 6778560549) (lf 6778560549)) (node (lf 3326247) (lf 9002920943954426413126) (lf 3326247) (lf 3326247))) (node (node (lf 117659959222406) (lf 119858310889496) (lf 117659959222406) (lf 117659959222406)) (node (lf 1663171) (lf 123159664394326) (lf 1663171) (lf 1663171)) (node (lf 8855513644349823500462) (lf 1099005860212703327) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244381)) (node (node (lf 1400995) (lf 136350985551900) (lf 1400995) (lf 1400995)) (node (lf 102158438020456222074355730) (lf 945832893937762316) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 136905775554793) (lf 1098955282677858316) (lf 136905775554793) (lf 136905775554793)) (lf 1116999919636250640)) (node (node (lf 8633913990596238000266) (lf 131952670539816) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 68725718605853) (lf 1004421475300212774) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445859000902036996286) (lf 1044926379994841126) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 11678277678))) (node (node (node (lf 11476787339) (lf 927836090902626320) (lf 11476787339) (lf 11476787339)) (node (lf 103916399648939) (lf 9150548926545760272430) (lf 103916399648939) (lf 103916399648939)) (node (lf 16577781927) (lf 1044943972181205062) (lf 16577781927) (lf 16577781927)) (node (lf 3277113) (lf 9003002010946742485066) (lf 3277113) (lf 3277113))) (node (node (lf 119859250946186) (lf 864793387331960856) (lf 119859250946186) (lf 119859250946186)) (node (lf 963883583311200390) (lf 9150566962934502342742) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577880243) (lf 1044909887320424456) (lf 16577880243) (lf 16577880243)) (lf 3342691)) (node (node (lf 127005875314855) (lf 927847081589604380) (lf 127005875314855) (lf 127005875314855)) (node (lf 16443449541) (lf 122606955348004) (lf 16443449541) (lf 16443449541)) (node (lf 16980599027) (lf 111055640920100) (lf 16980599027) (lf 16980599027)) (lf 136352529055768)) (node (node (lf 131403384971431) (lf 1080959579624177710) (lf 131403384971431) (lf 131403384971431)) (node (lf 778319) (lf 1098983323848310826) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 945853783786061874) (lf 17249018097) (lf 17249018097)) (lf 1135014320695902262)))) (node (node (node (node (lf 1138823) (lf 16644595832) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 927847087897952320) (lf 1466419) (lf 1466419)) (node (lf 942187) (lf 122609640030264) (lf 942187) (lf 942187)) (node (lf 3293453) (lf 972888576092618808) (lf 3293453) (lf 3293453))) (node (node (lf 11745239183) (lf 95660598853656) (lf 11745239183) (lf 11745239183)) (node (lf 12953559213) (lf 9150449853951027707962) (lf 12953559213) (lf 12953559213)) (node (lf 1925227) (lf 990907373118521426) (lf 1925227) (lf 1925227)) (lf 3162439)) (node (node (lf 1564827) (lf 1080981565829988376) (lf 1564827) (lf 1564827)) (node (lf 1810573) (lf 891817738707189768) (lf 1810573) (lf 1810573)) (node (lf 16712114405) (lf 846753699786588172) (lf 16712114405) (lf 16712114405)) (lf 3424633)) (node (node (lf 31338833158153) (lf 963864889532268584) (lf 31338833158153) (lf 31338833158153)) (node (lf 9076798002144061571222) (lf 122610042732580) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067245757) (lf 945864778902454308) (lf 139105067245757) (lf 139105067245757)) (lf 864783498371137576))) (node (node (node (lf 10134560903) (lf 1117012567442522202) (lf 10134560903) (lf 10134560903)) (node (lf 65424767508519) (lf 1008923975818674262) (lf 65424767508519) (lf 65424767508519)) (node (lf 1990819) (lf 1004411581708681284) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 134148204101688) (lf 3522847) (lf 3522847))) (node (node (lf 10805715081) (lf 11274616856) (lf 10805715081) (lf 10805715081)) (node (lf 96718788228421268288241696) (lf 8265105220901695832128) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1957999) (lf 1098997069152944216) (lf 1957999) (lf 1957999)) (lf 3195219)) (node (node (lf 4362346513) (lf 981877083783626780) (lf 4362346513) (lf 4362346513)) (node (lf 1974497) (lf 860278797688422412) (lf 1974497) (lf 1974497)) (node (lf 16577880279) (lf 7748542315054057996300) (lf 16577880279) (lf 16577880279)) (lf 1597475)) (node (node (lf 102816082665643) (lf 7084387486198430908456) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033349713947) (lf 105014500982822) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105583) (lf 1044953867785797668) (lf 2105583) (lf 2105583)) (lf 1409187))) (node (node (node (lf 92368641532038) (lf 774711504548462608) (lf 92368641532038) (lf 92368641532038)) (node (lf 66524816023593) (lf 7084387489496965791790) (lf 66524816023593) (lf 66524816023593)) (node (lf 134155989721284) (lf 122608700719172) (lf 134155989721284) (lf 134155989721284)) (node (lf 3326251) (lf 9002956972751445442630) (lf 3326251) (lf 3326251))) (node (node (lf 10330428900450345598984) (lf 138550008840216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 178125514752004) (lf 136354072559706) (lf 178125514752004) (lf 178125514752004)) (node (lf 7584194665) (lf 7231754255613330292744) (lf 7584194665) (lf 7584194665)) (lf 3375457)) (node (node (lf 10773348921001831055364) (lf 11677319196) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 133605361377491) (lf 990868890211549196) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956185305) (lf 990883183660941348) (lf 141303956185305) (lf 141303956185305)) (lf 107214597963800)) (node (node (lf 12617883818) (lf 9298122875837170237480) (lf 12617883818) (lf 12617883818)) (node (lf 15101305051) (lf 91266713640998) (lf 15101305051) (lf 15101305051)) (node (lf 8658067553) (lf 7969876236634862157862) (lf 8658067553) (lf 8658067553)) (lf 1008913530592428078))) (node (node (node (lf 7453250302387237781643) (lf 1135001673762045968) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 138001260109995) (lf 7084387493895012302902) (lf 138001260109995) (lf 138001260109995)) (node (lf 13282196226605860044900) (lf 945866978798223434) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506491) (lf 9003002015344788996178) (lf 3506491) (lf 3506491))) (node (node (lf 10478020867438799962124) (lf 1080966172666970136) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1663051) (lf 9150666042126304673878) (lf 1663051) (lf 1663051)) (node (lf 9224480056519836713138) (lf 8117540244724680163336) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3178861)) (node (node (lf 8486285992611741450374) (lf 1135012667535654940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1810629) (lf 6375800868) (lf 1810629) (lf 1810629)) (node (lf 16846315739) (lf 127550328602660) (lf 16846315739) (lf 16846315739)) (lf 107214061027356)) (node (node (lf 1071961176664227982) (lf 864791195556511798) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1827023) (lf 1004410480989077554) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 945859281344233528) (lf 17248952513) (lf 17248952513)) (lf 1008913531397734458)))) (node (node (node (node (lf 106663500660870) (lf 1008919579315667022) (lf 106663500660870) (lf 106663500660870)) (node (lf 16308953267) (lf 1080969475228827712) (lf 16308953267) (lf 16308953267)) (node (lf 1925349) (lf 127556167467064) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 1098989367538040888) (lf 3424537) (lf 3424537))) (node (node (lf 13892706439) (lf 229400) (lf 13892706439) (lf 13892706439)) (node (lf 1135012671898730668) (lf 138550948364346) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7181262891) (lf 115455969345599) (lf 7181262891) (lf 7181262891)) (lf 3293511)) (node (node (lf 1826967) (lf 1135026961187029016) (lf 1826967) (lf 1826967)) (node (lf 61028197556295) (lf 1004421473286946824) (lf 61028197556295) (lf 61028197556295)) (node (lf 2007269) (lf 945832893065134092) (lf 2007269) (lf 2007269)) (lf 3187075)) (node (node (lf 7046897705) (lf 1135001675372658728) (lf 7046897705) (lf 7046897705)) (node (lf 66526963769431) (lf 127556167467044) (lf 66526963769431) (lf 66526963769431)) (node (lf 141304224522429) (lf 1098987168514752548) (lf 141304224522429) (lf 141304224522429)) (lf 927848736896958504))) (node (node (node (lf 13355835527) (lf 1135030264486920288) (lf 13355835527) (lf 13355835527)) (node (lf 855784546461073558) (lf 1135026964408533082) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7852597349) (lf 945863680263340100) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 7969939303522319876164) (lf 3227941) (lf 3227941))) (node (node (lf 10109185075051814371347) (lf 1134999473395925016) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 140750441922720) (lf 9150593972437638709312) (lf 140750441922720) (lf 140750441922720)) (node (lf 7449731119) (lf 120953527591004) (lf 7449731119) (lf 7449731119)) (lf 3359063)) (node (node (lf 12953329809) (lf 1134999473395925020) (lf 12953329809) (lf 12953329809)) (node (lf 131956429406352) (lf 105012756152332) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577650871) (lf 8117513225325939146764) (lf 16577650871) (lf 16577650871)) (lf 94568939913232)) (node (node (lf 129205167038635) (lf 9297996775047603634216) (lf 129205167038635) (lf 129205167038635)) (node (lf 9224371956933029675210) (lf 882796792805621798) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 120953527566372) (lf 2056431) (lf 2056431)) (lf 123158389948512))) (node (node (node (lf 1812045835) (lf 8264898028930557345808) (lf 1812045835) (lf 1812045835)) (node (lf 11511308769138242404392) (lf 8265006131814288850990) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6912794663) (lf 909835989198389318) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 1098987168515063878) (lf 3162419) (lf 3162419))) (node (node (lf 10330573028833030774792) (lf 1008901980485435416) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1876165) (lf 138553498501216) (lf 1876165) (lf 1876165)) (node (lf 140753663541480) (lf 1044909887320260616) (lf 140753663541480) (lf 140753663541480)) (lf 3490145)) (node (node (lf 30239724216359) (lf 864791188308672540) (lf 30239724216359) (lf 30239724216359)) (node (lf 16443449555) (lf 105012756578316) (lf 16443449555) (lf 16443449555)) (node (lf 1121531563521933528) (lf 93462246801444) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 1597464)) (node (node (lf 12617883788) (lf 9298167911833444024360) (lf 12617883788) (lf 12617883788)) (node (lf 16980353243) (lf 105014769418282) (lf 16980353243) (lf 16980353243)) (node (lf 8658034753) (lf 9003001991155533185062) (lf 8658034753) (lf 8658034753)) (lf 878304194132918326))) (node (node (node (lf 1206980094371930116) (lf 9150404794865009737744) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1548349) (lf 9297996782744185028662) (lf 1548349) (lf 1548349)) (node (lf 136905372803303) (lf 1004421477716131914) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375425) (lf 9003002018643323879512) (lf 3375425) (lf 3375425))) (node (node (lf 778273) (lf 963875879145439256) (lf 778273) (lf 778273)) (node (lf 12175328519691862294538) (lf 9298276037806919712880) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13724936103172250681444) (lf 846753699786424332) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3309933)) (node (node (lf 2751782949) (lf 16107044892) (lf 2751782949) (lf 2751782949)) (node (lf 1761367) (lf 107758515421220) (lf 1761367) (lf 1761367)) (node (lf 16846119099) (lf 909830483788398628) (lf 16846119099) (lf 16846119099)) (lf 113262784528412)) (node (node (lf 7583686697) (lf 981884785868357686) (lf 7583686697) (lf 7583686697)) (node (lf 12986944728738600517664) (lf 1004423675128807474) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3187075) (lf 909834881834975288) (lf 3187075) (lf 3187075)) (lf 12886237248))))) (node (node (node (node (node (lf 155653) (lf 14362894422) (lf 155653) (lf 155653)) (node (lf 7583834153) (lf 864793394579767354) (lf 7583834153) (lf 7583834153)) (node (lf 15101272225) (lf 107758515421240) (lf 15101272225) (lf 15101272225)) (node (lf 3350935) (lf 1098986069003108408) (lf 3350935) (lf 3350935))) (node (node (lf 94567664820362) (lf 117657408552976) (lf 94567664820362) (lf 94567664820362)) (node (lf 1423205656265465914) (lf 123157516910646) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 136904835899561) (lf 111063493083210) (lf 136904835899561) (lf 136904835899561)) (lf 3547567)) (node (node (lf 1319067) (lf 14362001432) (lf 1319067) (lf 1319067)) (node (lf 8634058124478159274122) (lf 1004393985495842824) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712114419) (lf 990868890009763852) (lf 16712114419) (lf 16712114419)) (lf 3195253)) (node (node (lf 2751782921) (lf 1135030259721961500) (lf 2751782921) (lf 2751782921)) (node (lf 103367511432038939215052822) (lf 111063492804644) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329366109) (lf 1098981670956531748) (lf 68727329366109) (lf 68727329366109)) (lf 136352529055772))) (node (node (node (lf 4630618117) (lf 1008923975214694486) (lf 4630618117) (lf 4630618117)) (node (lf 2007219) (lf 14631141466) (lf 2007219) (lf 2007219)) (node (lf 1990887) (lf 134155384815672) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 990910671452045368) (lf 3490077) (lf 3490077))) (node (node (lf 1140973577) (lf 136347495137304) (lf 1140973577) (lf 1140973577)) (node (lf 1581247) (lf 117660629778496) (lf 1581247) (lf 1581247)) (node (lf 15772246187) (lf 1004423677678944344) (lf 15772246187) (lf 15772246187)) (lf 3260747)) (node (node (lf 2214830105) (lf 1135039055815114776) (lf 2214830105) (lf 2214830105)) (node (lf 13893198023) (lf 1044909887320743944) (lf 13893198023) (lf 13893198023)) (node (lf 7986896983) (lf 1098955282677432332) (lf 7986896983) (lf 7986896983)) (lf 3506557)) (node (node (lf 15570641062) (lf 6863008542915004121128) (lf 15570641062) (lf 15570641062)) (node (lf 1549291054346977304) (lf 14966161444) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1139548161054572732) (lf 111057922768932) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 95669055676462))) (node (node (node (lf 1122313) (lf 864770297587499024) (lf 1122313) (lf 1122313)) (node (lf 35737953558569) (lf 1135039059036438640) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315693605) (lf 990899676537126980) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 9003056050843736145988) (lf 3211559) (lf 3211559))) (node (node (lf 12282159239) (lf 1409048) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 123159127523406) (lf 680003) (lf 680003)) (node (lf 16040943791) (lf 127550597431391) (lf 16040943791) (lf 16040943791)) (lf 3359067)) (node (node (lf 352291) (lf 119858310889500) (lf 352291) (lf 352291)) (node (lf 12470404365078690807826) (lf 1004411577950584844) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66527500640313) (lf 9002983962463372509196) (lf 66527500640313) (lf 66527500640313)) (lf 963877532305375248)) (node (node (lf 6862972516324592599178) (lf 9298023796645367906344) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1810525) (lf 945860936248999974) (lf 1810525) (lf 1810525)) (node (lf 2023615) (lf 909818389160460326) (lf 2023615) (lf 2023615)) (lf 878301994572759086))) (node (node (node (lf 10403029131) (lf 837764098355052560) (lf 10403029131) (lf 10403029131)) (node (lf 94905178124558541550665770) (lf 136351119769646) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16040911047) (lf 1004421477447696454) (lf 16040911047) (lf 16040911047)) (node (lf 3506487) (lf 8117540281008563880010) (lf 3506487) (lf 3506487))) (node (node (lf 12550627467) (lf 12214255640) (lf 12550627467) (lf 12550627467)) (node (lf 12027736550504384708614) (lf 9298122896727891165262) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7718199347) (lf 882780298319167496) (lf 7718199347) (lf 7718199347)) (lf 3228003)) (node (node (lf 96218610196615) (lf 1008908577555300380) (lf 96218610196615) (lf 96218610196615)) (node (lf 2007251) (lf 91265840758820) (lf 2007251) (lf 2007251)) (node (lf 8389615675) (lf 103358120001572) (lf 8389615675) (lf 8389615675)) (lf 123158389325848)) (node (node (lf 7449468967) (lf 11678351406) (lf 7449468967) (lf 7449468967)) (node (lf 794719) (lf 972882534281707562) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 1098971775351849002) (lf 17249050865) (lf 17249050865)) (lf 1008913531129298998)))) (node (node (node (node (lf 155659) (lf 16107462768) (lf 155659) (lf 155659)) (node (lf 1369155863667130408) (lf 1116994973712973882) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 942181) (lf 122608834625592) (lf 942181) (lf 942181)) (node (lf 3178765) (lf 108858899480632) (lf 3178765) (lf 3178765))) (node (node (lf 5301985295) (lf 138548129792016) (lf 5301985295) (lf 5301985295)) (node (lf 12685107373) (lf 105565599039546) (lf 12685107373) (lf 12685107373)) (node (lf 1117020816129425576) (lf 1099000918181838922) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3260741)) (node (node (lf 1826977) (lf 16912449560) (lf 1826977) (lf 1826977)) (node (lf 13624713357) (lf 882810539452432392) (lf 13624713357) (lf 13624713357)) (node (lf 16980582645) (lf 747674507715854348) (lf 16980582645) (lf 16980582645)) (lf 3342709)) (node (node (lf 3825541157) (lf 837764099965665320) (lf 3825541157) (lf 3825541157)) (node (lf 135804116164759) (lf 122609640030244) (lf 135804116164759) (lf 135804116164759)) (node (lf 114852675792889672658288700) (lf 107759387836452) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 783718705078321192))) (node (node (node (lf 4764803079) (lf 1117010368419266646) (lf 4764803079) (lf 4764803079)) (node (lf 31339772796967) (lf 16912842876) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925315) (lf 1098983325056270396) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 120953527566392) (lf 3440927) (lf 3440927))) (node (node (lf 9731956873) (lf 819747494782369816) (lf 9731956873) (lf 9731956873)) (node (lf 1581121) (lf 136352327729216) (lf 1581121) (lf 1581121)) (node (lf 1639378441600868458) (lf 118760074477656) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3457359)) (node (node (lf 2214797329) (lf 864783491727163420) (lf 2214797329) (lf 2214797329)) (node (lf 1974479) (lf 1098953083654496264) (lf 1974479) (lf 1974479)) (node (lf 16712130791) (lf 8117459182130410602508) (lf 16712130791) (lf 16712130791)) (lf 3408255)) (node (node (lf 1400875) (lf 8855256902879259574312) (lf 1400875) (lf 1400875)) (node (lf 136354476007638) (lf 860280998456541222) (lf 136354476007638) (lf 136354476007638)) (node (lf 115457138689183988937637950) (lf 115455969345572) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 107214867365946))) (node (node (node (lf 9740061028098481635332) (lf 94567663894544) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 66524279136297) (lf 8264961095818015064110) (lf 66524279136297) (lf 66524279136297)) (node (lf 16443580645) (lf 1044957722250641476) (lf 16443580645) (lf 16443580645)) (node (lf 3162411) (lf 7969939304621831503942) (lf 3162411) (lf 3162411))) (node (node (lf 48930482233353) (lf 123156845821976) (lf 48930482233353) (lf 48930482233353)) (node (lf 1728707) (lf 136353804124246) (lf 1728707) (lf 1728707)) (node (lf 1974385) (lf 1099005867393450088) (lf 1974385) (lf 1974385)) (lf 3277149)) (node (node (lf 1466531) (lf 138550008840220) (lf 1466531) (lf 1466531)) (node (lf 14698602707) (lf 972882532268441612) (lf 14698602707) (lf 14698602707)) (node (lf 136905775456473) (lf 91263223513124) (lf 136905775456473) (lf 136905775456473)) (lf 13086457880)) (node (node (lf 8633913991695749628042) (lf 136350717116456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 68725987057693) (lf 990896932522786854) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105473) (lf 91266713321510) (lf 2105473) (lf 2105473)) (lf 13087653934))) (node (node (node (lf 11476885643) (lf 1008900884195442704) (lf 11476885643) (lf 11476885643)) (node (lf 138001394393267) (lf 9150593962542034059310) (lf 138001394393267) (lf 138001394393267)) (node (lf 15503777959) (lf 108858899685446) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 1098989367538319434) (lf 3359035) (lf 3359035))) (node (node (lf 51129237069837) (lf 12482723864) (lf 51129237069837) (lf 51129237069837)) (node (lf 1035941177349128326) (lf 9298140915524447191126) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846315731) (lf 74774038904840) (lf 16846315731) (lf 16846315731)) (lf 3178857)) (node (node (lf 100617059360903) (lf 981890277923356700) (lf 100617059360903) (lf 100617059360903)) (node (lf 1777861) (lf 105015306240036) (lf 1777861) (lf 1777861)) (node (lf 16980599019) (lf 115454224302116) (lf 16980599019) (lf 16980599019)) (lf 138551552344088)) (node (node (lf 855780147877691534) (lf 1116988376643207214) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1843423) (lf 105015306289202) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 7969876243231931924530) (lf 17249018081) (lf 17249018081)) (lf 13087752250)))) (node (node (node (node (lf 1335431) (lf 16913031292) (lf 1335431) (lf 1335431)) (node (lf 11289920813158002606098) (lf 963875884916981824) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 876611) (lf 118760074313784) (lf 876611) (lf 876611)) (node (lf 3326221) (lf 990902974870536248) (lf 3326221) (lf 3326221))) (node (node (lf 11745222795) (lf 100059182235672) (lf 11745222795) (lf 11745222795)) (node (lf 16980123837) (lf 123157785346106) (lf 16980123837) (lf 16980123837)) (node (lf 7315742795) (lf 1004423677276291154) (lf 7315742795) (lf 7315742795)) (lf 3211591)) (node (node (lf 1826971) (lf 1117010363385823256) (lf 1826971) (lf 1826971)) (node (lf 14832672909) (lf 1004411577682149384) (lf 14832672909) (lf 14832672909)) (node (lf 2040053) (lf 882782497342423052) (lf 2040053) (lf 2040053)) (lf 3449251)) (node (node (lf 57728185999397) (lf 1008900885806055464) (lf 57728185999397) (lf 57728185999397)) (node (lf 9076798002144061472918) (lf 120959097602084) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067049149) (lf 972886377069330468) (lf 139105067049149) (lf 139105067049149)) (lf 878307491728326696))) (node (node (node (lf 11208302727) (lf 1135026965952036954) (lf 11208302727) (lf 11208302727)) (node (lf 93696104730989123407855638) (lf 1117010366875762774) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8929278100447367282850) (lf 909834889686761540) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277089) (lf 7969876248729490063420) (lf 3277089) (lf 3277089))) (node (node (lf 720655664502898824) (lf 1008898681950502936) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 106115624304800) (lf 9150548936441364922432) (lf 106115624304800) (lf 106115624304800)) (node (lf 7584211023) (lf 1099000919121363032) (lf 7584211023) (lf 7584211023)) (lf 3227987)) (node (node (lf 6509830161) (lf 1008898681950502940) (lf 6509830161) (lf 6509830161)) (node (lf 1843345) (lf 1004393985764278284) (lf 1843345) (lf 1843345)) (node (lf 16577880247) (lf 8117477196528920117260) (lf 16577880247) (lf 16577880247)) (lf 123158389325859)) (node (node (lf 96218878664843) (lf 102265856147496) (lf 96218878664843) (lf 96218878664843)) (node (lf 67626072629275) (lf 122606687027238) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105567) (lf 118754504278052) (lf 2105567) (lf 2105567)) (lf 1597612))) (node (node (node (lf 11275411590) (lf 6420223621556246741008) (lf 11275411590) (lf 11275411590)) (node (lf 66524816023577) (lf 102266258800686) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892455) (lf 1098986074036666436) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 8117540278809540624454) (lf 3359023) (lf 3359023))) (node (node (lf 10330573015638421454856) (lf 837765192095219736) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1459221259480481796) (lf 138553095848026) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8657969261) (lf 747672307484622856) (lf 8657969261) (lf 8657969261)) (lf 3408225)) (node (node (lf 10773348921001831055364) (lf 1116988373152940060) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1089990970954113218) (lf 1004423672578670604) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9445854497302812360920) (lf 1044926379994693668) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 107214866432024)) (node (node (lf 11611226252) (lf 8265123222106065813544) (lf 11611226252) (lf 11611226252)) (node (lf 139103322218715) (lf 1098983323579875366) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067521) (lf 9002920926362240368678) (lf 8658067521) (lf 8658067521)) (lf 1080971124630487086))) (node (node (node (lf 1155085) (lf 95667175669776) (lf 1155085) (lf 1155085)) (node (lf 9224227824150620029082) (lf 102266795671606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 108807751488355205487820840) (lf 1004418179181199434) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522875) (lf 1098993765584830546) (lf 3522875) (lf 3522875))) (node (node (lf 10478164982626875817996) (lf 1116994970222805016) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12175328519692063694914) (lf 9150593986731289870426) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2007157) (lf 8560262102494514708488) (lf 2007157) (lf 2007157)) (lf 3195245)) (node (node (lf 8486322021408760414342) (lf 14362001436) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 2007261) (lf 14965735460) (lf 2007261) (lf 2007261)) (node (lf 16846315707) (lf 7248216100) (lf 16846315707) (lf 16846315707)) (lf 107214597963804)) (node (node (lf 8781505959233624260750) (lf 12215222326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1843297) (lf 891810589130145842) (lf 1843297) (lf 1843297)) (node (lf 17248821441) (lf 990895278289027128) (lf 17248821441) (lf 17248821441)) (lf 1080971125435793466)))) (node (node (node (node (lf 872488965) (lf 1080977173353726030) (lf 872488965) (lf 872488965)) (node (lf 16308986035) (lf 1116998272247857216) (lf 16308986035) (lf 16308986035)) (node (lf 1990885) (lf 127558314950712) (lf 1990885) (lf 1990885)) (node (lf 3490073) (lf 972892974139195448) (lf 3490073) (lf 3490073))) (node (node (lf 13892968591) (lf 117653515763736) (lf 13892968591) (lf 13892968591)) (node (lf 532543) (lf 9298167921729048674362) (lf 532543) (lf 532543)) (node (lf 16040943819) (lf 115455969452114) (lf 16040943819) (lf 16040943819)) (lf 3342663)) (node (node (lf 1564815) (lf 1080987063388209176) (lf 1564815) (lf 1564815)) (node (lf 43435743043599) (lf 990896930509520904) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023543) (lf 972854491232010252) (lf 2023543) (lf 2023543)) (lf 3219847)) (node (node (lf 7046766601) (lf 6715398561528040243240) (lf 7046766601) (lf 7046766601)) (node (lf 53332287348761) (lf 127550328922148) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153060609606975708) (lf 945866977925742628) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 1008913530189774888))) (node (node (node (lf 11208417415) (lf 1117024657037197347) (lf 11208417415) (lf 11208417415)) (node (lf 1107989974220161190) (lf 1080987067414872160) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7047258181) (lf 1004418178778546244) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 8560262135479863541828) (lf 3260709) (lf 3260709))) (node (node (lf 1237015) (lf 95669054717976) (lf 1237015) (lf 1237015)) (node (lf 1597507) (lf 9298167925027583557696) (lf 1597507) (lf 1597507)) (node (lf 16175194347) (lf 122610311331932) (lf 16175194347) (lf 16175194347)) (lf 3424599)) (node (node (lf 15101075617) (lf 95669054717980) (lf 15101075617) (lf 15101075617)) (node (lf 1728595) (lf 122604942196748) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 945832894810177548) (lf 2039929) (lf 2039929)) (lf 878297594512916496)) (node (node (lf 129204227498123) (lf 105564391079976) (lf 129204227498123) (lf 129204227498123)) (node (lf 8191345281055680184474) (lf 1004410480183771174) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056415) (lf 1098999263142838308) (lf 2056415) (lf 2056415)) (lf 131954482970736))) (node (node (node (lf 2885787659) (lf 8855193839290336739344) (lf 2885787659) (lf 2885787659)) (node (lf 1531963) (lf 9298023799943902789678) (lf 1531963) (lf 1531963)) (node (lf 16040927463) (lf 1004413780866187334) (lf 16040927463) (lf 16040927463)) (node (lf 3195187) (lf 7969939306820854759498) (lf 3195187) (lf 3195187))) (node (node (lf 1269787) (lf 1116988373152940056) (lf 1269787) (lf 1269787)) (node (lf 47834057990151) (lf 136355548954736) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990771) (lf 74774038741000) (lf 1990771) (lf 1990771)) (lf 3514795)) (node (node (lf 88858040197222780681601030) (lf 12214255644) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1777875) (lf 76973062479884) (lf 1777875) (lf 1777875)) (node (lf 1153058410315186392) (lf 909820588183601188) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 113262784528408)) (node (node (lf 1433647) (lf 9298275998224501112872) (lf 1433647) (lf 1433647)) (node (lf 1843421) (lf 882810541734133802) (lf 1843421) (lf 1843421)) (node (lf 8657969249) (lf 882798990016839722) (lf 8657969249) (lf 8657969249)) (lf 878307492667850806))) (node (node (node (lf 95117487743115) (lf 102264245534736) (lf 95117487743115) (lf 95117487743115)) (node (lf 35738222026781) (lf 105565330604086) (lf 35738222026781) (lf 35738222026781)) (node (lf 132506789404841) (lf 990902975072010314) (lf 132506789404841) (lf 132506789404841)) (node (lf 3408193) (lf 1044953868054364248) (lf 3408193) (lf 3408193))) (node (node (lf 221207) (lf 1008911876090232856) (lf 221207) (lf 221207)) (node (lf 14698537163) (lf 860264503768612872) (lf 14698537163) (lf 14698537163)) (node (lf 1675407239156768882) (lf 891789696731217932) (lf 1675407239156768882) (lf 1675407239156768882)) (lf 3342701)) (node (node (lf 31338833174565) (lf 16643981340) (lf 31338833174565) (lf 31338833174565)) (node (lf 48934106587207) (lf 122608700391460) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298289549712696230074) (lf 972880879511109668) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 117660831105052)) (node (node (lf 4362461201) (lf 1008906383632629814) (lf 4362461201) (lf 4362461201)) (node (lf 106390194929471084095537184) (lf 1044940128856637490) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3219847) (lf 972885277557686328) (lf 3219847) (lf 3219847)) (lf 13087801408))))) (node (node (node (node (node (lf 286725) (lf 14631329882) (lf 286725) (lf 286725)) (node (lf 7583637521) (lf 12483657786) (lf 7583637521) (lf 7583637521)) (node (lf 9445746397716005191840) (lf 122608700391480) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211529) (lf 909835981346619448) (lf 3211529) (lf 3211529))) (node (node (lf 1171471) (lf 123154966773776) (lf 1171471) (lf 1171471)) (node (lf 12953559227) (lf 131953610063926) (lf 12953559227) (lf 12953559227)) (node (lf 136905372803241) (lf 111057922941002) (lf 136905372803241) (lf 136905372803241)) (lf 3178821)) (node (node (lf 1319063) (lf 15033171992) (lf 1319063) (lf 1319063)) (node (lf 1663173) (lf 860280996443275272) (lf 1663173) (lf 1663173)) (node (lf 16712114419) (lf 1044912086343516172) (lf 16712114419) (lf 16712114419)) (lf 3228021)) (node (node (lf 7046766631) (lf 1117024657037197340) (lf 7046766631) (lf 7046766631)) (node (lf 119311441748167) (lf 111057050353700) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329366077) (lf 972885277557686308) (lf 68727329366077) (lf 68727329366077)) (lf 138551552344092))) (node (node (node (lf 4630814725) (lf 1008923977362178134) (lf 4630814725) (lf 4630814725)) (node (lf 2007229) (lf 15033794656) (lf 2007229) (lf 2007229)) (node (lf 1892547) (lf 882810542942093372) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 1044953867785797688) (lf 3522845) (lf 3522845))) (node (node (lf 1140957193) (lf 138546786828312) (lf 1140957193) (lf 1140957193)) (node (lf 1564859) (lf 119859653066816) (lf 1564859) (lf 1564859)) (node (lf 1126030764498567338) (lf 1044953867785855064) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3293515)) (node (node (lf 2214830097) (lf 94569274605596) (lf 2214830097) (lf 2214830097)) (node (lf 16040714439) (lf 105012488142856) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 7969876222341210996748) (lf 7986798679) (lf 7986798679)) (lf 3539325)) (node (node (lf 127554691580040) (lf 7084369471799921393704) (lf 127554691580040) (lf 127554691580040)) (node (lf 15101272279) (lf 134153237332004) (lf 15101272279) (lf 15101272279)) (node (lf 1153060609204125884) (lf 1098989367538040868) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 95669054890030))) (node (node (node (lf 22541666230281) (lf 9663873040) (lf 22541666230281) (lf 22541666230281)) (node (lf 35737953558553) (lf 1135043457082949752) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852564549) (lf 1004423676336767044) (lf 7852564549) (lf 7852564549)) (node (lf 3227943) (lf 1098986069003436100) (lf 3227943) (lf 3227943))) (node (node (lf 14429642887) (lf 113261241024536) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 131955220676686) (lf 1614019) (lf 1614019)) (node (lf 16040911023) (lf 127558314983528) (lf 16040911023) (lf 16040911023)) (lf 3391835)) (node (node (lf 417827) (lf 123156845821980) (lf 417827) (lf 417827)) (node (lf 12470512451469747699730) (lf 909832137485139980) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643749955258445950812216) (lf 990868891083964428) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1008913528579162128)) (node (node (lf 8633913991695816810658) (lf 117659019165736) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 68725987057755) (lf 1004418176765280294) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958111) (lf 972868784883171366) (lf 1958111) (lf 1958111)) (lf 878304193596047406))) (node (node (node (lf 11476770955) (lf 864785696119324688) (lf 11476770955) (lf 11476770955)) (node (lf 94905178124558541550665754) (lf 138550143057966) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911015) (lf 1004423676470984774) (lf 16040911015) (lf 16040911015)) (node (lf 3522871) (lf 972888577434910794) (lf 3522871) (lf 3522871))) (node (node (lf 14698111115) (lf 1116992771199516696) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821735768159698950) (lf 8265123242996786741326) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577896691) (lf 972852292208754696) (lf 16577896691) (lf 16577896691)) (lf 3260771)) (node (node (lf 127005338443943) (lf 1116994970222805020) (lf 127005338443943) (lf 127005338443943)) (node (lf 16443482329) (lf 122606686879780) (lf 16443482329) (lf 16443482329)) (node (lf 8255266907) (lf 107756703383588) (lf 8255266907) (lf 8255266907)) (lf 131954482479128)) (node (node (lf 91277957943849737030778894) (lf 927837192293302318) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 778331) (lf 1004421475568648234) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 7969876238833885413418) (lf 17249050849) (lf 17249050849)) (lf 1080971125167358006)))) (node (node (node (node (lf 286739) (lf 16107724912) (lf 286739) (lf 286739)) (node (lf 1369155862459121680) (lf 1135009372222488634) (lf 1369155862459121680) (lf 1369155862459121680)) (node (lf 876647) (lf 122609103093816) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 1098987168514752568) (lf 3244301) (lf 3244301))) (node (node (lf 9731956875) (lf 92361661317144) (lf 9731956875) (lf 9731956875)) (node (lf 16980091067) (lf 8265006138411358617658) (lf 16980091067) (lf 16980091067)) (node (lf 1117024664621465768) (lf 972892981051457618) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3293509)) (node (node (lf 1269911) (lf 981902372551442456) (lf 1269911) (lf 1269911)) (node (lf 1810629) (lf 882780300131205128) (lf 1810629) (lf 1810629)) (node (lf 16980582645) (lf 8117315066942334484492) (lf 16980582645) (lf 16980582645)) (lf 3252619)) (node (node (lf 2751766537) (lf 864785697729937448) (lf 2751766537) (lf 2751766537)) (node (lf 9076798002144061571270) (lf 118760074313764) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672121417788) (lf 1098986069003108388) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 878297596123529256))) (node (node (node (lf 4765048839) (lf 1135024766928781398) (lf 4765048839) (lf 4765048839)) (node (lf 65424767508531) (lf 1008919577772163150) (lf 65424767508531) (lf 65424767508531)) (node (lf 1925283) (lf 891820491177246788) (lf 1925283) (lf 1925283)) (node (lf 3473695) (lf 1098999263142838328) (lf 3473695) (lf 3473695))) (node (node (lf 88520417976457) (lf 837761893560287256) (lf 88520417976457) (lf 88520417976457)) (node (lf 4362575929) (lf 138551351017536) (lf 4362575929) (lf 4362575929)) (node (lf 1639378441399517284) (lf 118754504335448) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3539279)) (node (node (lf 4362346521) (lf 11274616860) (lf 4362346521) (lf 4362346521)) (node (lf 1695889) (lf 105012755988492) (lf 1695889) (lf 1695889)) (node (lf 16712130775) (lf 891789699281633292) (lf 16712130775) (lf 16712130775)) (lf 3441023)) (node (node (lf 10994736874783047434250) (lf 9150404808059149271080) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51133398278219) (lf 860285396503117862) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105595) (lf 1098993765584617508) (lf 2105595) (lf 2105595)) (lf 105564660326464))) (node (node (node (lf 92918464454791) (lf 864770297587531792) (lf 92918464454791) (lf 92918464454791)) (node (lf 66524279136281) (lf 9150404811357684154414) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638241477) (lf 107764958199876) (lf 15638241477) (lf 15638241477)) (node (lf 3195179) (lf 8117513257211776352326) (lf 3195179) (lf 3195179))) (node (node (lf 48932092911641) (lf 131952938975256) (lf 48932092911641) (lf 48932092911641)) (node (lf 1613893) (lf 138552827412566) (lf 1613893) (lf 1613893)) (node (lf 7584211053) (lf 134148204101727) (lf 7584211053) (lf 7584211053)) (lf 3293533)) (node (node (lf 1315073083908046852) (lf 819750793317302300) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 16309215443) (lf 972854491702034444) (lf 16309215443) (lf 16309215443)) (node (lf 141303956283625) (lf 909818389160312868) (lf 141303956283625) (lf 141303956283625)) (lf 11544059928)) (node (node (lf 103915460059277) (lf 138549740404776) (lf 103915460059277) (lf 103915460059277)) (node (lf 1567320846489067610) (lf 1004423674323501094) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 8658067577) (lf 1098969576328593446) (lf 8658067577) (lf 8658067577)) (lf 927848737299611694))) (node (node (node (lf 13624369291) (lf 1080958478233501712) (lf 13624369291) (lf 13624369291)) (node (lf 103916399583387) (lf 9298167915131978907694) (lf 103916399583387) (lf 103916399583387)) (node (lf 1908841) (lf 1098987168514957382) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 972892975481421906) (lf 3391803) (lf 3391803))) (node (node (lf 51129505521677) (lf 981886979388424216) (lf 51129505521677) (lf 51129505521677)) (node (lf 1035945575395639430) (lf 8855446079352376918102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846315699) (lf 1098953083654176776) (lf 16846315699) (lf 16846315699)) (lf 3211625)) (node (node (lf 6715398561535624495238) (lf 1008911876090232860) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 2007257) (lf 122607492284452) (lf 2007257) (lf 2007257)) (node (lf 16980599003) (lf 118753161838628) (lf 16980599003) (lf 16980599003)) (lf 11544059932)) (node (node (lf 1071961176664260774) (lf 1135002775152721966) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1827035) (lf 882810542271004722) (lf 1827035) (lf 1827035)) (node (lf 17249018049) (lf 882808885621522488) (lf 17249018049) (lf 17249018049)) (lf 927848738104918074)))) (node (node (node (node (lf 1597575) (lf 963883583041880142) (lf 1597575) (lf 1597575)) (node (lf 11289920815357025861650) (lf 981890283426496576) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 106994141370981130044981282) (lf 122610042732600) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391763) (lf 1044946171204288568) (lf 3391763) (lf 3391763))) (node (node (lf 13892706443) (lf 102258473926680) (lf 13892706443) (lf 13892706443)) (node (lf 139101174472877) (lf 131953878499386) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315742763) (lf 1044950575089516626) (lf 7315742763) (lf 7315742763)) (lf 3227975)) (node (node (lf 1237135) (lf 1008926169741606936) (lf 1237135) (lf 1237135)) (node (lf 120959836651660) (lf 909801897895477256) (lf 120959836651660) (lf 120959836651660)) (node (lf 16980549861) (lf 891789696731381772) (lf 16980549861) (lf 16980549861)) (lf 3506553)) (node (node (lf 57727112224777) (lf 1080958479844114472) (lf 57727112224777) (lf 57727112224777)) (node (lf 9076798001593970114710) (lf 120952655151140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719069) (lf 990900775847247908) (lf 141304224719069) (lf 141304224719069)) (lf 11275624488))) (node (node (node (lf 13355786375) (lf 1080987068958376032) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123407757334) (lf 1008926174841929818) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876069) (lf 909834883244310596) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 7969885260326791331908) (lf 3178789) (lf 3178789))) (node (node (lf 5570256915) (lf 1080956277062172696) (lf 5570256915) (lf 5570256915)) (node (lf 140750441922748) (lf 9298140903429819285568) (lf 140750441922748) (lf 140750441922748)) (node (lf 7584210991) (lf 1044956072647655516) (lf 7584210991) (lf 7584210991)) (lf 3277139)) (node (node (lf 6510092321) (lf 1080956277062172700) (lf 6510092321) (lf 6510092321)) (node (lf 1974417) (lf 860280996711710732) (lf 1974417) (lf 1974417)) (node (lf 16577781975) (lf 909804097791148044) (lf 16577781975) (lf 16577781975)) (lf 107212047613968)) (node (node (lf 129204361732267) (lf 8264979106917989695528) (lf 129204361732267) (lf 129204361732267)) (node (lf 104576584825608357357895706) (lf 860290894061338662) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105535) (lf 1098997064119549988) (lf 2105535) (lf 2105535)) (lf 117660831809622))) (node (node (node (lf 11275468937) (lf 7084306408210998558736) (lf 11275468937) (lf 11275468937)) (node (lf 66524279021593) (lf 9150422825756193669166) (lf 66524279021593) (lf 66524279021593)) (node (lf 7047274567) (lf 1098986069003329604) (lf 7047274567) (lf 7047274567)) (node (lf 3457327) (lf 972886378411655238) (lf 3457327) (lf 3457327))) (node (node (lf 10330573028833030774806) (lf 11677319192) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1459221259480481796) (lf 131956428636256) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194345) (lf 74770549080072) (lf 16175194345) (lf 16175194345)) (lf 3440993)) (node (node (lf 1315106069256880132) (lf 1135002771930857500) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14832836819) (lf 1044940126306500620) (lf 14832836819) (lf 14832836819)) (node (lf 1153058410315284712) (lf 91266713174052) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 107215269134360)) (node (node (lf 103365704237196) (lf 9298140890235679752232) (lf 103365704237196) (lf 103365704237196)) (node (lf 1810651) (lf 1098969576328912934) (lf 1810651) (lf 1810651)) (node (lf 8658034801) (lf 945847188461338662) (lf 8658034801) (lf 8658034801)) (lf 1116999921649516590))) (node (node (node (lf 1206973497100812292) (lf 7084369458605781860368) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 9224227824150619963546) (lf 8855274924974350483510) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13282160193960349040680) (lf 972888583004946506) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3277117) (lf 8560280160873489334360) (lf 3277117) (lf 3277117))) (node (node (lf 10478164998020239958042) (lf 1135009369000722456) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12175256455500754599946) (lf 9150666047623862812768) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 68727597867123) (lf 747674506507878412) (lf 68727597867123) (lf 68727597867123)) (lf 3244397)) (node (node (lf 8486322024707295297670) (lf 14630469660) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 2007237) (lf 105015977410596) (lf 2007237) (lf 2007237)) (node (lf 16846250203) (lf 134148203675684) (lf 16846250203) (lf 16846250203)) (lf 107214866432028)) (node (node (lf 4362461225) (lf 927841590339813430) (lf 4362461225) (lf 4362461225)) (node (lf 53332555800609) (lf 1004411580500721714) (lf 53332555800609) (lf 53332555800609)) (node (lf 9482761497348356702400) (lf 103361341259832) (lf 9482761497348356702400) (lf 9482761497348356702400)) (lf 1116999922454822970)))) (node (node (node (node (lf 2483101701) (lf 1117005970372755534) (lf 2483101701) (lf 2483101701)) (node (lf 1089973376620322978) (lf 1135012670757371968) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1876163) (lf 12818677816) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 990907372917112888) (lf 3375389) (lf 3375389))) (node (node (lf 7600842263877932630150) (lf 119852807454744) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 516155) (lf 9150666026733141884986) (lf 516155) (lf 516155)) (node (lf 16040943787) (lf 122609640243282) (lf 16040943787) (lf 16040943787)) (lf 3162443)) (node (node (lf 1826959) (lf 1117015860944044056) (lf 1826959) (lf 1826959)) (node (lf 61028197523471) (lf 990866691188293640) (lf 61028197523471) (lf 61028197523471)) (node (lf 8121147495) (lf 990868890009927692) (lf 8121147495) (lf 8121147495)) (lf 3375485)) (node (node (lf 57728185999369) (lf 6862972514117985091624) (lf 57728185999369) (lf 57728185999369)) (node (lf 66526426882073) (lf 127558314950692) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153060609606975676) (lf 972888576092618788) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 1080956280485314600))) (node (node (node (lf 13355901063) (lf 1117024662070427760) (lf 13355901063) (lf 13355901063)) (node (lf 1107989974220161174) (lf 1117015864433901664) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7047258149) (lf 972885278027612228) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 972885278900027460) (lf 3309861) (lf 3309861))) (node (node (lf 3691192343) (lf 100067101294616) (lf 3691192343) (lf 3691192343)) (node (lf 565315) (lf 9298239982621621616704) (lf 565315) (lf 565315)) (node (lf 16175194343) (lf 1098999263142862940) (lf 16175194343) (lf 16175194343)) (lf 3178841)) (node (node (lf 123158188531856) (lf 100067101294620) (lf 123158188531856) (lf 123158188531856)) (node (lf 63228026216531) (lf 882810539720867852) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528306077785) (lf 9002956940865608237068) (lf 66528306077785) (lf 66528306077785)) (lf 878301992559493136)) (node (node (lf 102816082649227) (lf 8265006128515753967656) (lf 102816082649227) (lf 102816082649227)) (node (lf 9224371956933029675162) (lf 909832139229970470) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056383) (lf 127550597431332) (lf 2056383) (lf 2056383)) (lf 136350985904248))) (node (node (node (lf 5033271307) (lf 9297915697060171284496) (lf 5033271307) (lf 5033271307)) (node (lf 33539064487979) (lf 117659421818926) (lf 33539064487979) (lf 33539064487979)) (node (lf 16577798375) (lf 945864779774967878) (lf 16577798375) (lf 16577798375)) (node (lf 3309875) (lf 8117513259410799607882) (lf 3309875) (lf 3309875))) (node (node (lf 3959660571) (lf 1135002771930857496) (lf 3959660571) (lf 3959660571)) (node (lf 12027736550504854511682) (lf 138554572243056) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8255348851) (lf 747672308692598792) (lf 8255348851) (lf 8255348851)) (lf 3539297)) (node (node (lf 88859811084653856798556166) (lf 1116992771199516700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1810643) (lf 1098983321835044876) (lf 1810643) (lf 1810643)) (node (lf 1153058410180968664) (lf 972870983906312228) (lf 1153058410180968664) (lf 1153058410180968664)) (lf 117658683621400)) (node (node (lf 3154468903) (lf 819750801236213806) (lf 3154468903) (lf 3154468903)) (node (lf 16980386013) (lf 882798991828877354) (lf 16980386013) (lf 16980386013)) (node (lf 8657969217) (lf 972870983906426922) (lf 8657969217) (lf 8657969217)) (lf 13087719478))) (node (node (node (lf 9731940491) (lf 105562780467216) (lf 9731940491) (lf 9731940491)) (node (lf 68723839311931) (lf 8855301946572114755638) (lf 68723839311931) (lf 68723839311931)) (node (lf 136904835915945) (lf 1004423676739420234) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440961) (lf 1098997064119713880) (lf 3440961) (lf 3440961))) (node (node (lf 778267) (lf 1080969471201902616) (lf 778267) (lf 778267)) (node (lf 15772377291) (lf 630578720997998600) (lf 15772377291) (lf 15772377291)) (node (lf 1675405039932162148) (lf 909804095509135372) (lf 1675405039932162148) (lf 1675405039932162148)) (lf 3285391)) (node (node (lf 22542605918217) (lf 16912449564) (lf 22542605918217) (lf 22542605918217)) (node (lf 65426781003847) (lf 108864469516324) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072701) (lf 990895278289027108) (lf 2072701) (lf 2072701)) (lf 119859854393372)) (node (node (lf 7583834159) (lf 1080963977670688822) (lf 7583834159) (lf 7583834159)) (node (lf 12987084341976450695200) (lf 1044957721042681906) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3252619) (lf 990899676335603768) (lf 3252619) (lf 3252619)) (lf 1080971125838446656))))))
set_option maxRecDepth 524288 in
private def p23199 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfac19142f785860bda17dc2c305f50bd616182f486930b141a443fd87ca0ff21fcc3e507f10fee1f283fa9e5704dc79542bb827a0aea78dc1491e353c7e0a58f1e9e2f0a9c78b4ef7826a3bda780c49b1e010d5627883549e7f111475c45fd806e17f22ffc2c10bfd3a961558ea483df0aac0f741f5855607d2194c3f3065107160a581c48393052c0e441c78296071a1ddc3ef07750c161658304847b0aa411e424185520902121c2a9048509e6153827882eb05240ba4171829205c20bbc14902ed072e0a581ca9e7b0b341aa416f829205ba177c2c905dd0e5e1f88396872b0fc41ca439387e20e4a11dc2a9047508fe154823e843f053410f41cd82960732176c2c905d90ba616482e885d70b24175438f87e20e3a1c8c3f107210ade15282b6856b0a9415a440787da101a1e1c3ef07850efe1f783be877b0fbc1de43c187de0f02178c2c905e121760a5885c9d5f0fc47574ec185523b0279dc70309fd3ce606b8f378dae186e38a861a83e305bc0ba846703e118ae31581028cc71c543314f358986136a799c4ff05b23cc6347870a85e3010423682f09e5f026404a801a9e5b109c00b81729e570f942f083fc9e2b3cac78a88b3048e26a278ac2511e293cae47c8a7d049626f2794c2ab01263a92793c12904fa3c9606f80f6934f04ac36f80f70c4f1a14313440187ca1002471c463091922c625f84bd086922b636b87138e2a1c4a126c24d11c622c412488ac91c7095412789a6849b095c126825311c53c8e32d8686935f16c42dc859c917326bc45c4f218bca167a78fc2cb094a10d213ac2a704e9270e24b805d082e06bc37586538cf2194a4d7c9c304a2091c4d749c39386092c54048b991ce22e412289009e3b3c6478dc03502e93c6623584670b9508560a382149e2f15c413a4f1591ca091447c46098da21822789c241018a0152788c2c908c20bb2787c14908c605c213bc2a704ed3c36153857104ed21762528071039507ce15581f290ab215442b81ff10b93c2e0f78f09898e131421a41b1828a01740d84f07873e0e7456c42bb8bea0aea16bc43d05ad3c165328aad03fa222a781c5b90b5e157216ac02505a93c060a2806103611a3e368868e9dff108c212857c9d1b11b47464efd8bea04f415c4efb8bd20ae277cc5d505653bde1f285dd07fd3bd609d82b89de70afc16ac44305a93bc600f8ecc9d33110474c4eef888a125c0a2805d1d7206bc32686369b1f01840d7465b8e36196a6c6cd8d089211147234d8d9b1a11046c74235854208d2228c4510d113bb601082d48cab1cac32a4eeb87ca0ffc07a8ee98daa188639186209dcf15b42b5843482e705240b94e8d82923a32771c2a50bde0aea76fc2a505753b6607083b69da31a0436dc6dd0db53aee1538579097a172a37bc13d0575181e049813b0169180e20b8ebb095d055621f81548bff116c01782e48abf054c02584a98c72114638e860682af02c40294069886e01a4713844f1ade37f40a0802702ae01a4713863f0c061a3c2278dfd057e35bc0138ed880d301a46738d6f032e3b8c76f8e13086e38a424a81530c7617fc37b845109a612a2228c55f1c5211447688e2a8abf01a46738dfd1ade065c0a08ee31dbe384c161843705aa1a3c301863f02a9156e2af85b10ab53b8e00f8d6e9dbf3b7c15f8ee29dcb17942ce4edf9dbe3b8e1838dfc9dc31bbc31d4edf9db21a3c301863f00d2339c21b8ed71add3b760ce8ce69db71aec39586189db310dc16a4ed7832e054a76ac585095d38762fd868680d338a40348d6e8bfb107c20c82ec80d317f4228846f08a638740344ebf882e3aee379871b0dc101a62fe8e1300d234740388ddf092e050421b8ebb1d7e18ea2fec5fd0842107c00d415182820542769c1911add3ae60a08eb89da316141878e249d9f12542554ecd8282055a16cc2bf05b117f601a8dc7028610dc6b781811c5217f40a84ecb806600c4057826f02413b2616a84af1d8f1a2c377c70f0ded02be05780848bfb00d46e38181086e18e42fe86ef006e382422b8ec589a611da228c43708a235bc6fe82bf004e3b1431f86030d1e0b52762cd6f08a237f401384371d8706440a946018c021c242804ec18a76032411f469f8d3e1c6c3434ebf8bfe1bdc75b4ebd814e339a75dcd6f1d73008c0ab4e1d80b238a424a82c308a238ac21b837306c6389470e8585075e3a7c74982fa9d6f134c2554eb58d3e1c6c31b4eb380263ac605880509d5f14ec06483929d5b04ac08183fd0c521cac369454b8a96153c2e54eab8182148406c85491d53187436e87169d4f042408381f30b820902752c4c303e51c4615080bf0a4608dc2a486610e561c42751c06701093a8624484b18a9a154c2e544ad8962102c2564e9f892a12ba325c007000a192a74ec2ab03e1169e1f984c9065116962d285af0b4d192e27182148c0b1814325469b8da21a6a74dc7030d271c6c34f45fb8bf61a4a6aec497092a3572326c71b0c993a662c384ae8d6f180435b42e388ae0b8a74bc5fd0ddd1a562fe86949d2b1a8c38786b49d271a7c38d86f28c8b1c7432241ed855607b2353c6030d4d193e322871d0c9d190e38d86429d23031c00d4e8f818a006a15cc2a505713a3602081749d17013c00d4e898292005c213817682a705040a94e87807200f409042d3857e0b4a742c1370565) (q (ReplayFast.packedGroup 6 0xaee15d80831e7519c61408f6b1f9a198c3384f3b9e76194c5134fcf82760ad279dc13b1dc63cec0d68efb056a09ec14382931f9d3cee15d80831e753ede14382b49e7728ac79d813b01260aec0338fb703d606b40a582b5050e0a4c0e5842d1fa2188c00d4fd39fa606740c78d729fa733ac0c88cd69fa304ec15a827b0742174c098815908021b5c36986630cda3f344ae8f6b14e93cee7e88f3a8ccf199c36f4fd18276173476f4f3b8276024c15d80671f6e07ac0ac814b1e76188c15a82870526072c216801a9f6f07cc2d982b9050e0a4c7b24f3b9df604ec76f85ef02622b841d084010dae198c7e68a8a929b019c0a5801a91733cec1fe42bb9df6024c09d82a50c0e3ed44a68f9d1dbe0aec15a85ef04f60a1c14988b89e0f093c7db48b9835a3c1c51f88d1148e28344a581311ee6159406f88b89f9f230444888d301be04ac7b9856511713c1e0228a271e0e23127e6c24f1f7f02fc29182369e0f3efc12789f49477241c7838aca929b181c7dd80931f9925164a28a3b079225324a2c3c7079a25127e6c5b303e63f2e01a80549f9306340cd8db29f8f03241cb4f6782623d9a453c3c7114d3f1609880d8920b3f0c56683a112093f0e1cd839d12153f0629085469f7f28ac46289f51f6f02fc7db4fbd869a0e3a7ddc13b1dbd3ee600980549f6f176409883a11ecd3ed674e85b31dbd3ece09d8fb18be63b7a77dc2951df53e9e1e582fa8cfb030c7d344918cde19f2247c48f08321242311c09902da07ca30bc34d0725034e1f2839d01823b2420040a581be0a7c09380a501e6028c05386170c36034a052c6230c3e186c2fc80a501a53ea62648fa89f47128c0e546d99f4603da356c3210d5a1b627d7c0c907291bae1fe86eb0b193d3e2e98f4e9f5b3cbc0f94fa59f4a0d342dc83be9f570b3416583bc9f5302740f94fa78a5208d27d2c34d077a0e4c1808e908d5f18a43574f9d9dbe16c42d98f9c9f4718943394fa1836a3a727cfc29f0cda17e413380bd042608fa7cdc16303de07b42e08f9a9f3b058c0f98f9b822e09027ccc46d00820bba7b7c2891edd3e5e0d98eeb813a3baa7cac0770c2a1a427c9ce970d113e46022815908de06a27c7c07103913e36756801a9f171bac1fe4f898c4203e27aecf5d05b13dbe7b881b3057204140848f6e9f0f1aec36984009ed3037c1408f689df704ec77d4f858b6216e42d14f838a66172a7c0c4bb064113ae27585ca9eff1a047bec6db08013dee01b80509ef3128c0e64f0d802218dc766472783661c9c0888f0c9eef049c7b98f7585023d527b9c3cd0ba60ffa7b8c1b30b5e16cc13b81110e4d0f861f085a29edf1c9c7b6c5bb04ed3dae06f8f698aca09a27b3c4011e6e0362765c5dd1d963bda37ace970de93d960f681f3098a072a7b1c44b1ec3009c7afc2d102a63d7632086909e170acc78580d89eb73a3c1204f598af60f0a7abc07d00353d5606f83cd134d1c9e0d98e9c8c4f189c393456981c615a41344f53835a07527a8c1c904f13d3e76583fe9e9b118c0b940db8c36036a1dbc0e10796158c1db4f4b888a3d2679f8f479dc212ba7a0c12b1e813d16074857b07813d0e0498e9c9e833bdc79dcee901f13cc676883fe9e3b11342464f139e620b42785c61d0d013be675680529ddb130c74e4eeb89923a7276cc6b70d193b563588f3a9d97163c375c6eb0da9194e15282ba8c63194c3184ec98bf21b4a756c03100660482755c1030dcd3a9e2238f328def158c37b4e858ba6363e1e683fc9387130c0f748b984d219d633a86de8e631634220858e8e5f05144e1472d87ca3ab2395c0131d951ca615f8ec883e305240f8472385523c4a390c2ab1e151c760a48f1c8e3704ac7754715873e3aaa388c24f0e211c3e2208ed485af008416b424d849a22e2384c29d1df11c0615f8eec8dff126c6c746f787ce3b6236ec10b1d4d1b462f886f685c70b04171468588923b320aac14102a9053e0a0814e835f05140d743ff87ca0ffa16fc2c105bd0b9616082e4846f0a8411b4161828605820afc14302bd05760a1815c85f30b0c17c4265853e09920f3c2a303cd085e0a382168d070a7474242b3853a0aca168c2bf05a10d1e162834685c30b0417042e785820b9a1a1c2c506850d2e162834a868b0b141a243b787ce0eda190c3eb064118a634286288cf31a1434146758d0a19d2333c6850ccd040e36e81028c4b1b74312461d8dba1872320c6790c81185633c86148c1719e430546cf8da21b3a309c6d10c251ae636886b88d5b1c0435646578e02195a35ec7150d7902ee39180ba8dd71c8c39046c78e461b1a337c7230cdd1b8e39586e28bf31cac2fc46c58e561b1235dc72b0d751aae39586aa8cdb1cac33646618e56198209cc6ff02711ba637f87088d9b1bfc36646c38dfe1b0a33bc6ff0ced19ae37f866a8d971c3c36546a38e1e1a8a32cc70f0cb1183e387860e8d831c7436046698e3a19a2319c71b0c65004638d80108d631c6c35845ad8e5a16b2373c7310b591b9639785ac8dc71ca42d644178dce105a370c6e5082d18d637184168c671b8420b46318dd6105a317c6e9082d04e631a8138820718c4081462d8c5e040a314c6330205185e31681028bf318a408140bb8c2e02ea008c5f90021098e14f826284cf0a7c1334269853e09a21c1c3e907050e161f483848647) (ReplayFast.packedGroup 6 0xa940ce88548c170b3c142807b05520aac5838ff1006a05e40bb90231736115430582d8963b08041048a58961326f40fe89a0960f0b3c142807b175a408c5cd8b7f1602115c0ce87010c171a2474b847709a62e82142c2a900f60aac787817903420a143058449160e2c2458690311ebd2c6624a90249613182c00f8b07050a112403d82a90556118c0bb80291e1e05e40a9863f0c76182434786ef00961c040538b3f06160c4c6278c351886161474f4b07850a0db458382a900f60aac78781a116322c242a185b70b8a13d42ac85bf061e2c742ce8b270b0a2b82583c60b003e1714154807b05563c3c142846302ee0db408c810b03422eb41ca8029023a0c3c1888307016a0d8c5958b0716762efc05388849657328c6568c770b0a406a583c0d11fbd182e14284f500f60aa4155846302ee004c0148f0f02f206842db85c516022dc45838b770c162de41b68559171e150c068890a8c172c04223903105b21a44305804b014240a4042830b0626073c5d08b951aba16143944b0796e22c041578b0706da2de4223903105b21a44305804b206640a2583cb71160213d42db85c5054a15645c7854301a2240233bc377174d0a1614283110ced213e2c5901a8cef0aa403d82ab1e1e068408e810b016a0a141b68677160e213c0ed8227165632cc5af80d1014e211a583cc23044e3002427c2a9109e25840fe8843048e218a4b0c2a9055622f44a8c24713bd213e15582a5109d19de15482ab1e1e068408e810b016a0a9413d81db166619dc34c82af109f278c43388c3040240342438a1a8d33308c1128bec8cef0a9c33b82af16122cec5ed80a704be219233bc2a7054a2814461825f17b62c1c0688be4850b1a6403d82a90556118c0bb80131e1e05e40d08b79161a300c62a801f044a2fbc0a7863d0c7619dc3778227184e0abc4a881db050a213a4a8c2a7054a2ccc502825f17b90a164a882850626313c2c58c4292a30a9c155825f05022f740e68493189e1114257484f854e0aac152894112c22544041825f109e2f7410081cd0926403c6274699a06e112c154807b05563c3c0d090310d3140de154807b05563c3c0d0903108c605dc014817916022e9c81b90290096182c34887012073110c5d05037a06e089c5bb5037855201ec1558f0f034240c4819503596d230445c2503386160c4c5c28b9517421254221858b0e5140c60138021160140be53e824f155940b62a88488a0572f746088c34a053029c597445180420b64228804a9e03009c225869982f23d7a318c6010d31126e24d86311e01403615482a5201a409e127825513e5409626684aa96670a9c15482ab038e2ccc0e25023a04610fc21e8b78a04731242258b9aa04326240fe898ea03f0a9c154821ea03b019c0e6501780ba01da589cbad05520aac22a845702ee00d45894f7d8d2219040aa4c11854e0aac604c4a500e207325eac01f02a92f4624d82f88ccb3df43324bcd87422ba2172c2e5068e1adc34c4bc5873a2bd25dfcc0906fa30425dcc3eb011a040a5dbc6b90c7d2eb615482ab16c711b402081769667108c009817680f72d8c5e88445175a2edc03d86930de612ba03dd01717722d8c5ea802316662f445d6807b061a2efc0018bcd05f60ebc1b18bc497ab2f4480b8bb916c62f54599830d177e2edc80dc4451d9a40667708e9e976f01ec5e68585176d2f565d68b63088a01ec5e68f3f0c761bbc257870f176f162c5db822717a9405e5b190098896009c804407b80f62d8c187831306122ee45e88b33177e112c0138bad1e7e017c31f863b0c261bbc03b820909552f2602f8bc8a023115c16f50099eba3b32801c68f05b13fd6332861d01ad2f2631f861300f12ece15382a9175f13c410f407b96c601ec1138bb317aa11245e88bad031a054431d86ef095e01ec1138bd5175e2ccc5e8858520052ebe03d8bd116c6089c5ea844904422ebc5d98f3f1fea18f42c286e9179a3fcc2a183691791401603a8f5280f701ec5d782a70552087c26e8b63044a2f542248bb717a2161c80286010c7940165b18bd5089240240a84ff5975a3d245b14bad892e40145d6407b96c62f442228bb7176606340a886370c761934377807b1fea074c80284af0b16400e1898bcc80f72f445db8b63054e0aac1528b3303b6008c80189e3140a2eb403d90050402404280ac14f2027400403b407b96c6111479f90050c7e18ec30986ef00f60a04257501196c63cfc31d86ef201f11142554ff5854e0a945028ff51fff0a9c1558ffea01b0aa4152900b943a091c5005009976e2ecc5ea85bf0b6e0aa41528bd10b3e161c541824b1205401e21c8eb6a00b0a9c1558493092a07340388bbea007097c24b81b0a003183c31d4fff80ce07127fec46105dd3fee27280b9068d3fe676684ff1fef1ba431e4ff584be2eb27f9c4e309fd3fc615482ab1fdf00d40b74f3b873e3cea7f6c29f0aca1b8a7f5c6610cf53fa60a5814903dd3f9e2f5848709b513ae27784ea9fcb15942c74fa180363cbc7d04fe39d3a07cc0db816708693e060468f809fc316c42e084da8d5b04d404586ad08013f7e00f81930892013425481529fbb178c28685588dd7174c3754fdb8bda15627ecc08f0122006a7ebc0df04cf15941334fd587ba101a7dac13b1dc50aee09d809305763ed27e8c3cd01f13cee06085210705))) (q (ReplayFast.packedGroup 6 0x32a218dc38106fe0c7418d8eaa9223004c042489d921e0dcc1cc889d0b6a170c6268917199a24442aa8447123e0e6c3b582d10d1a1ba427f83f107de0cfc2718c9906aa2ffa48fc917199a170c1cc85b50aaa0fb448f89198a86307248bc375121d24461f683ef122e22742da85c319521554488491587e20fbc5a2491187362462487c5bd0b6a243c2ce891082d708fc120821b02d610d2488ccb907da0fbc453490f99720fb41f78519114f229c4878917079a246a487c3c90796248244ec3ed07e20fbc4878911122a32e41e4889c922b16d41f683f10b8624541b38be38aae0eb248ac3f1183a16d42e18ca90aba24542a1837519991b06360868897b7038438d4bbf83be057a5a2c2cd06a92cd65a282f116692eb601b82ea974f1254593c443164d2e860a481a497370a3c78b48a7913e229c4504b958bd6157237ac43d0676133437a44779f2611da5c4c02f02bd2e163208f3e96ff15bc1dd4b7783aa076c14681cc816f017c03b405b858a02dc02d801085f3017c24a82f896db15c42cf4b699ed6175424882b28a2f145c2cf4b5b8a763f1a59bc023003e334a53dc0b9042e29ec7664b2f9db20b62580c2810a012a0622484e302a6085453dc65b0c6d192e3258bdc949f073c7ff4959817213941a448e797721b9a43dc63f0d1e1c66225802705b11ae624b84ae8cf319e438c46698dd21be232fc40d05b119760c28b008c97077c03d415d841a2de40ae8b7084b30a9c15482a514e629ec141895882bb40e45b6815d00f608b42db85c504b22e9c3258b8906ba2e3c2ac854301a22c0415282a915020aac5278b2f016207f443d464b89c601ec11682a9054a02e410a865f0cb61ae438183490a0213fc2a18255171e0da44ad83cb1729096603d822d0b6e042c154836506ea0dbc5c48b8f080e139405c82150cbe1ae41a3839d1509057603d822d0b6e0aa42e2815d01722e241b28ba706ba2e3c2ac854311cd057603d822d165e057412c8b5b174d096603d822d09c62cda0aec07b045a0aa40008b5b174e192c32e86450cd2060c0ae825903be0abc5b488bf039e2dda5adc3651712139410a8f2305a12cde10a90030cbd08361068b37044a2e9a59bc20d166e2cbc80f8ba108562d6c5b4849717662e24270822116ee161c28087070dde3a625afc64302bd2cde106903916f10836106844b088a313a593c2d909573b1c255469980a2068a342c17b00f511d6257858b0626310a106c475203e10ac110820d167e300c5ad8bdd184e1a145ad81d28d0b01ec15582a503be0abc4f1420d80f6009c106870d0c8205ec0a9420d804e01ec1068b3716750836110901f083a10ac212822504262c9c29e8b5b041a009c7ae8684841b009c03d8cc90d3230b45f5817d02a618ec32c8489099a0abc0ef820c96b70a9c155901c964f009c03d8b27166f05f47af4b27a03e137410984ff0d312c8e0d1824c962700dc75848558a8213fa23ac475004e01ec0c0885488eb01ec0c081510c723a5c62784d300f611640c0846f02b217242db82a508ea2c4c62a8223184e300c26d81a5055e2702589c54118052bf624b870e8cef017c1d782fa8c17054422acee109550a16320815080f7115418886770c160a1421f807b175a2bf45918153162618ec3779007092e12545f18c1118b52c8e14281910c152c4e142845715fa19dc305843f02a618e474b8ec495fb2d6c03d84550cee182c142843f0322054c31f8613060e321402f80770142029c5958b2688ab19dc3058285087e01ec57e8b13161a3fc40bc845496270a14305843f032e11560a9863b0dde115257ec6770c160a1421f8f5d0c160a1421f8ecc90ab3df416c4155832e055233bc07b050a182c21f88551fe205e433b815090ab182c00f8023004e2c341888afc8cef182c0118027050a18ec3778455062221545ad44558c160a1421f8c4f1d6e125c24a902a850b115403d82a905562c4c01a8177050a1094153821f17f911561428cc30cee182c222807b16263fc40bc815105520aac01a817708aa05045d68c69058218dc31984e309ca33241b28c9696270a145918b5f1626312459b86910c823bc43054b1386222c4a5afc60b050a11146614b13850a2c4c6614b57814e2d1e8098152966f182c00f82d896270a145ab860b1646007c22286771626320402f8b370c6e18fc31d86930c261a3c37782fb00f212bc1e58cb7061e0b646244b379e7e182a589c2850c162d5c2228b23003e30445f48b131667063c0a94b1380ba18fc3098b07814e01da33bc497092a2fa46088c808c170a145cd8ba10c16125c24a90348c1701ec59982a9055600d40bb84250c162c1c597901f16da00945bc8ba1008a2c4c21c8009000e401c379863309c619da599cb070c162c0400e8b2e90ab401c24b849510a92c1e599860b20622c1a599cb0700f63fc45d082851736134c21c82a9055600d40bb845502f21bd623b86f10d1e0b42305c6f50c162c1e1888b7890ab2cdc6088b468df7115c23b46f5850a17242db82ab054a2e6c5978ba108721bd45b4849703aa136c26989eb143612ac0fe8b070df51bd61428b9b09a621540bc8285173601ec5d68b7f18222e1424a843908ae1bd2595c03500a11bd623b86f509552c1e309901690ab01ec305828516f23fc41888b011736172408e85b7021640a405a84db0556) (q (ReplayFast.packedGroup 6 0x16722a2c5150ab513e6070847288f304ac07b4473825603e220ac5d91f810c86271821485af0fb41f78ad112ee0f3456a418b8bb204c47c38f3a80130ddc1b2836f05ae11bc004832103150d0603381cf01090c862e1846f0b6a15741a08b511726305c0ca832107da0fcc37686f501622c6a1a0c3f107de0d042a28c13167a0df418583131592303c1d78c1886ab2f9c44e8c7a85af0dbc620818b06ca30f41be8c410b6a0fc42e1846f0aba301c2a28acc858b1a6c31f418b83160fc41f986a6831713e4357801f087e3b5c1aa8855082a062c16284f90d5e065c21f83210c7e18e43478e9705ae11e4317853f06da11ca20ac35510aa0b1427c86af003e0ddc31782d702ab1a44320815486ab0d541b2818a86ab13e4357819707e20fbc1668355082a2f5431e86e909c610fc1ae84ff0a7e11ca317c3f107e6245a27cc46f0c5e02c400484f88c5f0fb41f9833b0b8e16d423784da882b0fc41f98ad288233fdc0a9432188b2115c31788550d1211bc20a8195001213e420484111ec22f14186832106ee062c41e87030e1a1ac43208153000a0d241d78315179918be20a845908ae1a2431784730a8a1024208836506c6062c5e28aeb804e3cca569cbf705e22ec242ac3f107e62f1c1788c60907b102420888548d5f0fc41f98b1505e22c12317c36f08de18ba344c3f107e630341788bb48aab065c5ea44f987e20fcc59a441587e20fcc357440f83220c72078c43f004e0b6434886411d8500ae07880788013103c0158009113a0c745b58309173210545be8363171a13e45c9855506ee2eaa2aac4390a7e138457e8669095513e618e889d16d60c245cc841506da2df220ac4151756009424b805d08721ca416c86870d221ac430a822500f22dbc1e5895906ca2e32255c58509f1105615f8afd1d8e0b52207cba50057002418e8bad0c761bbc31f868f004610fc44e82d9060e314c5f084971d6d00260158009063a050421f8023175a18fc347837305b230e4629849506be0dcc1ba8ad2801300ac207831d004a0d7c5d28009061e30f2004c37308720094004800718722f1424a8eb70de618cc270837518b1103e5d2802b063a103c1b98375191a2bac62c440f863a00ac1b98369095610e42078415092a30e463d84d305aa14fc57a8688895700ac1b9831d08720d7c2aa8c7518720b1426984ab05a915562e184f50b6a00ac1b4855506e6171c26d831d06be0b0c5758439187a2f1462084e10a7e3adc26986f3107a18ca575c4d3174d2b4e16186370c7e1a3c16c8c3d18b22f144c0c4e10c651bc61168bbc8d5f116422b86a796ce0bc45c145418a8225f41e48ad88a830fbc569402b95d600ac4c085410d4e0db41b185b50b8615541a083ef19220ebc56946a780562bac4c0854106c60c741b686a7087614fc64884e1063a1bc423984590d5d1bc622b86af801e125465846a787da0fbc65a8ca1075e2b441f883ef07362b22172c6f105ca32d22a0c31d191a1abc3538541181d1abe2da85c30aad1a9e1a0836d18f50d061f683f115b23f0c566432187e20fcc22c845717860bc462e42dd8d5e0c82008c34105ba0042317c5b507da0fc42e18be2801f0ebc16186770d4a1a9c35b862f001e0d225e2c3f107e6116422b8917977a0bc461946f18a8214fc60b46ed805a115c21e83ed07e61bd4050845088e70fc41f98bcb05e23192172c5451849062e1f883f317b20bc4638404d87e20fbc79e402b95d60c741f883ef18fe330402f843b05ca00ac623804d192a0b341aa835d17f63294271853f1e65013663f8aeb00be0c7466082e50056311c21d82d90d123a5c3488615009a14f463f805f07da0fcc0c584cd0676028403b418b979a11ca026caeb18fe017c18e8cc105ca00ac19e837907da0fc41d6402b863a330421d85b50b860d8c1b68c950aaa329429f8bcd05860fb41f883ef07e62fac1be8c6705e2245c5e78b21028600ac0c584790dda1bc4008860906822f140264beb87e22b32172cbcd00020014012801d188e2c841b1836d122e32546528c6709c20df41724bcd87e20fcc22c8457179e0bc46334bad887e3ae25cfc3af12b12bd674b847295d70ddc4c0c075062d0c765758c4d13021a443208b9f004e2bac626844b063a046c2da810d0b86089c112851502a6307415c823f02f209324c0caeb189a26041694aeb86ee0c7618e8c4d06da2bac57a830719052bd657a830f19712bd61d7836319310c7618e8981804e2e7a48cc1310bb20ff41bfc8ad0a910c76666831d09c2111c16c868d0dd22604280837f19720da448c8ca89303333418e84e11d4d0dfe2c28cc6863b0c74666844705b21a3437483f107de3264166835517fe138c1ae835f195213fc65c8ccd09c60dfc1cf83a107da0fc428083cb13010c7618e8c9906ba2bae1bf85b507da0fc42e183ef1952155457a8bc515d52bd61f683f107de0e7c5e6431d999a111c16c86870d6213841a18bad19723074666837f0b6a170c2ab8af5073a0c7257ac3ed07de2bd41b4854319512fa60608131073a174c79c83fc975b333419e83c5059e0de422382d909c21a3437483ed07e213fc29e83ac968b1a7c7794921892a1ad435b86a30d1a0bec0018ef2923f110c168491787e20fcc5d646018c021a32487c42b1e7922761f783f3070301c4252830486ff243c44e831d86d2) (ReplayFast.packedGroup 6 0x35860ff89e89abb278c12a88bc9aaf116c1734cfb81b23aa42a34ced804e008c6954ceb8192090266ec4950c15336e1438f6499ab009c0a94b5f96be18da664ccc3199228a2669c8c51f9a27d2666c1eb034533265e284c9198f194c19d4b8988b62e22661c5fd14512f0e5e18cc318391d7e3af871099870cbc20d84190576132a384c12905061c2260ecc0d1451303e630899697ff008c80b900102a52f0e0668bff178616cc15b8653147a252413d8287052a282c5228f5505a92ffe60e864903ba2f0c2d98207181e0adc3298edf10da048c13d8287052a21945ff80df0aca0f3416a8f4f0da61b5433686211ed23bbc5b540fd81fa03da60ecbc30b660adc329827b0c9207745e18287052a265c6078853132a26345ff83cd05aa037c2b286d31e823b2c3368eef1ed1303e60e89268c9319244cb886f03f227aa5e1cc0f132e2f0c4374c7185da02640f64af3873a2bca0afc45b005e31c40af4357875a0d5c1cb4cb995562a1c12389089953176c65449c1807a05d24d6c9ad19d6061c66f49ad833a06146e548b7916e270412389ac996f06640c18cd4995304bc7854ca5866a2b5a64cc04102e5325e66a818719b52f1e2ed812f178d19e609782b30cf215221c4c03f07120bba64ac3d7069a0de2646c287052a282c5228c85879a3d541fe4c83874228f2621c523017e3aaa5e6cdb3030e3542519c5d902620e8420040cd819a28a23afc3a1073e28ca388c8d1147e0e7451a46498c9207ec10388608d3722f40fd88a88c9f193c0af464990a608044c4462f826e310a193c32700820bb22fec75f10d103362d980cd0ca63eec19d84c91789145e4c882bf840e21a2066c2bf181a033446244d5945628440ff824919062792066c51b18ea09ec06d80cc8807088476040db9456095450840cd889a05e406681a10bfa35346b4845b005e100c0ee80db02be01a4324869b14560e7c2ff440388361064265832f0ca1036e1cc80451aea13540ee84c902be191c32c84030142082c09782b301b619fa201cd751aee100c6b8862f0b0a145a066cd7509aa11bc0d18cd702b22f343888069019a28ac5088bc79f9a3fac159471189aa0e643888bc6979b068c20d8419190a320c5e64c858ca2320e0b189f4978f0e6450e812f178d146e28d82db08a5320612488be98eb16cc2e08513090a155a638c6490d3617fa5e3cbc7143a310c19a8a3e98bb04bc62e4bc5978a21a2634cf390801319e46182091085318663081ff040a2622630c98f03f6278a62ec3a11885316e08b80b4989b3cac7688682988717847bf868298670eac19d4c11942207fc4f24c01805a11425f6cced014e348a201c40306752f1e50e820910e12f1610089e4977b029c7834a0587c61672328c651040207fc433465193c608244304517943e082443942bf8b662f1c50282b70b760afc50d8517055e35cc226859f177a35da28bc5b3056e286c6c08d650a2e265c2428a4304aa233a28bcd650b660adc50d8251119d0afe2d982b70b760afc28b844d0b3e1944516437f86fe10025dcc0c902c60902328c44d0b0e2fb46bb4517857e16cc15b85bb1ae60abc3288517143d19466b982af0b660adc20d84370832162c6dc830f06260c246c58d071b4600945dc81a50ca2077410084cb065e219a328c9e303d6358457a8bc50ca12ee6600898f016e060c0fd860d1aaa19345dc8af51ac10afe2d982b70b7636046b2844d0b3e0afc6088a1f090a291c12a88d2857f113c6bc844d1b0a35942d982b70b0a35fc6198485188616146bf8209062633ec01283091af602dc30a8691057d310e50e854306d235f2619cd850b0a35fc2d985c1091e30b61b485589847184c05b4c1d840e2132307c60f0c8d306e2918548983300dc7884c1193362ffc1028ef5143d303e6008867040a214a606ca11040a2642600c2070412263a5ffc99b040e21ca502cbc70b7616cc6c18bff0b3e0adc6df8d75055e28142428d751b82287c50e85890a8636ec1b48db4940b2f1c6c18bff1aea0abc2d982b70b76167c2e38a1f131e08a40cc818319ba355c38e8219140a0a044a04bff889a36fa5fbc09303d92f1e5e38bf697fb21bc5fdc1fd13d52fde2d982b71b0635d45f6c2af14212fae0f584ca97c7004c0284bd9820a044405a4bd5806e0bb223bc47705b12f3619784ca978f134c51445fd864e17f25dcc41b08322ee25e2c68f16792f0e1018a1a977b161c5224bb983d605cc00981c8976b16ec2d98516976307ec514460b888a182a53dc4e514f5126e161849a974b3fa47d04b839e123f8a069c13101a51cae0e7872a8e53110c39444ab888212aa5b5c12b1fa11c767f8871c8e771e2439d44f9879213e20c5c39b03152d9e0118152967b009416c4b3785462ee23b0c0c50ec12cd60138b368dff0a047eb42d582563dca15fc2bf05a905160a286fe8da30a9436846838bc21a0a3c4c1f90f112c5621e8700960b3f4c0c6819b19b52bd602e8497035d2b4e22382d8838b3d940e24acd8a763eba48bc45d08be172a11ac5230469215672a8e4d075e392241ec03f05d520e623282ec905700ec090476182d209023afc20914211bd603d818102fa306a376c12f01ad1abe3af8761086910561cd84148d4f1b2c35a468990560e7441c45f5811612d4191413d827a17d4203463980ce072a317c5b30b76)))) (q (q (ReplayFast.packedGroup 6 0x3d5470b427793f217642d982b71dbe048c1d088c9020e03342e0827708e61dc43b788b11c2e1b5c38987891d9624fa239c9f90bb216cc15b8edf02460e84464810707ca0e0c06684730dfe0a1c14a8a0f13de280c14f80df011202fc7648e168dff17045dc823f052a086c3e188b088e727e42ec85b3056e3b7c09183a1119209ec0838383019a0f341fe86d70da61c4c3368473043a1bfc3c4c3a10bb2306a37fcf5513e111ce2e08bb9047e084c37f82870f5a086c458427793f217642d982b71dbe048c1d088c9020e0e0c06685c11b4609dc3c484731d9622c2464c27b191a25223c5c399073623241a7839288e703341c18649043a16ec2d982770f121e2c45884730a160a542cf421d8b660a1c10e8d8b820a0ae23c5c3a10bb204c41e683fd0dae362c4c682810f15362e0fc8d8b13bd1e2e7aa898c8f131ea40fc878a84ef1e243d2421d897a16ec13a8277029a08740e480191161336e1d585151fb5288e13f862e942f07fc50b49f993f2288a608c9df03fe27ca4fcc5b31f7627e25e2c21904e92ee60a4814d047928d62dd85b307c6168207ec12507fa1b5c36a861b0c4203f406b4a3188ba1222511c383182128060ff893c93f714542ac49f987062f122fec21d04e90e0e1c184c314510e0e1c183350706194c2fe467d8e2619f427a8fc08f83058c3e0471187521c42465c5bb0b820d3c28584f28f6f0b3416487b716b61eaa1c1c383144d22fe27a84f28f83086c11e44f18786285a1c1c8c507060ed427845078b66170428343838706131426384c9019a170427883991d8a17f46ec84350e230d3c1c9838f018e0bb2278c38309e21c443afca11048e27d2388c1310bba27d405f8c688a2f0b34164838e89e3145c06685c102c608f4120814d022e13c22fad027201513c610d82191e1200647b243b1829a0b342788434870717d41c18a270bba23141d883b5873a288a1d8c5170dba0f94771812308021b4c4fa85b3056e12cc14a8287144628b450385291fd90e0e51385f50992145c36e85b309660f942ee83b1146a234451887111402030409882a10a52100436b86d30d7a1b8c1c1833d076a3eec43843b587ca16ec259808b0d5a17e417983b501ba0f0c51c43b1857617742fa84c90a2e1b741d883e50b7612cc46388bf1086232415080c30a4604d4045839b08021ab436b86d305e61af437185f907060ed406e833d0786232a1d8c5dd0bea132428b86dd0b661d7c09884010dae1c4c15b8edf020a3b4c09884010db60f942dd84b313ee27e4431818b0a421ab419e82f3078627ec1d886e7053e0a1c4f846dd9f3a058c36e45f58992145c2d984c5098e03342e08bb90bea3ed47718123020e042415b8cdb144e17743e04cdb85da004c0b28cda8f830f941ca839707320b3420087b3144223144fa886912861b4c21a82a1017e022c1a985f901c228922faca2b144e1f042e08517177216cc26488c51f760e842eb813108021b5c36987130d5617d4769c24f183719947838f91183517d643185f513ed1f063e08a269da30a5415b47c186f6077428b817902be175c2e08bb9118a19944fa47bf8f7e1f0421a4ecb843608fa283c5070aad19f629480c30b76170435e86630cf9145e2618517145130367698e268a2f145c6064ec7888a054a28bc2bb0a2d3b1616682c90f760e3c1ce87b69bb3052c0a48bf6979b37645e64ec39d220e526ecc1911bb119f61c1867d067a084c2794dd982f6376228bc4c30a2d3ae6143898c8a2f145c5144b05960a06647e94eb790e207f44f64e4d9c9a21b2758c9e503fa21a26dcc3db0781126e24d81e69b4736e449344739b46266a1fdc47307f5189e31380f684cb15941324eab9f163f9262ec25518b93a9e75383ac99c306440bd8ce09b7f264450881f713c903366df833701993a9e1a68b5a942706740c2818f1aa9279e50981fd13cd395645e81fd1185393650c81fd13d136fe0668dbf090639260d58b2b034938c670b8a4705aa252a70bc3a11bc7176420048679bc6385c43381f710c1385e4298de3a042080c0fc89e29bc3086476042438192090a6dfc99110d2033426181f913c936e642681f91279368e43981f913dd362e05f861b0e2603640ce8c1a9b0b28fc12789fc934f269c1ff4d839dd20ff2239cee908e5360608283be9aff17042d985569af73b6c06c4a45948a2524669c3cd05063132664c163034931d605f8f6698c308645cd4c0f817e08d2341c5e11e621a0a5fdc5d90cc90e1629083848ccb04c43324bc38bba1002332cfcd074219924f5c65110de13565fd8a1a8933303c6308a1b03ee27aa21bcc1114510c9e46188bd03fe233a130c3a1155906c6291824f0a9103365148bc318ea16cc6648fbb17860c9c0508179019a12cc6bd81a502b213544628a11145604bc14e81ff0bbe02c44f2843703d6058c26989f519a630846918de30a4619843318bad0cf61b9431b82b30932098432681b0886f106c21b8e311a422d9c01186370c7e19343098af5016e378470b81eb1f1d35ee2d98cc91f762f0c19380450b8211bc0d088c5142228ac06d812f0bbe1c545118ceb13ea3c1c19a8a26864f0c9c5144d79869a0eb2193ccc901422f0c0bc80cd086e10642d98fbb0356068c226844f090a0c9c26a8d791ec233926bcc01f02a618fc304868f009600b46fc8ad31c1d) (q (ReplayFast.packedGroup 6 0x95444a476b826e228206dc0db1189062e0c5876a902329dc12388f2901303841e484788eb32044404875892030e543dc418b920209540c54ab9825e035255bc3a115512ad62878556941709f4505416b977205aa53cc9790742226a4c2ca27074223124b2c1b500fa07524afc8ad114304bc09488a08c4f189c13f828312c9189e54e827d1309163e2b280df0c4e163a452c95f048e2292537c1b3051a074a50ac2990b7616cc2cf8a150a123c2247ac8f5048e29e24b1c08303b51fa61cc89628ed71fa43b54a6d99de029c6924a6b9ed219cc36d82d491333dd416a48018532076a33ac0cd0cea076c14680cd100219d444c84bd09ae06ac0ea8be303990586017816094d33e7c3694a57851a076a529c5cf0742363a522c107080d258e3d887b887c316ec2d983e0913303344b185b3147622624b1c5b3019a28ec4b1496d878e25b24fcc137080119d64fc8801019a020433a81ab002e014233acba10b821d840d581a5006a19d21bfc5d90a420e6c1bf43d587aa16724fcc0cd0b6627e451dc293056d287e2dd85c1051a195610c865504e927e626b89f8942b0a645da4a0f805e355a502c7cd03fa1ff2501c1fd11f127f61468a5293f322644b1c80112c5279e4b18899963a22624b1c88910fe07fc43a493f908e242410088d692473b7c0838240922729840fe88869133298c0fe8aaa912b22641248894920b23ac12488e09203062c124875291b7008c7634801866e236a3f4c801048e1fa247dc3cd1d5506e60dc807291bb039474542b38bbe0aca46dc0cd109a075424f832f0ea2132c23381a490130e8440448d98bb60aca431c96f151e0a0455e484d810603323d2c27f12c51ab63d288630d5a21341cd891290c71e9437f8af310c51e963d286ad109a0e6c47d81ff11b11ab61d0839f0d591e9637f8863073a1e92469c1ff14dd232e2ec85db1571232671484d31c4d157e00f855e8cf3176c33c48bf888630023ddcd6f1c521eec6fe48ad826e04ac09888988ec31d8400d400f88b6003a448cacd0f7121be2268a3090d7113c518486588ca0ba2048c10718b5010e04880c50085218e43189228e9f10643a74863920207fc46e486183fe295a426c91d0fba23f2421c97307922ada3eec1ff11b51f0e483825515b11eee2228f608f73241451d47b18a2e3b0a3d7c8fd024a25ba3d6c14b03a91e9653581ff15691af635e8aa88d5b1ab453446bd8d7a2b5a3c5c5db0bbe2b723c4c97b0edf07fc4a9475794ca07fc56e47518b9216ec2e385b3122e28c43a7c41b09951c4e22184508ceb17242dd85c70b6619d237fcaf7157607fc53646bd83fe2982356caef03fe2aca33ec06500c6048201dc03b05d919d678c81768ccb08645cd8655821e08fa278c3d707750e0e1e480e10e590d4e1e68d8316d5098e09580df178619d4131421d849e08720c5c757049e1f72066c0cd03160d4c27883828a17011406a44f1890e12fc25e850708e71ed43d9843487070e0c2d98fbb08e50e0e1c184f113c913ce22e848a89e321a40fc899089ab3ac45084473870636fa1a9c9f914510d460a481a286470d4c279427793be07f44314235884a10ac265418b831608d419a8a1107063ac211ac65303172314515818b03cf1464191418b84ee27e41c180cd031628f43dc87bb097a13044588a2f07d6286409782550bb629044f485bb0966251c14182b30cfe1a0433d86630caa079c4fe80bf0a4608d459b8fed042603740708a09146e09e40e4807106a20f0a0f3c08d0b7612cc2e0821b1d9608f405e810f02b22cdc0f380df035a09e4504418b84ee27e4066818b04aa409c50d8473143d105611f823d018a05ca0c5c3a104ee062c4fc8337082911ce1d085d9026216ec2e087af0f62250445883cd0436142c1fe88cb09e61b5c50a833d0d7a3cea20aca4514350c8e2dd85b3140909de2d98fbb0317062c434421d8262385c456878883170e0c10e84730cca3934098886702f227e406684b309aa13044f3808b1c2e1b5c36987130d560c8c0c585f504ee1e240fe89f283170e0c3328e4d026227e426a84c113ce385c36985d909660e8435682f301160f9406685bb0b822ee420a825513c61ec415188b11d9602f408780c90bf228540c5833d076613c220ac5c117720e0c3328e4d026227e426a83a10bb2033420a81fd0f5222c476580bd18d110562e08bb90262385c36b87130b761ec44588ecb0436032450a818b082a0cf445f46659caa210a239ceb7143909de0988e170dae0e842ec87a90f4a277c45886650cfa057a10ec9f9070603342d98277148621c44688a3f026a0adc13d894b043a0a545068a471eaa38c213bc9f9070603342d984b30b8209dc51e886d13d21ee43dd88cd098204b415188b1145e0fac76f82b7020e251c10e82951412290406f85cf0aca3b2c4fe80bf0a46239a13bc9f9070603342d985c10bb23b7c15b8123020e09ec13b88cf0e9e1d4444888b1043a0a543c588c1190a234a13bc5b3056e09ec76f81230bb20f944fc8383019a17041d0827710de218442684c10546087414a886b10ca21cc04680df0aca0f341fe872d0da602fc7cf886284ef0e842d982b704f63b7c08381230bb227e41c180cd119209dc12786ff127e087414a89f108e6280a37fc5d90742232413d85c1177208fc37f8287043622c43b887ad08e7) (ReplayFast.packedGroup 6 0x213c7668ca30c761bbc53d8e99196529ee2228c2f02b60c5453d8b4c864308b46158c2f02b60a9c155832117ca30247ff8cad18ee2d34011884f061e328a190c22d185601ec15382ab04be077c4f0422d971e01ec08581130232047460a817d045a089c6598449185e056c0a886370cb60c8405c8363191d30d601284431eba3cfa53dc05f092a3cfc7a4863f0c2601e4140836514f6323a12cc22d04b130be8048b8e984f0fc47c14c23891a3cd2601c425083a12325fec28d03a12fbe15080bf0c51197632e807a97bb043c13a4bcf8bde0ada5ccc5f3056d17f62ba85fc96f30a5c78b4b578a62157210ac0b904292a0605c8a8096ab11fc2428434967f032c09048a58852108424445f5914a17d2586c443087a111c7414a7f8846106c24449e382963ac243bcacd104a306a2f8c2ab0be2130c2e5464b8a6208fa13bc8b109b508361d5855a82b721dc6278b79088a09dc0ad81d313c608345f78bdd092e192c03d8c03045a054431b82270c9a196c62a81af001a0c824f1c15b04ee11d603a81d486330c9460c415b96f211d459f89e3014e2c3443b815b05560a9c6048c35189e125403d88db13e618dc26986430d2631245c482f9185e0c6460c49e393c621de03d817b16f1056e03d82a9054a2d540fc81f703f6056c53f833710ed2d5615582a7181230d46278475167e12544f1820116f227ce222845511b5278e23a8b3f05560a9c6048c35189e2de446d802312c3308c31f46fd8c2a1bf474c447580f62de40bd8a4f184e313c22281510c761bbc15582a7181230d424a847484ef300c4f18b5504ee258419b89f292c3300c4b089e293e7300c4f182a903fe17264ff8247119d09de2e482ab054a194413b8fe717f9278e03d82a705520aac15289e313e6192c11681c717de10ac10f427785520aac75b824904ed2d5615582a51b7d229615688a49643154478e4849825e04cc424440f9732103c8048311188d2c661f883f31ee5103e2079009188d103e5ab8b21163205e4207833700a605ec01a8bce881f2c64207844f02f2122c231817b179d2c666608c4716320c1c63f4b199f0e2d5401181530c7e18ec30986ef00be0fb41f9807701420cec58c8cbc99832d54011844b1ebd2d5e5aa80231f1633042248b5718fe063c0a9863f0d1e0c1c16c8c468e033e543804b579f1633042248b55031e017c0118b569f17063c7b18377188d3e1e2228cbc8823112420887a0869313841a4464f8c9e06ba5afcb5f02a51bae1e6812b0dd53dfe0838ede9efb14bc1c745118a22141421a48b9825622e27b9c46105d1039e073801a89e303a42bd827485ff0bfc2784f5981d23d622b9c5730aee10d27b5c4490b121e827b3c3e707ca2b427b2c45f0a6610d2001c3eb07ce000a34fc0251e721a7c16c4f339e9e3ccc1e740038d2e17ec351868705ee000c16c4f3987d60f9c79c4b4f96960d745a74f5587ce0fa427083428d4f0f9c1f484e1079e1a9c1a143cf87ce0f941e74ed987ce0fa42708ed91de50f3e2c283ce9db33b641a14f4f87d60f9c24a82f49e830fac1f49010975b2eb45b04f3980be0bda799c6930d913cc61f283eb15893cae08383909e4700b4170421589ca085278bc5e9056d3c4624a82fa8d0704dc3414f0b855214c42e542378a3a170411b815903e511b6020846c9deb120423d84349d0f3a1c0bb446d88da0bb2778c53707293bbe1668f2e9dd309c47d14edd8846106c2464edb88923fe236cc0df0db23da276bc013012a05d475244ed8a66172c276839689d33c44230803b00823a92273c4e909ce172a60bc2831011305660b8c1502413b4e296852b08690e16060839f07093b462f1859c8deb0aa412686f516e10e2e1c5803f05dd3b2e29783949d9311a42e54ec7922e1222762cf9903e613244324ec39fd2006c797803503e5372e0bd818d1b953ac60a481f49d570b2c16383169cab17041204e4d8346118c2444e318f661ed400d4e17884a00ea6d1c03700a5363e2dd85af09b5360e28c8d5787c61692675c2990b493386240847b1dcd326623e84831dcd0026004831c8953029c2548048992f11842454937831e236a494c929126e07fc496486385263bf2313c62710c532362ee85d3157d321656d8aa9050625e2233c49f08cd232e2eb88ca990317a476847c18a6a1f02607c24f181d316e0108ad2983714ec675482588da326218dc3eb06350b761f582dc80230b0400847699f563e92344c5d907f90e6e1cd86890ed10e6e1cd8763073e20921cdc3a107361aba600c03700a92fae22e844f09152f4605881da976b005402a44cb88ba132a57bcaf7176a298c0fb8aaa976b07ec1028a58966f16ec2e08397163b043c1df468b8d961a2a58ac0930169286e76e8e26919323244e54a13937a273412a88b288cf119c5f544fb882613ea4c7c98f115209544cc48a1931626544548f07133101860308bd08fff228450d47d58296074a254c4a9029d1f265098ce1192d1e8627085008f2b1e543d087ff03f61f223d0c20503ee1f523cac7a10f1e07fc3ca4af7934226f40ff89ca8a1316ec2d9859f176a14244584af3939a27241d088b295df020c4004a7780ba40524afc4431b190556010815516291ebe4af87ae8beb17d44614a0b95ba092454348a58bea32044684895912a22923d7c8ad0f5d22865058948912b))) (q (q (ReplayFast.packedGroup 6 0xabc71c83b302f201246c381ab0912133466e8e3e828b007c222845502a5012602481ab0765012629e83b3055e0b1c2438d871bfa068c38d8e35058e0abc678801f076605e40a7863d0cd60124061825b04563a22024c3b302f20b1c1578cf1003e053c31f86090c6e196c32682c91c6e00b41668e3b059638e43148049095208240fe8d270f7a05140e78de68c53091c10a82211bd90ece16382af19e21e640c78d86855f005c00c8e31055e1ff414983b312c61d0a1d9c2af0ffa030c3e68201195a203a157c76502f20ecc7b18d7d055e35ba1d9c76502f20ecc7b182c919b23654681802d014e1c4c6da43b38e5220d413d876502f20b2c16687b51ec6020c66c8d9f1b521d0c3bc83b30c511ca639487788eab0b2c1668d9f075e36a2394c72919b23c043b2472981be09ec3b28179059618a43a18c230e523d8c6cf805f0ea91ca60418f631a0518a6094876502f218a41658209014e3d8c4078d9f1b6a0ccc24a872910160d4e2e983528ecb1e6410182050e860cdc407475d840607e406187cc8eab009403b86150d220b4a38dc27b055e2f3c3fe46dd843208f411d85b917b918a6010802719b113e62dc85af0ab1058622d8160852f16e42cf41d18a321692069c77f09f21e1a061c0c305761ff2061c7790ffa0a5c3a183c510621ed406181d11ede330416482cd10c618a441087f90fd620ec045829f01be2d6c656882f1082177406946298c52218c14987550fca1b74656871a8eab049c16a8a6b0daa06b431081d70ea701d407c46299ede1f6c36e8cad0f21074606187b51ede1d0c09383c519820b2c16682a1017e0a4c431862903a21fbc3f983eb01160b5436985f901ba03843f883c30b5e28ea0e8c0bf0542049c1e28cc101be0a040e8881b0ba61d4c39680a306a51d4e1d0839d103e1e7440b41d181be02fc150812707d6022c2fc81030c3e19cc07c8f6900ea06b40e846298526049c41087f910760fac04580df17de1b7c77b8b991081030e3a18cc10186022c3ae40c3998218a43da8f6f0e86049c1e280c30eda1d4c3aa85650502037c1498863195a0adc3b287670b6229a477b40c3998218a47b780c301be1d52314c3eb0eb9030e06186df0eda218c16a876481870a840938629017a030c218841f085a109c16482cd0d5e0e5c2d88a3a9847005c00c8e30906b0b2c16687ed1eb2201a418cc810ff91d1637385230a421cfc5ad8744852f0a5c3a1479d875236fa27cce0110750a5e3fe8eab00ea0064042877909f2194c418879d19820a5c19d47f5858e0b3428a8378852f1fd440a82970a1a16923cecf6f055610c421682c7059a15fc2be877f081e1e7426185f31e6a1fd42a584b106f120c673b81cf1d051fd620f84270be6308a3cec1270f3a03e43c8c791040e1fd23cec6210daa0b5438dc79d040e20da27cc8630dba049c7b78075198220c438d87ef0fb6022c27c8c810ff113e61f282d50daa1b7c31084f904f639dc3aa87f101c22fba27ccb6b09f2378a38dc8990e360f2464082931cee20d238dc0df0e36173451d48318dba049c7b780751982206c3f987e507d6022c14f80df190220ec41880f90c3e17e405f87649d6317bc51d4e8385960b347d583bb022216ec74e4e7785960b347d583bb020a16bc15c4e01879220d25bfc2cb059a2dfa6f1c7f101ba3eaa6e5c1091dd920c616582cd147616bc1dd877f8efe0f2c1e688308eff1e041e3877e9b7f14bc28b4d7b835a29aa6b9c2190451355628c83789983132416482cb013a0ca265ec2c90596130419445a7813a169a659c531047e041c77142778832109423d82768ccf04c45298667181d32b61498b9884c3098447c4ca390d2080c5084c8f84062aa2641c4910e1131fe4e489b5125e29ac4e74c77939626f4104885890733ea441c81f298ab0cbc2364c4f8432192a624cd7320123802623cc471112080c5554c47840a081c43f4c2f83f621d2615c07b030605ec5b8479f8526076a3c9ccd3125d06e607281b8882704ac1e489a685f71a4c35882fb08260d0a3c6c79f0f1a07fc3c9476987ae1da25fec3a1017e093c7e2484b99a6212a5fcc0cd109d2f960d98bfc9767144c2294b6d821216cc74e4b57836a02040ea455d8b8216cc2ae45e98bde2d5a215cc83119d066e2f48b6c832314bc1c941878322066c0c34191885606446aa442b8306061a176c42b05d9061e0c88d4d030e35ca0c8c1911b9519d62618674971f076c03381d2969b06347b141af804a017403b860d0c2a193434881af08160b62178c8251d1a3bac76082f094f70e7c0608d7b0709213e04981f28e1b387438c45bf826a378a190c0cd09b50c564c88869008e2312121c53b04850bb60db8720850b1204769425f884a1074244425982ea3c3c01c8e9c845b0c9417641d982c607ca07cc0df050203e208ece7709a639e2089c07b02320474085811303b22fe45d98c8f045a328c12c8c2b044a2e3c60a8cb302fa3dac22482850e1909660ec822117f108b6617830f02b507665c7822d0642213c12c8c2f02b60c540ec4259845a30ac4278be504be01ec08c85bf023a16dc08581130b46096460a484f845a30ac617815b00f60a9c1558c0918ee213c0118b4d195a11140bd81510c761bbc18a8ca30b163a7a427c2ab054e302463b8cad092a213a015c05f0055213e1168c2b088a) (ReplayFast.packedGroup 6 0x1cc424d86f68023001c29886650eca313c05e829d00c20e0c4fc80070432313c05e812f00c21b5c30d8771051a004411485510a1606aa046c08d01ea0b1e12387de811b03d41238251011a001c10c821702c61e62046c2c7011a021c0038019085a0b24165808901161f3c6278219067d023600382c70a62021c17185eb197a0e14046837b0f350e1600385eb0f1e0dee243831f8a2a155a171c2c7010e001c00c842d05920b2c18f873d189e0864171833f821e0ca4198c5bb143e3d4218fc32f0f9a0b8e04681ff10390b1e3e28089011a1cfc19787e0857b14c4120419d9f6a001a07ac7fd050e2f3c00340e383fe1f3206cc2a30951012e2b882911e41001e40980071016012c3ad82c9059a2d6c2ec80610fbe02fc127813118d1012e00380f5058e0b341d683e31aa9001e00380f50bce0f7c40282c9059a0e9c7958406800f1d6c07a800707b2201a003c0f50a32030429083e900c20b24165837b000e012c1fe8831053a176c12a8ca901b229ec13d86190c3619840ce85e707be0f842d085610ae21b9407185f9010e0c7c19487ef04fa1dea071c0e101c506763c087130e8e03841ee85f88097001c07a86310bda030429083e90afe01842ed812f01b233ec53d87150c32186c30e843b08ae1aec79d833f0f421c0c38286e91d2e012c22b829d055a0af437d817906621ccc31985670dca12e4401404b8bb60a7429083e9057a134437385670e66105a003c37b0a420fa407a857f00c20af431486190c3a1aec38b8f3b070a0cfc0168689014218c42f6829d0bb6151c2a4819d0876115c17185010e061c2c38286091d2e012c37d8007096a18cc2b386e68d131aec79d833f070a0184290857f0d5e176c12a85470a92067421d85010e0a3a5c1cf86fa8c530dec07a80c10c521a24357c0c30ffa0a5477e82950e8e1f4c5cc8201106d1a2603082550dd918a603080f5018218c437685ed8c5203d21bdc0f50a3203041bd83f5075a17b2318c2550c533bec3fe45ed8262018416382cd00920de402283c501aa12de79b868888ab0a7c15187c681c703740718777173631841098c0f0ee90b8e21d863105c50f661ec8b7e87fb0494096873683b3024c0ec433199820cc43ca422b87d20f9c41140f581ea08ac40543dd81160224314422b84560cd41998455101e0e7e1048742845700641158335010908ae16382cb07ba0c5a07ac75b102a1abc09e80f504561ff425b883300c20f342e9812b07fa1b5431086d70c360b2416685170fe217b406b8be9017e0e7a2f6c287049e35cc3f1451785023c9225bc061079a174c09583fd0daa188416582cd07ae3eac1dd80dd020a16bc28b80f6845701841e685d302560ff436a862105960b34669825510663d6479387f681eb01841e685d302560ff436a86210862107c2168427182e202406187fd04f603d43eb87bf1f9e1d2c1008cad107d03d603083cd0ba604ac1fe86d70c3603d43ef80bf049e035a07ac5d3079a0384030812b07fa1b543108c17018620242b187fd04f612dc36d80f50dae186c16482cd04562d6c65685ed0182029c06a45ed905208042f646db80c204ac1fe86df07ca1ea415180890e5a2fbc06087b6896f12dc7e78b990e9112de03085d307fa1b6c1f282c9059a3f3c39e82a3096e1d12357c74d0f0a1abc30d86d714651abe16482cd0d5e2d6c39483f500c21df40608fc5008a0eb4024472984aa030c3fe87290e6e1d547e747298ee61ca43aac2930ee11ca65cc82010f051abe357824f0ee91abe098806101ae02fc3ba45ed85920b343e28b5b0fa1145e13d82b8895312ec473439f90462d6c3f1413d86de0044030c2c705920b2c1668399095204f45ad8517072236fc2d885b9020e101c1dd83790a32089c06980611bfe40246b8434b8bda101a09ec4a907321ca41cf8827027a1ff42168427083e10c435782c705960b343be83790fea20b428c8227044a095441782831bde37c46f48df51aca0d2c6f9439f89520e643fa875b073e204a394c755100912a625488050eaa1ca23b2c5e10baa20ea3aac39d0eb51ca61ee880a8e270a7415180c30fa519ae0ed81d505120732314c81b19821f4a254c3991b7e0f743ad880b0742204a22ac8630ff90ece2f1850f0b3d05f60be8f628697009c225834a81e303c4713434b965e2e7a169c18d0306354212dc44b19a9085e298823c83170fa41f3834a828f0504011805f1e19018615c818a8057174c1c140118766004468182cb1b3e096c0308005062636c43aa802b124236d2030c3b30022340c12d83131b621d541658d9f05a61a1c34986b1005600347888db480570b346d482cb1b3e1d545cf83491ac608946db401185960ecc6cf805f04b600941668da905a61a1c34886b10c2a01dc03c8127002236c40158b9f1afa08846b14011804a0b2c6cf82d30d1a1ba4343805f059236541668da9078a0dd46db844709c214040088d63044235f42c38db48023138428086b10d26196c0a380b912b2085c7fd80111602018436c43b3a012096e00b80191c620b1c6c3825b076606343cc43b3858e37f212dc2c71bfa0b1c12d8d86855f008c24a89f3041202da12dc2c71c7e05e416382cb1c720b2471b8049083e109c24a84450c16054426684d30c6e38f4321848903421c6c6e98e3517120a4c0ff87fc8093107c16384270596)) (q (ReplayFast.packedGroup 6 0x123a026c04d0b86118c36f81a106aa122416bcfdd05ad0d560bc83ed07e2133424387b919622c6c5c98145092a125c1aa46df809a16d42e189fb11c51b6e0c78144809b11341e2841d089e0132363c46309151a2656d868912190c1648783048d73236c75a86768b17162c74f86b90b7919e61e389328bff0df42ff42d787da0fbc00c82d707920f1c4bf460380463b6a228c0a708a10d26788800d069116f661c889d17c10b062da85bd078a16741f683f105820d8c1b68c9f19620df430186c685830504222836d0b6a16f41e2859d07da0fc41608cb506c61b1c650837d0c07180c1e38aca8c070fc41f78ac885830b041f785850d8e2f2c22d83631922138456a8679113a2f9c24b86028d8f0fb41f883ef0d8e2bb457883c913051b1e1f68adb073a2432271c4e109c62e3448a8b6e8d7706047b046af8c82096a300c60112fd1a261ce8ace8d0b111c575467998f60ebc648404d809a0de2332c3e30a1a26ba330c5110ab118063d289688af7140431642b984fe313206cc0d90caa08fc2d782b8894b111c2c286011de508ae25280e303f212940bc822a894b1e5c00a81490d31109e1a6839084571ce4071822b03ee109a01fc03f105503a6074857b051a2f120e4c071094a072232ec0a7003e258449b465787a20e9c20381070c2d18c6231814908a91196251843484ef11947644007800e09da316c0071f5918a60038a14850b001c14242ed800e0bb230ec00716a9144600385108ae7001c2b94619800e3d92073c00701cd18260038ec28be3001c64c45ed800e33822c7c0071da5159e0038f5a8ac3001c77a4509800e14220b5c00702d5152600388dc8a8f001c3b04527800e2e92292c0071fb114660038b828a17001c4a64501800e3c2225dc0071f1912e60038f56895b001c458449b800e1c8223cc0071dcd11d60038e8e88e7001c7484457800e3a2a00dc007003510d6003843488ab001c2a584a30a2110c62c284ac885f0754066442d89c63b6a213c13d05261d021bdc12b06f50d4e095835288430a4439342e38a560b8a20fc5e113f10ff6342865c87f715bc6dc43e1888e2cf21efc13710910f761f685f087b3178464640c380ce030a1cfc00703ba038c797439b8542310a1c2c2810b1d0e0e09589a686f7174c47d433f804629da19cc2ad11290cc612a867885c7109438842cd949e1caa092c12514a50b261238bc6827b1f5409e42c7858e1fec0fb80e2858f038c0ee878c829b05340a482168573041c15c422b8e76038e3e5814902962fdc07141cd829a05241218433084210bc21482170735038e3e581cd01c60cec0a4814b1385073604e84c913c5067621081490852068c245413d88661084217842908e5038e3e58dd91fd205240a589c303da04242d98fd5002a10840a483ab146201443e481a70f2d03662dc85b1050e362c13a40d386ee0d8c73a408d88c6068478d406181620126759808480332b6c4bc83cb15a1005e00385750af23bd2008c0c90a760d5c56640078022001c19a880a8023005c04640078f6a001c0088eb10ff900460088017873e005a008c007058e0184008862f04f6258a00bc0170092001c00c880f0bd6069479a8e888033001c0698017803201243cc880f0e86001c2f58017084e05d47948fbb0ffa07dc3e64049901e0b3402483370f32080c3a140c3839e3ba2024c0070ffa17bc06180491e5a3dfc15e40498092001c069c487101d01260d580070ffa005c7da805080331d743cc40118eb60124008879904a206743fe40118092004400c8339101d006602480071f6a1ff4123822b0fbe0364071401180c2012400880070862034c00c821f059204c45e186d50c423ed43fe8247027a1f6c3d5822904f60a643f5877501be0f3423c4019809206743fe82510f3201240698011045606743fe812f101601840038019085a308c0d18163039a1c6c0ff87c712c60a643ec877301be0f3423a83fa81a701240ce80d30ffa09443cc82cd800e1454298880f0bd6121c2ab42c98092001c3f28247058f3ed43fe422b8092001c7da87fd048e005c02a822b034a0b1c1648cc90fce0b2e2f58f348593001c00b842702ee14c409e85570bd6203a163c22b0092001c7da87fd048e005c02a87df1992038a115c01700aa01240038fb50ffa091c02284870342203c11585df00c204bc00387df10160af420080bd0dae186c55c422b866a012207ac5e31569012600b841f084e014402480f51e5a1e64128824b0ffa08ac24587c88457001c2f58edf020e0af43ef40f58092030c12887988093005c02880490186091c3ef80d982c6068a024c061002e014400882c9059a11540698b5b0fda1d0c3e6880501b204b404483e9018217e43698049101610042e98a0519022052024c06100920eac00340d981be1de2069c2c7011b1ff400385ef14761ed2008c0f5048e1f7c0038531011a03d4128829d059a0b2c7ac82c9189e086433280bd022e085c3cc81630022034c3b2822b06520362115c007189e043c10c8019085a0cc206cc0611032206c1c1877a81a7001c2988cda8023001c29880f504a202343cc8cdb04ba20d400385310cca1d9410c821702c6056462780bd059a0b2c7ac82c916b608ac097829d04ba004441387d30e6a20ec25d85630f02034c07082830bf218ac31680d90e3e1b1c32b85250a4e) (ReplayFast.packedGroup 6 0x34f41d780ee827318ec377863708920b0c0a08495095e16141888d0f1a76116c4c0405b80b60c442248d2f0cd234b202dc44905e6008c02f81530c6e18f434986e900b6150c42a8f111cad016e27f850309c2393c2c28e50809b003c02d836306e60db42a58179060e01342a18e651cce39742c283110822008c09c404d809a0c4409cc4491a6a34dc6998585007e3fdc3d0404d8892008c0a98edb0c7a18ec27086e90dde397c0268e6081df13841be8342815339c473c8d4709c2150c301405b801e0d8c1bb837306da152c0d08179183202a402d8e6b1cf6376c739830d1a923a040c488da81530c1c725405b86c60ddc02d83071cc5016e1bb836d00b60c1c734405b801e05041bb854b034205e41be80ef088a0c1c6ea8c89005e116c1888d390046236c5af86370c7a07940f185fb0c86016c1738161046202a2077c3071cd9003e1bb800f01de0c1c6d340ef86e6003c07783071b4103be60c800f01de0c1c6c840ef86c6003c07783071b3903be1b6800f01de0c1c6cf40ef8a96003c18881a102f2150c1be830709c2353c67f8da509561c0c38587070c861ac430986ef171200161a380050861003e188800e819f116c1a4400f86c60dcc1b6854b03423064067800f1a06341467b8d0119fa0df41d784e101dd003e067836306e60db42a581a102f2306409c800f1b2a36646c98543092a13842558e9b0ced003e0078dad1b52125422085850a86162c387400f89c20ac46da8d51092a110400742b189c20ebc2a1837d0d0a3b541a14139858636c46cb8dab1aa636ec1be84e10286116c24a84410c6618d420b85b50c1a191435b8b89000a0d1a077c3430d661a542ff40cf86c60ddc1b9836d0a9606840bc8c191b3636f46d78d0b1ab236dc1d7837d0d0a342c02f8dc11e22003435486a50c1a1bcc30286b71d9e2e241a2800584020012054c2dd019e02a407783f7056204e2342c3af0816103433b8e950685003634986b11e2200341a2467d910a07f455246698b0a40640a8465b88e60e42318c24911f1172e2e285b70ab100c611581a100a22f8c018860903da170422e886b093e0eac2888fda85a70b4c6b7817b1b8d171e10281fb14b9170e4e389c9073a22ca0fbc87510fe07dc42c454b8a96015a2dec573078116d624a82c30882138475f8ece8b1719a42814589854e005c08d454b80aa005401a833717d618b424780b31dc62bda2a0c05f063d0d26220849505860ebc27086e1082e1a8c35b834889f7149400d8f3d00fe1306073830100e50f1e1e683c712ed026e22784c1060e0cbc194809b00a5130626084f285ff00745834097812e023c19d42198c321ec206cc219050e03620dfc34d05fd03960df80e51eda3a72276c03d007204520d8c3a10bb206c47548bfc89d701b408a44e78aca0a043754465854a32cc1f883ed08c900fe22281508013002401f44e3801218c213bc00904ed12ee0048b3e896300242584497801213b222ac0091d8d10fe004867c88270024273440f80123a1a1f9c0091df10fc60048f0a87df002448b43ed801213aa1b8c00909750d560048eac863b002478c42e580121c72166c0090a95085600482cc8243002475d411f80123a8208dc0090b9504560048120821b002424f8454800b00340028076809b161427d84ae8013085400483ed07e20eb4026400985ca0022026c04d023e046c0868115182a2d345c940098012103c2da85c3185908561f883ed042a1ee2162c2830d0508561cc86de809b08545be82c51686013462c8009081e0fb41f98449063a0cec18484cd1872314c79f8ee11d9d0c761628b430046013462c8449063a02848098ecc863f3cfc0119012809b14541f883ed0f72013218ec05f00ba16f2172c00906ea103a16bc18f0abd0b160048313081d0386070841285832a941ce88f8842b0024187840e83130b142ff404d8012103c1b383711881002616b8377009a002418e818916ea301c21f86ba8313013416b800906de085418e83ed07e2062416042d7842a0fb41f883ad009a0c74172821507da1502160c7b906a9085602685b50b860c7a046c03503420152026c08d06da0132046c04d07da0b5c1f883ad0a7a0dbc1608c5906ba30f42708b7d089213fc38187070cb61bbc04682211852162c629408d980e046c2e1823f17e60234378821485af01341b782c118b20d7461e84e1180e0fb41f78b1116fa007c224819305ae054c2bf85890c7a229c61486e9044213fc5f9824f15010b5e00f819308210b0616082d709c6111c02683ed07e20eb429e84ff088e3c4a16bc04d06de2eaa160c44b1ec20634026836f184a0d7460984e107da0fc41d6853d0d0a2dd2026c11f02360fb41f8810d022a0b043dc804d18290b0624b82d7090e060e19b8056809b060c02685c3023609041f883ed0f7216d40868edf049a05e41aa41838b6a04342e1811b009a2c6408f83ed07e204542ac87b918ca2f2c60a8cb503062e4c2248f610582310224bc04d023e16d40868edf0b86046c12083ed07e2045436f87b9164630521aac49717250b5e1aa817905ae013408f85c703e616d40868edf07da0fc41f986df0d5a2e4c19d80a101622d44011833f029e2f9c31f889d0c2602dc63d46df8b6a170c4fd449786ee3d8c6204355809a047c2e381f30b6a043476f8af685af01342e181a305ae))))) (q (q (q (ReplayFast.packedGroup 6 0x754400828d035a1bd4459825513790d1e0c1848f00ae300419a83230f722bcc18e8183058e300428d8577030e076c0ea88011fde3c6c14685f7036e11ac1a382fa8a2713cc247851308591c56111864a85732aac56f8ad705722a5a389c3cd12d11c465bb84988e0b3ee438246fb8c121bea387c8a1063a2f32383c1ff133a091c45547038e062712382c60915ed1c0e0ff89a28e030a0c54646198c32284237dc9e51762264237bcfc918191bd649c89d913ba29ac4dc46f38a0207ca23ac4751f96395430443c7878e284a378c6230a4d01ee77f807a8ddb3f2c39140f19ade03c46fe46e58462159a2c4c5eb0b1118b67f4862c8c531bac31442ed88360bb22bbc1790dc91466375851889371bac24d44af8bae12ba0dfc12b1d0903962bb81be8137026c0024095812a0392375cdd9045501ee0ac807a8dcf008438046e5854a1bd236cc2810db11b865dc801a84a7094c4c745cf975e06ec1d844df866e08ac26f400d801a35da0fbc1f703f2080c52c44a9957a2aec2e787af11fa2acc52d8abb151e2ac44b78abd0a42030415184a88b7b008c5a343c387860d7c2de45679772159a36fc399120105ee6e6817b1ae9183630689c90d0626f2330c47b0bd60a1433046bb925e273c14189bc8aaf17ac2ab459380aa00dc2c946038c06240a19cc339117512a62b284a88d732b6c4bc8aa9190625e47b48a948d6711cc1c945a384fa2a6a26fc4ad09bd0d9e2f285a306ce3c82356c46d08c2306c1744685816602b408a46778436085a17dc2fb0235001e2f5800686f70a041bd4669918a27d463a8a268ca3193466b81851a9919360bd818f031a337a322cd6702f6370a321c4ed02e518d61d6835d16b518ce1cc8acd076918c6673818f1add12a606f84a88c3328b41418942882316e420843b5918a0ed451344bf9c0640246ba425384a6287412888d084a7094c12b88c2863b261451540d3897a12fc069407b80f60c722c1ca110c5e289a1e3c58311f2094c485401980320f1c4bf83c915a918364e789c9079a24ba1dec0e707791816087807308e9180e4e2824b150517fe45a89bf048e26aa2dac9d311760e744ed44bb86aa12ea2c9cfb90fd116067e585808b170e8448c458384ae094455645819f72159a2bcc4a3023515d62f580071fc2136c2ab84bd0a21090e3dc832308da090a0cfcdb3033e336229bc537121618c4472453989de08a229bd02f048e0954544453591fa2adc55d4509817e3fd47e644df894e10d2257c5d90b9e2be223bc4470896257c6e042b1889a164c22a427984f215d415844318346118c207442d8b8216cc2ac44178a76151a186c2a702360486090830c8823129c30c43f78b8a0464480811287830f344b643b389460eca1ddc5e509b5032e00980ca876709c40e342498b2a09221d7c03902e90e36009860886fb26f44e7879313910d264de862f13910d1e7de8efe868b130c0ee80e3055617ac2c7811a8673091c4d843238732224218dc31d02e90c362ba843485f7309c29b843485bb29f45568fbf11f10b26098884485870e3408a42c1880a0e9c25d42b18af210d2157c85d062d0a3e2b983228493166c08d423387c60c5a118c5390a6a10d20f2c0e70781078e250811a83130b0455441619d820eb20a3caab150e2b741648908828717c42d1409f80d6027a0a0c4570a4a01ca07ac3b30b7203d209cc0650109049e09e85e50a12136a086c5b90b5e155a077c03708da20e2076c43d08ed034e2888d7e819f11e42ce40bb821a1442057cfb117c602ba05bc8791116092443f40a9854e0a3c13885f707dd01e67da8fb3091d016e2b983ba809b00cc028403f867225a2007c2931f9d00360bd8dce800b30642a58179001e0014188830f060e0db41bb83631c56383c6bb8e331a4a388c70d8e2f06fa236c1d7800d0c6d0016007854b034205e460c8307000a0c44187803f1a9a35a46b88d750286116c1b183491ad900fe224836d06c600fc7108e291a4638b470684e1075e0df40118343176e054a01fc141007e343468b8d1b019e347a01fc4950046236c4f986370c7e18ec32186130dde02dc38782011c162e246e4400586e600fc7038d6b1b8a0c44224802f08b60db41b18d191c32384c708802311b60df42708b5f0c6e18fc31d86b10c261bbc002403f860e3852018c37306c6387a007c04d001e0ddc1b9836d0a9606840bc8c19006200fc72d8e7f01a63a04188837d075e352c342802300be054c17d8636807f0d8c1bb8373092a00fc7298e5906221ae4698403f86c60ddc1b9836d007e18dc03c802300b501e603c83111a8a34fc1be83af001901e61888d4880b7111424a803f0c761bbc257863f0c2618dc34986430c16017c2a08f1100f208041e58b891bb500c6026800f06c60dcc1b6854b034205e460c844900b603bc011805f02a618dc31f863b0c9a190c30986ef00f201dc09380a1015212544f982af1d323d2c38784cd04020cec57a8b890ca600c436c8dd113fa1942054c05f004611240a9863f0c2601dc03c81270c6e1a4c79c863d0dd2190c03a82c3015203b409c8e6f1bae326c2a1802f17120584301842d0a06051c0f282330462137c2c180bb0b5904e622481530c7a1ba431b86b10d26138420883af09fe173c2c0834305ee150c655831a81df11240a886370d6204e418880a91a86) (q (ReplayFast.packedGroup 6 0x634128824b14e50636475824511c1060e13984de82e31d7c46240c58a5a1342060c0ed01820af408b8ea5055217ac2988923042e120424383370456086c2b084ad03060fc42518867018a0b0c04086e0818303b4060848705560a940b840c1818203b42438f1501da030424381f7031a09ec25f8348831b03b4243818d0a9a0cdc11584d7096216242a88144818303b47588b99050e3204076848703ee12fc264402b818200aa0a2c539015503b6076814503460f1a0a2ccad0289066667880a71a4d05160d1819901db0df40d489ad062a07dc22c814506fa06a44d6818d075a306c19b81f7062a363c266836707fa03b445989c9139a2ef44d4414586fa06a44d681f7062a051422cc27b069105161be81a9135a0c540c68d8f06ce0c2c26686bb1bee051467143fd90ae216c425885e86fb0df413d831503ee19440d1834886fb0df40ed845886fb068c1be414587fa359c0a28dfa87fb110c01082d9174e1a443578d6a86fb07dc22c83fd075a0c5419b822b0626020423980c709d23e14328837c89d30cdc1158fa91d4a13a4777839688b3068c22c44bd9ffe15e431c44598ca2264218accad062a17cc1904315995a0ff41d68c1b066e068c328831487fb068c01d43dd8f862aa2076c0ed1a410dfe0128b26862b0c5445042c3822e1812076ccd11a2a008468684591a4203b468a427f879a19e20fbc3990346063601d8fe11b1e0cdc0c6865307ba031a0c6c18d00763f845ca81f71e6a17cc2f283c701e2286c1a4827b1ee209fa0fbc33701e232b4063418d866600ec7f08b95160a2bca0b8c337018f07dc063403b866600ea0afc44f11c502ae10f8228807700ec055851501e23ac419b822b0cc212f42f584f907e23c52055c0ab00760cdc115800701e2135c28a85eb066e08ac27c855907e20a142818170815700ec19b822b01e2198475882ed0156339c19b8dc7030a031e5848858815700ec2f584bf0b8614bc4fd403b81e232b41e380f1195a11bc19b803b00d2339c24688e308c2371c7048185139a21644e489bd015607f41bf815e80772bcc1fe87b901e232b46018edd066e12fc4718463018e063422684c314de0d3401d81e9036a136428982990afa04fc07582c30235144e114821f0a0f130c3784503836e036227ec4c30c59051624a814485cb37bc7b18d6481e30b940788653183906660cc899085cb0ccc07840558c06015417244df894615f2174c46d05d102ee0a580ba89a316e429584de81e32644078819301e2151418e44c9932a249c4cd898d08d73dd40df4199918a095c51540f181e226440b7c63102de066431841cba01237f2078c991097e0c7428a83b50a5e15642f5851b0bde172c23180c708d618cc3568de101923bac0e5806d01e20cbc09f44bf8ca2193465b446987de10d2118c23104810ba660d82e9107a11a412044a580b603aa0cfc4c90949064e50d819f032a064a252c09d03e909661438b9881b3118c12c403b9d3a3bac08b80390076036224cc01301d613b2248c231047911d622786c6882b105478740a9850e02a2206c503081a13f20c9c19319e911ae74689c11d9506367578e8d071e0e4423589c082df063466c40c790ee05bc4128171018e3bc21a3c44f192d0ce6130853484ff273c4de827f13690c6e55783c115510b1e14c8d82857312442b4400d80ae003402b83371f72033437d400d81060032105c65904150a262698e3e83c707241448c08830712740f1417b884619aa06cc6df064616c42dc831a81373b2c1da40798bc6168202ac251048a23a200aca57181100360068653054a005402280571f6a01e47e782bb05260a1c02a8fef030e228202acc01075a3ee402b8ea7019203ac342400d802a060c02a8c01001a026c1b58d7f0e09003602a801501b2153400686ed1e29003602b80151f72060c06c851b00aa1c447e5884f03ce03342a8833503b609ec306836906ba1914006817b201233e46b68d71004a138425240d99f722ed402b805503062ecc15c80ad058e076c0ea880104f60a340d68fcb030e0ce417283350bfe0d1c06c884e868f22dc494870704a50ce619a860c85cb0ce430142c7819a182424c42b980aa14c4376425394d626ca0f9ceeb10ba169a0a3c29901e9045629886e081e304540f482bc81b3141c3794055802a060c1638055049a015c19a8fb9075a306c01a801a80ab01541b6801480ab060c02a848f097e134c62440558306300400a8057066a28a40ed828d04f620040ea83ad065e015418b8381181235e47538b37109e05640a3405587320f1415c401581b2300404d854501b2300404d804500aa00d402b80150ca63eec7e785b1052603c200ac0d900aa00d400a80131802026c0c181f3179a2324126847515ed07ce02b8055002a0d1c2e083350b2503c6376870e81b3060c129851301b215742f78ee31f6a3ac42f48f0305ca04240f9864881b315dc0c182530a2630043298c81008a1e7c0788fc9133222a44cb89951142266c2ec83e51466036456686d3131a264c14f85650a421b8c26784d11cf915de12986530f3e0c72289c48f1f6a015a129c18304a6144c2ae85c10b6616ec2bb82c701e21604126457780ae300419a832315e60b940c342538306094c28d8fb90c121c4228dc4230836122a129c54500ae060c1a38335091e03c437b825303b6) (ReplayFast.packedGroup 6 0x1bc242847f066e13bc1d8821b023e3df425d41c38152070c03780b11f6a21742cc41c585c612ea0e1c14b016602b4037800d03420a9c13582170976115c0e182e30c3902a60a5800d034201bc05680b117a207142a480a90bfa070c30e41c588ee00340bc80a110ba071402c823d1aea33e46bb8d671ad6359401284950dfa01da11ec1510c7e18ec30986ef047a348c6768076847b0c7c6928d191a26125474c423396762dc418f8c1e839334547b18cf883630cdc56b40e1866e1722054c13d08ad01be19b88a5001a013c058806f03aa02a406ac071003502a600680b100de07540d6896304f60cbc60c8005016602b419b83350342013c2378045062e0f1405487b9075a0fdc0d881b5037201b425d8685017a07247dd87af04660f5c110823d0a3a038437f828b01a903863d785730f720cdc46580d5095225e419884d10db223c206ac3f90dae1b4c36a861b0cda188406a80e10ad2246c28b889e81c3225c07088ee83930cdc2cd864c83630cdc452801a8153003419b88a5009e006c00681a118360cdc058806f065e001418b896304f630644528a7f066a08cc1eb836903aa06d419b835f0f3e0e3c17d853700d2168419c406f865e30640028337114a29fc19a800d034211bc05483ad18360e6419780b30162003402281c9054a3f3c77d8edf0b9a16c42d98457109e0c040378669050e071c25682f3041625141fc86d30d561b14124825f036222f47c088c684bf27dc7c089de849328e452383b71295082e6c288cc80df02c4342835700de0c5a0e4c3370bea10ac066884f0bd20c9c2ee8c75182102a600681a117f213041978c19066a001419b8a7f001a068418e80a900d207240e3828701b5072618e80b1001a05e406d82ad041502a619a831d066e0cbc3a884c118320fdc00280b1114a097c00681a1009e05e4050848908be02a42bf8efb04920ac432883170bea072460d84fb06f102a619a84c1066e122453f833f0152071a19fc00d03420cd4058832f000a30641fb84c108aa0ab418e817904170284319820b1ec60cfa105cd950416354222ac31d066e229453f8179014217dc22a83b30afa17d411084908afb38a46b78dfd1a3a377c2218bfe89830cbc60c833507ee001405680b1066e229412f8a7f001a068402781791f9e0c7432b85f717f2198422a87bb0bea1b9436e81c7098215f2330c335063a3f3c06d80688caf05e419b8657109e21bc51a46578afe0c7405080db0ca338a46b78dfd1a3a110c1778bff092a377c0e48e128c9f35c47b18dfe8c9b003c2fb46479ec611246ee8bff1a29168e0e780aa8417116c017820a8797116c2d1427f84fe24d44ed89d1069a0f2a13fc27f079a0f244e9834d13ad09fe498893b069a09fa322c05701e108b6230822c88b3033422c43d187a20d3432b84070b723602319cde71ec6357a306c67d14bd182646b8a03108d0a86150829d14f918164bd8851041225a222cc45910cd180e43f82831119094e49682531389180653c897c8be30da41b683168bd328646b08a3c85730ae4159420b977e077c105864683eb17a451381f5128517a65138c4d1421025604a801a8b8727d45158a2717f62312107c4d3041d168635e80190d05150673c8db11a82150473241838b42250208dc3ed0306046a193c337064d169e0ff893d04fa27822d1c1df005e193a177c4451e8e236a13bc27705dd10c621881aa8b4328044a4447788ee3632279c1490082006a23cc74f09e509e6111827880f304f423c80788b3f0bec1cb443b961a10ec72284411c8510ee21c843b1c8d0a261448e3c86030f5c18083168b3308cc14d43b98cca3f720fac3c91449067e7cc81f5033e2192182c06f07720c122afc4490abd15e625c809087bf25142bc413587be04d22c4c3df0b1204b4440459393360f344ca43cb87960f344ea458f8376074a2c4c3df026a23f22c0c5d308010f061e08842887b251c5208281141110ae51e8a43119e27fc21585d918e90b460b18fa8859310f41684135826a0b220f7ceed075e07ba1bdc9ef127a27841bd89e88ae70f941f483eb15c5155e2568eca83d333cc0538d40813f07a404f44af8b1e155a214c2c305790a2e1fa84ae83370a2c0cd40078852001a176c6eb05d90f0e2b983c285bb14dc16e44658bde1192208c5c108210ac62cc82b0815f0cdc0574579948228dc1e589468aef0adc5b682b4895b043c08b84ac8aeb0b0c11f455d8c4605b42e0856685f716c417d45458b62291229cc21f012a05da29ac97912ea0e7444d4053806a014a281c1650a05149e0b285268a5b237c0ff8924893700bc24d44c985061dbc2644521836a0e7a289c0e3101a07fc3fd449b83be2d7a20ccb631dd6106204ccec5013202741754419893611b420c8c70867f0cfc693439f873e07b2281c1eb0a4d13ae040801a89d3311c63b44df98aa3b2a268c8d315f1126e775846d0936385c0f64459873e3a7212ec60108b21c0412e82810c0113265558adf050625ea257c4af0ba6177457d44ad80e611ca251caaf14ce07fc56f407b80f605ca22cc5a3155d0bee2dc85c10b8a0bea1fec6bb0c190df623c859e80d701ac2754367887e021218ac24f14e50aa675e8d1c81830ccc0604143866e08ac0a142738be23b92076d00919ad030606080ed04970cdc122c22b0ae907de2f58320831b))) (q (ReplayFast.packedGroup 6 0x7d6009853883c32ee42ba41df8296119209ec24f0a1102162128084805700ac19b813d12c610da09ec02b00960cdc21b813d05322aba0e2c0df0ba20a8c39681e114d504f6025802b066e10dc19a86bd010625a41468a8d1ea629aa09bc28d1519034e1d5834a8097034c025407d85d22b32025c02b066e04dc251804b00fa1d5c12a86bd0742334c3c4413780560cdc577843681d315bc1ea40e7853203d203ec0e700560cdc289843715ee03a414c81db00fa115c09e81aa81d3143c073c02b066e034c35e84a3026e07fc4a983cd086e020c07485d503b60a340738a54826f00ac19b84370106034c07486bd094617544bd83cd03b60a340738a9681d300ac19b84c90945034e19a802a818f14c42a3404b91ae07fc484402b93ce031c0158487048900ae4f3804b0bca00ac0fa89131e0a03a40fe888d01a62142074c9e70096179401580e914cd012e06384d50056279c33a804b03fa136c09b8a6710020a640e241378056012c0fe80e992a607d44898f0501a70a0c069404b809621f44f380c709aa00ac0fa8913026e2144074888d02870f34093c2d514d61b540d686210ea60752074c80105320714093404b93ce031c33a84d504560a3442880e90096049a074c02b03ea244c782860301a73174304404b89060a9c148804b0286163c0ef4089811206fa015c0c709aa034c4f3867500562abc2f288010532071426d402b81a607d4554826100561822044cf75151900ae782887f0b7e2964151808909aa031c10e8a7d12d23dd454680e91bc22a9c015860c81a708ac4f380c71fce121c06941f58666279a0f8cabf079a25c20cfce4d035505760ae85d90bb62aa20aecad90bc22ab2085c88914c607e44e540cf896203c2054c32d00090216299828e80f7045c11f83ae80c302a40428061052a088413d830b06d208ac1ae8013077a01ec1cc80cf075a3b042fa81f4819f02a403082950666330a030c10b010a019403180a904420c2c1b4822b06ba004c1de806700f601841b6807502ba033c76083ad0ca6330a067c2c1019d057619980c1075a3b040adceed03e209bc0bb40a982160214185836904560d7400983bd00f601841b780751aae02a477e80cf928628b45138019144a174c5ed40a980ca018c0338cc306660cb41d6813f01521164776843080f70ea4030836f06da0da41ae815b0aa6153403d8c33019e24447fe80cd0651033e085815c80f7042c115848708f6135c24080c1061a033c02d84bd00f60576084811706cd01ee74e891100f5056e1d4810b06de0db41158ea3010a244403184531afe04340ad84a7033e09dc25785ef13d5056e1158d7f021a0ca425384af186504662f5855882272abc4e782031119042e03a810b02ba30ac7b1815a82170a2c085836d0b95042e08c85b7021617141b6836306e60e4c20387b902250a5e00680c085170dbc08981190b6e042c2e2836506ea0e4c20385150f71032e2d387fe80d7032c03540f5827a03d2137c47d035509ae01682d684bf032420c4249889a40b2038c8db088a125402f80710c6e0bbc3498fa6847b01041164235834208ce01a8156843727940fc8868827b04f42f1847f090a0df210bc5b1052d077e2cb8591082611a20e2c3130285070e05883f283731674070856d0ad618720d7c32b070105ce34582d881c304342ce40a985d22d6a038c02317922d9a037c1ab01e101b60b980c080bb0e8409884b701ad00be017832f000900be037805d00da00bc7da817080bb01b4070805d015200bc05680b1001a01bc0ea87ad17a20cbc0388309035e06e422b41af83aa06b47da8a8d078a09ec14f83e5066e2bbc1ec83ff0da619b40d7897312d625c44ad82650aca12d411786e2835f0cdc1ec80e781be0e0a036c00d034201bc10b814d009e006c058806d00ba01bc7da8a1081c30cd403780e100bb02c40068335066e01740738763123a23340ea811f0fb9039e02e8335066e2b5c02e8335144e00bc123805d0162003403783350342013c0ea87ad03fe047c073801b037a1872073c677149901b60ea81bd00d9017600681a100de01740a6804f0036085c058833701ce086c30e8303085206f451440e7801a0684037805d029a013c00d8217016212140ff80e7043618741818429037a2792073c84f0f82140202ec02f00de3ed419b8cb9001a068401780b103fe038c02e81d517a206b4073811f836a115a073c8d7048e039a02ec0cd109e017445e4071862e01c422b40e795de0a34524894f14d62942054c3350ed602a419a806f01c33ed455440a980de3ed4456406d8436187202ec0e103fe2542017c32f001a0684037847f016205e40508c19005e01740368b71017501b623f81791ec6056c05d405d80da01747b18ddc80bb047c205844b1a2a370c6fc805d079501b667c8d4d1ace356c0ef81ae805f306400681a1016205e4050806d01ce01640548cf91a9a35a46b38d5b004a00ba054c0a9023e16f468840e7814200340bc80b101ce02a408f86471bc9047e5ff8d151a1a345c013845b0935039e0068d4d1ab6077c0718456805f405c22d802f0c1e2efa054c44908963812036c0a902960034027811f00da09bc07380ea823f052c006804f0386006c0a58337183202cc05680b100de00340d080a100b206f40da82330c3a08d408f82170389047e05980ad001a) (q (ReplayFast.packedGroup 6 0x25e40c783db078a054c00484f50b5603fc07d85a907ca065c07b861f0c4a19b4392858d153a09a40d681d51481065e0a9818f07ca0f6c313879f0879063e0a98f6683173a54013417f844a13c20a9c3eb07ce0cac0a9813500460b3c18b41738d5e1aa209ac30900120f9c1f2836506de05cc09a817f064a0e3c1c885b9021e0efc568417f861200241b2836f02e63cc409ac3eb07ce062c1928ac3026a16c40bf418b871e15141c8417383160fac1f4817283170f9c1f483e50ae60bf4574417f8b5e0c320bec44d09b20b3419f848c82e70cac560415387a62b0a011c02300120ddc0b9817d02a62dea0bec3eb07ce0f9456183d31589054e004815306ee0c9461b821118a105ce011800902a60ddc0118c5107d60f9418b8325158a0ccc19a8ac71106134c0538c4b06322c3a0a9c00902a60ddc618415381d2054c046869d0c8205cc628408d80be06045dd808d161d05ce07482c882a703a46288c4b1e821a74320843916f62d9c0ca8c0481d30ddc00440b99e82060459240238012008c1bb8b40804700241f3802306ca0022013c4e50172062a011cb4b032e1a1c3588959044a2ce2004c027001203a45ae8023061e0c1c5a98f33169103a61888026806f3d3c61b402781d200dc0c78026806f03a4175402781d200240118027168231446228f33061630da013c20f01d200dc65d8b97004e06bc1734037841e05fc0be823d02a6009c01b4153804605cc0a98b29162631b211ec023198a2e74013817282fb05fc107817d006f008c5d18b03079e014459586c9006e2d942fd805f170105f6011802702e62ca411a8bd302fa3082107c0e9001208f40138b3082ff03a417c820f060a0d340048b5d00461a9c0bf8b4e869b0fac1f28335065e020c517417f8012008c57f802f02fe2d62182c00916a602c458f42f981d2063c175cc51188a0bac61d835d187e314401180e9188a161417c870b0d9e0f3a17cc40d0a863012175c6a70045063e0c78021004608f40d7817305cf0c2c63e4173888e05ca11fc30b18f1063e0118c5b0d2219045d1818f04b508f6011844700122d745a9817382e60f3a107c009168202c458741af968a3d3a074c00906260c245ae8b4116923d3c3498687032d00260118009088203a40128ed905b21a7c34686cd079e06bc6398309192506be074802300120d7c012844105b21a3436683cf0d22190479f8b9681d303a41b180e9047e002401181af18e63d5435a86cb079e0c3c63e41af860e03a611f8023001230dc107823f186e002401183eb07d208f46228585079e1b3437c8afd17be0b9c0d780e905fa0d3457242e79ece0bf41a68572847b08fc11e420f98761a9c107423f804600241f582f90d52190411f82c99e7e2dea11fc30f07d60be435286cd079e2e5c108c3eb042108f61848c3684230be45c286a880bf0fac1f48a0e801300246288307190e017c0048c5100460fac1f382f70d4a1adc7aa8363193900260128009195e008c1f483e515a61a3436183a30a863082004c023088e0844636823d193a002434f8c8680130e1c19282eb0ae60c142028008847b008c7aa86b70d1a0f82108c211198a008c1f583e907c21a1c2fd818105c22ca4014802f00a1084601281530045083e1848c44832f1c64598417f87d20f9429f83a30d820b220a9cad31c3a3d02011c023199d00d67a78e93047d008e5d48023006a315c0a98c6f0e1a06020a9c15316c200d462b8023088a3d8c34f817f032e322c5eb823d199506061f583e91e45054e0a986370d263d3c17341538046007c2228b32806b00d41888b60806b008c183865d1915008e5968181005e332c269800d02f2028401a8b61004611140a9863b0cb2084410781dd00950606596818119960ec462b8035186a2d821d8c03516c20c1c187854b191632fc0bc8070830300d45b083b118ae0c3c1838cbf191601c40bc818100a62f5a1d8c87b175a00d601a831118ad00d601a82e78616322a01ac0b107d60f9c1f4849505ea1aa435086410d2a096c0bc8da302ae31bc014803505ce116c5eb43af83920eac05383af1ace35a445f8d74875f3d8c7018df904d7111413543ab99ca3d8c66b439f879a03e2141c09302c6332442781ed005e3332035c28300d5056e141815a83870a0c0e1411b8506046a1c9c28308610e06141864286fb0a0c24c40bb850602ea1bcc2830d090dd614184ec80130a0c0044371850612c21b3c283092d0d5e141843e86ab0a0c209434b8506103a19fc28307dd0cc614183ec86530a0c1b8431f85060d52166c28305990c3630b834d163907ae14181eb09c50bbe4f28869040228a2157c639055d0b5e2e38702819f0a0c06741218b72048216ac3b50b050a6e12a88d881f31b5431086d30cda0a6c07c42c582c63e6c0da85668583149c31642b194d613dc28f872e85570f3416242a78c621eea0efc4c31dc6077c6e5405d879a093c05f805c854b0a342c742a38bc6143429783a90ab10a6e8028f68821705e40858207185d09e613c829a83af0c4c0eb428f82ca0e7a145c1b30376132a141c2ab054a00aa13bc463082909be17d86b284c3111c3734245862e0cb41c0414d99462642073c50f01cd031e0a680c6847f110c767408588660212025c2ad009503a62f380e8826b0e9c1e8409f8b120fd409a40398072027a0fec02f00ad) (ReplayFast.packedGroup 6 0xc44002801700663a94088810903860302019c337000a08cc03080f0802f0cdc004800508f60c44488815700d9002628a824b061617ac004855909020cdc115852b050a14c406281bb0b45002612584d701020c440048015800a07f2004c33704560dc400b80050182002400a81450186036200ac16d02290026060833704560dc400b854d000a3de413b822103a5001600280090082121c19b822b0066012419987b9009a13f400a831706be068c5f1865a809b0024020847d065a2f540d140338012010405481a2800b121c0048675006617cc243832d00120ccc020833702f2068c15b8edf008a0134002827b02463204149828704421eec4a1823b145a082c2e98581079a0e0c36b80df0c3623044f88bfd1419012619b80090082014402481a280a332b42438675001200ce020862d0055005618e801503a900261b6803300120302019c47d090602a426c84d700660144199832d1832019c19b8179045613345cc8fb1015e0a540838367086a0da424980e507be03ac6dd8d0506fe3622028c48700c900ce19b8be309ae1364241848708fa08ac65680851ef60144019806506ce10d41d3835d072e0c2c0748411042a163a042ccad09ae1364241848708fa0cdc068806503b60a340ea8be3045601341b4835d0652129418c83671e3d019e19b8051071a1352032c333075900260208487066e00240328067010a0eb4656822b0a6e04fc0648357082d021619b822b0ca614dc0b484ea80cf121c020800900ca0ccc0ed83ad0f3e100c29b4065918a28ac06d824f0da22e64110816113e90026020836d0732121c0ac833700ca019c4628869145604b409e89f502c605a401586d106d2002418b406783aa121c33a804106da120c23e836906de0c5c1228f1f06661364198808507590196020836d02f201945cc806706d20dbc17285a504ba29bc0154067866e0182032c041066e01840408337068201041ae822106da121c241817904560ccc1b483ad06de3b04239864f04e610642cf80e50031018e0b1802a808301940208487034203ec033833700c503ee24381a1066e0754031c86900c60aa2032c041090e120c0d0847d066e01940ea886901b6250c3688b9904b20a5407bca27140e3ddc5164065866e019c4348a2b118a036c12786d117320a544fa898508060192033c79f0a0600aa032cf991f6204145cc86d102f20cdc11584cd02c6078c1e1801900420dcc0f4406386660c72020c041066e24440b28cad0055010619b822b00360684031806702b601047cc848703420c440328333064501960bc84cd004101060d080650212010407b806702b62b3419682e881ef0cdc115801a8083120c23e83370456004c0b4804112221ec432d830b08220d940e785cf0451019624181a1066e08ac07b810f00ca04e4279801b084e0864152837c81ef0cdc115837501ee018c03383570192056a07bc3750035008607b80211ec633c471f86db092a0c2c71c402199b2361c6da8021164e12541858d9e81ef03dc6818cd91b0e36d46ca80a7117d03de7b18cf11c7e06641358e3681d73d8c3058e4081d304fc1d6831f01ca03aa071c16500550346202813e80e335bc7128e291a3a01c470940b9889a0cfc24540a583ba038c280400180020e6a04dc0011fd9023600080a480bf00047cf405b800218aa01bc001020500d600085f8805300042d6402780021b8a011c5e303710026116863480070e6404d831c8003002401b844d0002118400180290aa2122402f80fb00b5000e0018027195e002401b844d000211840018027011a00d4245817900460c2c63c8f4f0d52190412d8b90806b00dc004854f0006009c2668337090e135c115817d06aa1584250803518f1023600080370006009c2308009089a008c24484cd006a08fa013c027006e000423080091e022c8202dc037066e08ac00084610012113401183eb07ce0f941858333065a016c5734027806e0004004844d08c2154424484cd00462e8c01a8152800300045c080010006318c004802706b6317a013c00100460c4461880090e321a1c3588027044a2fd201bc037000602e40468ca702aa2e4205cc009005203fc05c835b187502e601480ff189600dc5bd85550c6e1ac401380f680bf0d6c00440378002008c01b8b0b1626302a01bc03700be000c0468b91032a05cc0018023061631e47a78cae811b0dbc004405f8002008c6358b13164900de0008023001200a401b836b162630c201bc02900120dac58740298006008c1888c3e8007000c004837700120d9461d822517e2062c01b400380120d9480483e907ca2e2c0018b03004200a41d280d116e500a61f383e90d7e1b0c358868d0cbe0d0a001c001004602c47bd8b80800300040148003017100a601183eb07d202c4115800305c200a4759801a800704d400080e9189605fc7a0400181d2000401b86a10d2a0232000c023061600042fd868700be1a5c35183eb07ce000c20582f480bf247c643400180460c2c1f583e707d2060402f82e105be002c000840905b21a1c34982f7162e08d45e0417f8d2e1a8c01bc023061600dc62841358d2e17ec35186870e322e8c7a78719026a2e1a0a9c30b170d03fe1b5800881f70c4c011408d9e82023462540f780460024112831117e1008e0048227031e00240bf813500460b3c18b815307ca)))) (q (q (ReplayFast.packedGroup 6 0x7fc03d409d95ba0954555406b84de0d3c035402d813a00b2053c5af02410296097829a813b000c1934099855a032a038c5e301c101ae375857a80d33bf4149800680c3261c12a88a280bf01fc5bb405b835a31fa026c18d009a26ca029cadf111a08045334043800600aa020c287027d00f602182bc80771ee41d6801e805b319c4674003800e03340ec884f02b200b400380cd03b2000c19a8fb502e20a8c16a827b0075008e28683e30045000e0018007019a213c0ac81d9005b0cd42e14003866a00b400380cd109e05947a180030a162c52001c107000e033442781d91f6a0cbc236800302e218642c1402d819a213c003802f02ce3d0c0ec86eb0166115c03581c1075200b201dc50f01e900d64458add04122ab2016c5110ab5007e00f8ce7005a00bc37b8034805b35bc0e5801f19ce00b40bc805305a500d601687ba803f00d471380450076007c0bc802c80770114153403588de01140c987bb032600b6188830f060e01c200fcce7007611d4247830f1b8e389471483771c5613e42c28ed1030a273a00ec46300b5002e01e800b1e9a052400d8b57000d002e0d08179003a0db41d58149020e045c01e81a1003a01040bc8463006a0e241b680af0016017c6b4802d1ace111c2288cf8801705240838117007a068400e804102f2118c01a838906da02bc2248061003e157c005802d1a2e1b9c6fc4041808202d2030c149007a00741b68060803f052401e801b003e0072030c0a70142402468a805f8036007e0408060803b041c231801f003a01a4715805b1dc60264015401d803e00740d0803d020e043c0a4805f014a0e4c04e850b0152006a02fc17900be02be6bb8f631c09007e01e8149003e006a04ec179075d007e01e8107021e118c00f850b013a02a41a580a500d2016c771802a8153045c74e80810199029611c8163005632cc3298322813b097c7cc401f803a06840bc81c900b2007c59a8449029e18fc309868f05fe0b64672401f99ae359c0538260803b06840bc803d08c60524227837706c6016c00d83730a7a0164188801f013a335c67c8d711ada029c00e807709c2184437484ab1ae9007e6bb8cef14da349400f9014813b11240a8863d0dd213fc7f984dd09c237ac11c822103e9017e2268005007a118c2448ffd07163abc02f409988c611340028489022e11340f58505014a3a72042c08b00d901fe211841b00b501ee6ae89ec80bf2d8c0f584188087010c2bc405b891a0014244403980ca016a010c1090a31005626c8005001a001400a80510986133401c89c305e203640af8ec106661ee40b780208073001400a8051066e017c0848117013a00e47d8823b018212fc1268311061e0c1c1998af300e1017e00280f1002a32b40288ea511c6118c0d98337065a0ccc09f83c708da01a412187b91382109c02f4015800a130c03d801501e20cc4537821e80f700140fe80050a0e03c2036c0df006e19cc134405f86fa05d2028c2cb08f6001419b80510a62046405d8eed138601ec11181d30c890146165848108f60014261833703de02ec27c8345036e191201ac249000a2c82003c05100be001c01a8653132900d6036805100be001c2f7807f099a033401a898b1f6a3b8c6598bcf07e21924084821304f609b474e8943131a06b4131403580a2017c00388a9017e014402f800719022f3c75c829f00a2017c003899b115204c403f85dd07ea01b47718943027606fc06f85930502214c36988b9014600d2036c00d073203c202fc99100fe0afc042807f00a204ec00682b501e23bec1cc806d0d36017c0fd89ed08e2095c4f787a713d209ec143894313c20dec06f8353079a139c22082b10b15017e03f806d0d360034078839900a204ec76f85b1056a09ec77d8085133226544c4899b02620a1c4a1898d00ba037c2c981250aca262c0e286d30202017a03fc99100fe28a412c805080ff250c462807f1452021404c80510152095c057886d0bb22e64640827b10e60f3407e40af810a02a412b804700a200342f98007019a12fc26d815f01da3392054c0510be6001c4388a0d147e07e44f68edf02123bb40d68a6b1902291a04cc33300a2001c18e40858ca6014203fc33700a2001c006848f160901b615d8051829a0cdc60e400782f200345828007065a05e4028806d1d621922036c00700da3bac2f782b702f2003475880f1019e09c40f983a9013101b675880cc80a30cbc003c5ef00da001c7588320800f01b40038eb1066e086a003c5ef1dbe042415b806d0902001c0bc800d03be130c7768ed71d620142036c5ef00cf3eec6634065920a095418a405b91ea2a4a028cee9019d01267c4805a806717b41b84017819a020c1978033005e0cdc0d184790576005c017809100660cdc0d1848f057a11e404981ed035a0cd40f380cd0516076c13d87af034616cc25985c1066e12fc2ac839900920f6420086d30cda094c3178055009a29ac04d8265045e24aa026c8af048e2692024c7af126a17fc4ed89bf16d226da020c07f003500ce197884d066e119c217401780660cdc2dd85b3017200bc437844d002e1174426850f093e12742d98fbb06a22f6418b804103aa09e2020c1d7019900ce01783370b7616cc05c886f06a211742884017866e005c28a886a802f17042d9833710d60db42ac4009802e00240fb40178012) (q (ReplayFast.packedGroup 6 0x68c00e876e8017003c022800d001624ec0d1801d03fe255a005c27b001e010c006800b002e00c40d181ff003a009c46f401d82ca013a00bc27b0016010c14682930026003c2ee8045066a00343d18055137614c406f801705ae02e42bc864b0426098c25c8f52802f22ec1cc85b5073a3abc13f838280170114009801d066a18bc34183990792002c2da803d13ad002e1cc8335001a06ac0d186890016137a007c0450026010c19a83371396003c3d7805900c609ec14680170062018402f8ade80c30cdc4bd405f866e0aac1e681271021005e19a87af066e005c030805f02860cdc4798c5d153d017e19b892518ba2bea00bc0170c5e317402f406392c6010a02cc013066e010c00783350f5e2afc4b881f1024e2a44021828d12c501160318059057601140094063840a016415d8aaf040a010c02c808300260aec19a87af0e262f9419b83d907fe25a4546833505761ebc021839f0025016602c802a80bf0cd40314059801e010a022c33715be25ec4848aab04a20aaa00bc3371146249415588fe8027010c00783351552004c19a89c9040a0112009c04300b2019c009800d034606ac2318351097205dc19a83370bee007400b807f16ee0f740ea803b1d8214ec180811a802700340d580130106017a033c02f0085016600681a301c6013e0218031001a06ac00b81a308fe0b040bb4031801a068c1a881ab090a0cd419b853102d215e40b584b917b204540de83030061010e19a8a27008604ec7db8ee3015e0cd418e894302560cdc5148bc30daa18841e68517140d011619b8ca4807b145464a4031812e01ca011c00d004600c40d38147000d00c616381e706e2143c0068337033a031401889908047052401180ba806305e400684bf03ce143c19b803d06e2153428d86c70ae202ac0188595008a088413b4045803a0abc7a1403d87c601c2018c36903a100761b6801c804f091c528401d86220cd4006801d003e009c09d8fb5016a1d642924027803a007c1978335004e0ba403e832303120ee43448045066a007400f832f004e0ba419181cd007a00c40154045855614d2013c04f008a0cd40138906806303047a14027825e0a74022801d061e0c1c1978335066e2b5c5628a850bbe12d402c83b900622b6c5658529004e19ec64282b2804f026c0138a950ac63d145684059808a0cd419b8ad705b60034102819f1391011600e801f066a013c02c83a1008a019c031c06315c1011619a801d009e00c4022405980b20ee4033c01d003e0cd4163831c80b3013c00e801f066a0164018890d00c70aac3004059803a013c19a8044806300c41888307065e0cdc171805903aa1eca02cc4ad0aae06441b0855b09f210b41a384a70c39013e018801d003e0c441838335067206243fd84ad06c60642018c01d003e0c4419a800d029600f4027833903120ee45ec80910ed206441e0833d0061013e01e802b066a003418880910296007419782db000606dc0da804505f601ac2368394808b007c01d853507720aac344403d80560cd40d88aa9001a0c4404980b502462f6419a81ad003a0c1c513897903661ae454a83fb04fa0ae4568401d803a00340d5800d003a0cdc227819f01a20074001802f801a06ac00b82c0803b0034078800f1e2a0cbc006833705d200742988bb9005e011423a803d01e1011600e8fb5005e005c0ec802a805f00340d5800d01e200742ad831101221c540ed401d865e0c440068337005e04ec033860717b2024405a85b1011e090400e81ab00de05ec1c0402f8622003419b802f089e229403f801d012208c2017c3c7001a018c0d4401d889e0072012c159000e0bbc0b185c2803304bc05f80d6801b006406180ad005e00347da8d7f1d3a00aa006c00d003202c40ea400d801a00bc5d0832f066a006405880b3008a000c01588c5145627945138a211df60ad47dd80af1e0e28cc13d85b113ea1b4c33686ab1f020bcc01281e10586281c109837901ba099a012c019001a02c42a481408033032c00180191df600aa00cc337019628a40018335004a0064059800d02960d64183830f009e00bc02c8ee3056a0c741d9811d03ca0f7a02cc0cb0085006600c800f0032003477d8059018600bc2ad8025061e0c1c0a5804f077a0cd419b831d14520f7c08e401980b2030c017855b004a0c3c183800d0296013c1de8335066e0064675831d000628a42f48183003e04741e48a1700f5006602c80c3005e156c012830f060e00340a5804f077a0cbc19a80ad005603bc00181b50cb61ee4058801880b3009418380b10be1009601280cb005e0cd419b80031452016414480d106390166058800d009e0da40674025819a00bc006804f018610ec012814b01420b64348861500ee016400d40d19f6a00aa066c0cb001a05e4058802f066e033451440cb816602c406a80d1037a032c01540cd81b23d8c06640d99a0e134c68440d5801a013c0a5801a81a300340a5811e819f052c06a8316819b34a42698d2a81970aec3cf8fb7038d030e11380b103b63f3c0214019814200642a040ab8532085c51a80c3083a106c0ed81d3171e407405586230dc1030e1488a350336030a024c0df00da401402440c999923e6c3e081b70c3903162b6856b0c3a0432061c42100550306262842d098e144205dc2c7000d02e6009816d0acd02be0078a2c8153) (ReplayFast.packedGroup 5 0x2dac0438887046e336a013c2ad003601d4012860501be09f400680a50d0218940794023855a0b1c661401b855a330c00d88011119006e2b282ad0c0a22242ef80251986012c14e822b0046133c0ea8143035a06d44438f690cda19bc33d802900361c2428e855d19b614da011c2ad0c0a22242ef8025198613a40258385079a221c16085c1058a336c0114025855a04bc0064023855a00d466184e900960a74115801d0046004c0998209150e282c302827d01be2364340862501e6028c01b80bf0019008e1568879016e2144115804b055a13a4661801d10fa00d4291878b025209f446c867b058212cc04d8629111900760d9828d051e025200cc21304fa037c156820904ce19b433d8709003202740064019855a330c274804b0456032465c4017855a330c14682ad0096330c0d981d280272a341048a96800b0014724400f801e09640098cad1285004e0078653195a320407b8868801f331c640865300323ac41498a3b056a16c42d78123020a007449f80530026005c0a1800f0caa09d41098023004a080456e8667150d009643c805d1115008e5328667149500767d482d11f2e056400e890d15c22b6c5fd8a8a803b3bac0d68fa902b20b4400e8ad9152a25e448386711509007677581ad05a20074535897d12ba087444d401d91da2a6410e8a748033194c64082ef144e28b44a18fa91dd600940d68bcf1dc629ac0208a06802f2b5c443820114c1004e428897b0402254a007ca9710fa080452a400d91f2242410488468017001419d400380060b1c0054003800e002c5778013066a0c740068003001e2842001c337066a000c2f4400f8026003400b85f50506003a00bc3350026107c00b83ad0dae186c19b8a29001a18bc016800303fe02646f0801913bd005e00f83371452004c00685f5050602a2009c00b00460ee2007c02b001b3204005c06304f60cd402182930f5e0074009800f008a0a34005800d002e009c0a181ff0c0218bc01f828312aa31744494027866a1ebc4e68c5d0286223a00ec00d001609ec0228013004e007445d4027801a002c007804303fe009c0178a70804f010c006827b00260cdc62e802f0a59005e01380171542317447b4027915e007662e89cc802f005c4b382ab00720a0c430401798ba225c1558065050607fc46a400b801600360218293155e003419a804305261ebc009814312d100360218293026d002e19a804305261ebc146800f00260034005801705560f340ff8127004e00c40d1801d11aa091c52440278086004c0058017079a0cd414987af024e003c0ff82ab051a01144cf804d0a6202e44b28114802f0114497800f001a))) (q (q (ReplayFast.packedGroup 4 0x6453e800d10fe04b400580350542005c55786050002022c00e40018502159406f80bf0bae01b400081ad096a3bac551400b801e13a4015800b02ce330c009802500362abc14c850f015601e200dc00f19861814009801914fa003405f887f025a006c54682a1002e008c012800f0c0a330c274802b00260f34554851519b60834069852b090a0082011c5650502012407c808b1dee008a012c00f198613a43028013003229f400680bf10fe04b400d8a8d05420f140738aaf04ba159402481270116008e554801d86562a8a00dc00f0056330c274822b0039002e00784e9034a003c0158fa919860bb4274822b0c3a14ac66d800a8033003c274802b1986058c290855d0d31003e00b800f000e006442c820113423dbc0348c810526016c2bb4019802e081c007800702163dbc43e865316f2221c44688511af60a4c2bb401780262aac514800f1396042c7b78a971452194c5bc8ad715be22644bd40138036082414e804b055a13a40998017002600940118adf0aca181400c8027150e003465c80bf0119009e0b182d11f3608ec56381ad017a0212012c27d12f5006e1568cc30096006c537887c80370ab4302800d004a222466184e900960a7413e80df003601d4011888d0102009c01a80c710f2091c05f82b30cfe1a043318625006e) (ReplayFast.packedGroup 3 0xb7402380111d4e0c6c6744017865a0002005c001000a005c4434009800200ac2f58f35005600040288399001a130c002822b08f612041b88033014e004c00480190016005a00cc87f10b209444234017991e2722005c001000a002c101892f08d626d2005c08912d10026115802b00020144261803300260dc4240847b014e0dbc1cc800d0012002c43f8887144621f2005c001000a003402b8a6d17da161c1a482031552002c4b4401380020014089400f89860eec471836f0155003619980008017226454640018026003c00c8a7d001600d4274800d000208745544001801e330c163800f002600ac6618a6f151a)) (q (ReplayFast.packedGroup 2 0x31fa006c02b0002002426180050776002e00a836d052d0026000802b0986001400380090016004c1dd800f0029002e2bf800d001600040028009078e004443f82ab10a100460008005001a002c00483c7013e015c0ac801708da004400f8af304060ce2008c3c702ba0e6420086d70cc60ff401d820311f2) (ReplayFast.packedGroup 1 0x600040028007195a00040158005000e00244e181ad036600340058187001d002e0158001000a0024005400f8666))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23199 : (runProg 6 (evenMask 217) (s23199,get4 s23199 0) p23199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6665 := (m.poolC false [40, 53] [30] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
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
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h74 h82 h88 h90 h92 h100 h102 h104 h106 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u90 (R u74 Z495 74) 90) 106)
  have u76 := (R u106 (R u90 (R u74 Z501 74) 90) 106)
  have u78 := (R u106 (R u90 (R u74 Z504 74) 90) 106)
  have u66 := (R u106 (R u90 (R u74 Z505 74) 90) 106)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s23199 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4548,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1192 24),(R Z5350 u22 22),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2479 u40 40),(R Z6450 u92 92),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3324,(R Z7649 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u102 Z283 102),Z4855,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1510,Z5606,Z1510,Z1510⟩,⟨Z2684,Z6618,Z2684,Z2684⟩,⟨Z3618,(R Z7851 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z735 15),(R Z5010 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1906 102),(R Z5962 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6911 u82 82),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,Z3830⟩,⟨⟨Z974,(R Z5179 u78 78),Z974,Z974⟩,⟨Z2204,(R Z6199 u82 82),Z2204,Z2204⟩,⟨Z3183,(R Z7245 u82 82),Z3183,Z3183⟩,(R Z4176 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4648,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 (R u74 Z1320 74) 90),(R (R (R Z5374 u22 22) u36 36) u100 100),(R u90 (R u74 Z1320 74) 90),(R u90 (R u74 Z1320 74) 90)⟩,⟨(R u113 Z2529 113),(R (R Z6487 u92 92) u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3452,(R (R Z7676 u92 92) u118 118),Z3452,Z3452⟩⟩,⟨⟨Z353,(R (R Z4917 u76 76) u78 78),Z353,Z353⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5707,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2743 113),Z6672,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3663⟩,⟨⟨(R u79 Z757 79),(R Z5053 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2001 u40 40),Z6016,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3024 63),(R Z6979 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3874⟩,⟨⟨Z1006,(R (R Z5212 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2261,(R (R Z6226 u82 82) u118 118),Z2261,Z2261⟩,⟨Z3226,(R Z7268 u82 82),Z3226,Z3226⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4728,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1392 u92 92),(R Z5414 u22 22),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2546 49),Z6552,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3496,(R Z7764 u118 118),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4940 u22 22) u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5762 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2840 127),Z6700,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3726⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5077 u22 22) u78 78),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2096,Z6063,Z2096,Z2096⟩,⟨Z3086,Z7027,Z3086,Z3086⟩,Z4006⟩,⟨⟨Z1065,Z5265,Z1065,Z1065⟩,⟨Z2345,Z6263,Z2345,Z2345⟩,⟨(R u127 Z3257 127),(R (R Z7292 u82 82) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4308 u22 22)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4784 u22 22),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1456,(R (R Z5469 u36 36) u100 100),Z1456,Z1456⟩,⟨(R u113 Z2623 113),Z6580,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3572,(R Z7806 u118 118),Z3572,Z3572⟩⟩,⟨⟨(R u15 Z622 15),(R Z4979 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1787 u36 36),(R (R Z5788 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2920 49),Z6776,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3765⟩,⟨⟨Z941,(R Z5127 u78 78),Z941,Z941⟩,⟨(R u106 Z2170 106),Z6099,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3124,(R Z7199 u82 82),Z3124,Z3124⟩,(R Z4100 u76 76)⟩,⟨⟨(R u24 Z1132 24),(R Z5315 u22 22),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u102 Z2388 102),Z6312,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3274 63),(R Z7431 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩,Z4440⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4574 u36 36) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z1202 24),(R Z5359 u22 22),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u49 Z2509 49),(R Z6458 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,(R Z7655 u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4865 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1528,(R (R Z5615 u36 36) u100 100),Z1528,Z1528⟩,⟨(R Z2694 u100 100),Z6625,(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3633⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5982 u92 92),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u90 Z2998 90),(R (R Z6915 u82 82) u118 118),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3847⟩,⟨⟨Z979,(R Z5193 u22 22),Z979,Z979⟩,⟨Z2224,(R Z6210 u82 82),Z2224,Z2224⟩,⟨Z3196,(R Z7253 u82 82),Z3196,Z3196⟩,(R Z4190 u22 22)⟩⟩,⟨⟨⟨Z88,Z4684,Z88,Z88⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R (R Z5379 u22 22) u36 36) u100 100),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u113 Z2533 113),Z6496,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,(R (R Z7680 u92 92) u118 118),Z3460,Z3460⟩⟩,⟨⟨(R u24 Z367 24),(R (R Z4921 u22 22) u76 76),(R u24 Z367 24),(R u24 Z367 24)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5713 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2775 u22 22),Z6680,(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3670⟩,⟨⟨(R u15 Z761 15),(R Z5058 u78 78),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2029,(R Z6023 u118 118),Z2029,Z2029⟩,⟨(R u63 Z3037 63),Z6998,(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3880⟩,⟨⟨(R (R Z1021 u88 88) u92 92),(R (R Z5237 u36 36) u100 100),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u106 Z2271 106),(R Z6231 u82 82),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u63 Z3235 63),(R Z7278 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R Z4256 u22 22)⟩⟩,⟨⟨⟨Z162,(R Z4747 u76 76),Z162,Z162⟩,⟨Z1401,Z5431,Z1401,Z1401⟩,⟨(R u49 Z2550 49),Z6558,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3505,Z7771,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4946 u22 22) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5774 u36 36) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2852 127),Z6706,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3742⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5085 u22 22) u78 78),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2108 u42 42),Z6071,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3096,Z7033,Z3096,Z3096⟩,Z4040⟩,⟨⟨Z1072,(R (R Z5273 u36 36) u100 100),Z1072,Z1072⟩,⟨Z2352,Z6274,Z2352,Z2352⟩,⟨(R u127 Z3261 127),(R Z7339 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z4789 u22 22) u36 36) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1471,Z5495,Z1471,Z1471⟩,⟨(R u113 Z2634 113),Z6590,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3582,Z7811,Z3582,Z3582⟩⟩,⟨⟨(R u79 Z660 79),(R Z4990 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1812 u100 100),Z5853,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2943 113),(R Z6825 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3773⟩,⟨⟨Z951,(R (R (R Z5138 u36 36) u78 78) u100 100),Z951,Z951⟩,⟨(R u106 (R u74 Z2175 74) 106),(R Z6174 u82 82),(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,⟨(R u63 Z3140 63),(R (R Z7229 u82 82) u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4114 u76 76)⟩,⟨⟨Z1167,(R Z5323 u22 22),Z1167,Z1167⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6338,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),(R Z7567 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4582 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R Z1208 u22 22) 24),(R (R (R Z5363 u22 22) u36 36) u100 100),(R u24 (R Z1208 u22 22) 24),(R u24 (R Z1208 u22 22) 24)⟩,⟨(R u49 Z2515 49),(R Z6470 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3376,(R Z7661 u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4905 u22 22) u76 76) u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1535,Z5660,Z1535,Z1535⟩,⟨(R Z2699 u100 100),Z6656,(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3641⟩,⟨⟨(R u79 Z748 79),(R Z5043 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z5992,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u106 Z3005 106),(R Z6934 u92 92),(R u106 Z3005 106),(R u106 Z3005 106)⟩,Z3858⟩,⟨⟨(R u24 Z983 24),(R (R (R Z5198 u22 22) u36 36) u100 100),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2237,(R Z6215 u82 82),Z2237,Z2237⟩,⟨Z3209,(R Z7257 u82 82),Z3209,Z3209⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4696,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1349,(R Z5395 u22 22),Z1349,Z1349⟩,⟨(R u113 Z2537 113),Z6535,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3465,(R (R Z7685 u92 92) u118 118),Z3465,Z3465⟩⟩,⟨⟨(R u104 Z392 104),(R Z4926 u76 76),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u24 Z1623 24),Z5728,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6684 u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3697⟩,⟨⟨(R u15 Z765 15),(R Z5067 u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 Z2066 104),(R Z6035 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3051 127),Z7008,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3885⟩,⟨⟨(R Z1048 u22 22),Z5246,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2312,Z6244,Z2312,Z2312⟩,⟨(R u127 Z3249 127),(R Z7283 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4272 u22 22)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u76 76) u100 100),(R (R (R Z4758 u36 36) u78 78) u100 100),(R (R (R Z189 u66 66) u76 76) u100 100),(R (R (R Z189 u66 66) u76 76) u100 100)⟩,⟨Z1411,Z5442,Z1411,Z1411⟩,⟨(R u113 Z2575 113),(R Z6563 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3524,(R Z7785 u118 118),Z3524,Z3524⟩⟩,⟨⟨Z585,(R (R Z4950 u22 22) u76 76),Z585,Z585⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z5779 u36 36) u100 100),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u24 Z2866 24),(R Z6719 u92 92),(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3756⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5091 u78 78),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u106 Z2115 106),Z6084,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3111,(R Z7183 u82 82),Z3111,Z3111⟩,(R (R Z4060 u22 22) u76 76)⟩,⟨⟨(R (R Z1123 u82 82) u88 88),Z5299,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u106 Z2375 106),(R Z6286 u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3266 63),Z7349,(R u63 Z3266 63),(R u63 Z3266 63)⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4797 u22 22),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1482,Z5508,Z1482,Z1482⟩,⟨Z2665,Z6600,Z2665,Z2665⟩,⟨Z3593,(R Z7838 u118 118),Z3593,Z3593⟩⟩,⟨⟨Z691,(R Z4998 u76 76),Z691,Z691⟩,⟨Z1817,Z5859,Z1817,Z1817⟩,⟨(R u113 Z2958 113),Z6843,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3799⟩,⟨⟨Z965,(R Z5145 u78 78),Z965,Z965⟩,⟨(R u106 Z2179 106),(R (R Z6186 u82 82) u92 92),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u127 Z3154 127),(R (R Z7234 u82 82) u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4128 u22 22) u78 78)⟩,⟨⟨(R Z1179 u88 88),(R Z5340 u22 22),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6411,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3298 127),(R Z7635 u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩,Z4496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1262 90),(R Z5369 u22 22),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2525 113),(R Z6480 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3432,(R (R Z7665 u92 92) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4910 u76 76) u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1544 90),(R (R Z5670 u36 36) u100 100),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u49 Z2718 49),Z6664,(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3647⟩,⟨⟨(R u79 Z752 79),(R Z5049 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1977,Z6010,Z1977,Z1977⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z6974 u92 92),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩,Z3864⟩,⟨⟨(R u24 Z987 24),(R Z5206 u22 22),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2242,(R Z6220 u82 82),Z2242,Z2242⟩,⟨Z3216,(R (R Z7263 u82 82) u118 118),Z3216,Z3216⟩,(R (R Z4216 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4714,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1381,(R Z5410 u22 22),Z1381,Z1381⟩,⟨(R u49 Z2542 49),Z6540,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3489,Z7743,Z3489,Z3489⟩⟩,⟨⟨(R u1 Z426 1),(R Z4935 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1656 u88 88),Z5747,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u63 Z2820 63),Z6692,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3704⟩,⟨⟨Z784,(R Z5071 u78 78),Z784,Z784⟩,⟨(R u104 Z2076 104),Z6051,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z3062 127),Z7015,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3982⟩,⟨⟨Z1057,Z5256,Z1057,Z1057⟩,⟨Z2339,Z6254,Z2339,Z2339⟩,⟨(R u127 Z3253 127),(R Z7287 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4298 u22 22)⟩⟩,⟨⟨⟨Z194,(R (R Z4774 u36 36) u100 100),Z194,Z194⟩,⟨(R Z1415 u26 26),(R (R Z5454 u36 36) u100 100),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2598 49),Z6568,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3547,Z7793,Z3547,Z3547⟩⟩,⟨⟨Z590,(R Z4960 u76 76),Z590,Z590⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z5784 u36 36) u100 100),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u104 Z2902 104),(R Z6759 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3761⟩,⟨⟨Z917,(R Z5115 u78 78),Z917,Z917⟩,⟨(R u106 Z2164 106),Z6091,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3120 u92 92),(R Z7187 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩,(R (R (R Z4082 u36 36) u76 76) u100 100)⟩,⟨⟨(R (R Z1127 u82 82) u118 118),Z5308,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨(R u106 Z2380 106),Z6292,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3270 63),Z7389,(R u63 Z3270 63),(R u63 Z3270 63)⟩,Z4368⟩⟩,⟨⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4828 u36 36) u100 100),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1499,Z5596,Z1499,Z1499⟩,⟨(R Z2671 u36 36),Z6611,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3613,(R Z7844 u118 118),Z3613,Z3613⟩⟩,⟨⟨Z695,(R (R (R Z5002 u36 36) u76 76) u100 100),Z695,Z695⟩,⟨(R Z1894 u38 38),Z5870,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2986 u42 42),(R (R Z6905 u82 82) u92 92),(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3814⟩,⟨⟨Z970,(R (R (R Z5153 u36 36) u78 78) u100 100),Z970,Z970⟩,⟨(R u106 Z2183 106),(R Z6194 u82 82),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u127 Z3165 127),(R Z7238 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R (R Z4152 u36 36) u78 78) u100 100)⟩,⟨⟨(R u24 Z1188 24),(R Z5346 u22 22),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R Z2475 u40 40),Z6430,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3317,(R Z7643 u92 92),Z3317,Z3317⟩,Z4512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4560 u36 36) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1199 24),(R Z5351 u22 22),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u104 Z2491 104),(R Z6454 u92 92),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3326,(R (R Z7650 u92 92) u118 118),Z3326,Z3326⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4860 u36 36) u100 100),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1516,Z5607,Z1516,Z1516⟩,⟨Z2686,Z6620,Z2686,Z2686⟩,⟨Z3619,(R Z7852 u118 118),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z741 15),(R Z5011 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1907 102),(R Z5963 u82 82),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6912 u82 82),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩,Z3842⟩,⟨⟨(R u24 Z975 24),(R Z5182 u78 78),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2212,(R Z6200 u82 82),Z2212,Z2212⟩,⟨Z3189,(R (R Z7246 u82 82) u118 118),Z3189,Z3189⟩,(R Z4180 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4676,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1321 90),(R (R (R Z5376 u22 22) u36 36) u100 100),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u113 Z2530 113),(R Z6490 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3454,(R Z7677 u92 92),Z3454,Z3454⟩⟩,⟨⟨(R u24 Z356 24),(R (R Z4918 u76 76) u78 78),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5709 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2744 113),Z6674,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3665⟩,⟨⟨Z758,(R Z5054 u76 76),Z758,Z758⟩,⟨(R Z2002 u40 40),Z6018,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3025 63),(R (R Z6980 u92 92) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3875⟩,⟨⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z5221,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R (R Z2263 u36 36) u42 42),(R (R Z6227 u82 82) u118 118),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R Z3227 u118 118),(R Z7269 u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩,Z4250⟩⟩,⟨⟨⟨Z139,(R (R Z4735 u22 22) u76 76),Z139,Z139⟩,⟨Z1393,(R Z5415 u22 22),Z1393,Z1393⟩,⟨(R u49 Z2547 49),Z6554,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,(R Z7766 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4941 u22 22) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5763 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2841 127),(R Z6702 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3729⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R (R Z5078 u22 22) u36 36) u78 78) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2104 u42 42),Z6064,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3087,(R Z7029 u118 118),Z3087,Z3087⟩,(R (R Z4012 u36 36) u100 100)⟩,⟨⟨Z1069,Z5266,Z1069,Z1069⟩,⟨Z2347,Z6264,Z2347,Z2347⟩,⟨(R u127 Z3258 127),(R Z7333 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4312 u22 22)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4786 u22 22),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1468,(R (R Z5470 u36 36) u100 100),Z1468,Z1468⟩,⟨(R u113 Z2624 113),Z6583,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3575,Z7807,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z634 15),(R Z4980 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1788 u36 36),Z5824,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2921 49),(R Z6818 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3767⟩,⟨⟨Z948,(R (R (R Z5128 u36 36) u78 78) u100 100),Z948,Z948⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z6170 u82 82),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨(R u63 Z3127 63),(R Z7222 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4106 u76 76)⟩,⟨⟨(R u24 Z1135 24),(R Z5316 u22 22),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6314,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3291 127),(R (R Z7432 u92 92) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩,Z4452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4576 u36 36) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R Z5360 u22 22),(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨(R u49 Z2510 49),(R Z6459 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3359,(R Z7656 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4866 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1530,(R (R Z5616 u36 36) u100 100),Z1530,Z1530⟩,⟨(R Z2696 u100 100),Z6627,(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3635⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5019 u36 36) u76 76) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5983 u92 92),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R Z6916 u82 82),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩,Z3848⟩,⟨⟨Z980,(R Z5195 u22 22),Z980,Z980⟩,⟨Z2230,(R Z6211 u82 82),Z2230,Z2230⟩,⟨Z3197,(R Z7254 u82 82),Z3197,Z3197⟩,(R Z4192 u22 22)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4686,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1341,(R (R (R Z5380 u22 22) u36 36) u100 100),Z1341,Z1341⟩,⟨(R u113 Z2534 113),Z6514,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3462,(R Z7681 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u24 Z370 24),(R Z4922 u76 76),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5714 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6681 u118 118),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3680⟩,⟨⟨(R u15 Z762 15),(R Z5060 u78 78),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6026,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z3045 127),(R Z6999 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3881⟩,⟨⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z5243,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R u106 Z2280 106),(R Z6232 u82 82),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u63 Z3239 63),(R Z7279 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R Z4264 u22 22)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4751 u78 78),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1402,(R (R Z5433 u36 36) u100 100),Z1402,Z1402⟩,⟨(R u49 Z2551 49),Z6559,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3506,Z7775,Z3506,Z3506⟩⟩,⟨⟨(R (R Z562 u73 73) u76 76),(R (R Z4947 u22 22) u76 76),(R (R Z562 u73 73) u76 76),(R (R Z562 u73 73) u76 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5775 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2855,Z6707,Z2855,Z2855⟩,Z3745⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5086 u22 22) u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2109,Z6079,Z2109,Z2109⟩,⟨Z3099,(R Z7036 u118 118),Z3099,Z3099⟩,Z4044⟩,⟨⟨Z1074,(R (R Z5274 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2358,Z6276,Z2358,Z2358⟩,⟨(R u127 Z3263 127),(R Z7340 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R (R Z4330 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4791 u22 22),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1478,Z5497,Z1478,Z1478⟩,⟨(R u113 Z2635 113),Z6591,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3585,Z7814,Z3585,Z3585⟩⟩,⟨⟨(R (R Z669 u73 73) u78 78),(R Z4991 u76 76),(R (R Z669 u73 73) u78 78),(R (R Z669 u73 73) u78 78)⟩,⟨(R Z1813 u100 100),Z5855,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2953 113),(R Z6826 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3774⟩,⟨⟨Z952,(R Z5140 u78 78),Z952,Z952⟩,⟨(R u106 Z2176 106),(R Z6176 u82 82),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u127 Z3151 127),(R (R Z7230 u82 82) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4116 u76 76)⟩,⟨⟨Z1168,(R Z5324 u22 22),Z1168,Z1168⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6346,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),(R Z7572 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩,Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4584 u36 36) u100 100),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1235,(R Z5365 u22 22),Z1235,Z1235⟩,⟨(R u49 Z2518 49),(R Z6472 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3378,(R Z7662 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4906 u76 76) u78 78),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1537 90),Z5661,(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨Z2700,Z6659,Z2700,Z2700⟩,Z3642⟩,⟨⟨(R u79 Z749 79),(R Z5044 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z5994,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u90 Z3006 90),(R Z6971 u92 92),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3860⟩,⟨⟨Z984,(R Z5202 u22 22),Z984,Z984⟩,⟨Z2238,(R Z6216 u82 82),Z2238,Z2238⟩,⟨Z3210,(R Z7259 u82 82),Z3210,Z3210⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4704,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1350,(R Z5404 u22 22),Z1350,Z1350⟩,⟨(R u113 Z2538 113),Z6536,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3467,(R (R Z7687 u92 92) u118 118),Z3467,Z3467⟩⟩,⟨⟨(R u104 Z397 104),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1629,Z5739,Z1629,Z1629⟩,⟨Z2806,Z6686,Z2806,Z2806⟩,Z3699⟩,⟨⟨(R u15 Z766 15),(R Z5068 u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6038,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z3056 127),Z7010,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z3934 u36 36) u100 100)⟩,⟨⟨Z1051,Z5247,Z1051,Z1051⟩,⟨Z2313,(R Z6246 u92 92),Z2313,Z2313⟩,⟨(R u127 Z3250 127),(R Z7284 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R (R Z4274 u22 22) u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4768 u22 22),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨Z1412,Z5443,Z1412,Z1412⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6564 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3525,Z7786,Z3525,Z3525⟩⟩,⟨⟨(R Z586 u10 10),(R (R Z4951 u22 22) u76 76),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z5781 u36 36) u100 100),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u24 Z2872 24),Z6721,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3758⟩,⟨⟨(R Z887 u22 22),(R (R (R Z5092 u36 36) u78 78) u100 100),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2121,Z6087,Z2121,Z2121⟩,⟨Z3114,(R Z7184 u82 82),Z3114,Z3114⟩,(R Z4072 u76 76)⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u118 118),Z5302,(R (R (R Z1124 u82 82) u88 88) u118 118),(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨(R u102 Z2376 102),(R Z6287 u118 118),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u63 Z3267 63),Z7357,(R u63 Z3267 63),(R u63 Z3267 63)⟩,Z4356⟩⟩,⟨⟨⟨Z244,(R Z4798 u22 22),Z244,Z244⟩,⟨Z1491,Z5587,Z1491,Z1491⟩,⟨(R Z2668 u36 36),Z6607,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3595,Z7839,Z3595,Z3595⟩⟩,⟨⟨(R Z692 u10 10),(R Z4999 u76 76),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1871,Z5860,Z1871,Z1871⟩,⟨Z2961,Z6874,Z2961,Z2961⟩,Z3810⟩,⟨⟨Z966,(R Z5147 u78 78),Z966,Z966⟩,⟨(R u106 (R u74 Z2180 74) 106),(R (R Z6187 u82 82) u92 92),(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,⟨(R u127 Z3162 127),(R (R Z7235 u82 82) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4132 u78 78)⟩,⟨⟨(R Z1180 u88 88),(R Z5341 u22 22),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6412,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3299 127),(R Z7637 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩,Z4500⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4636,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u90 Z1265 90),(R Z5370 u22 22),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2526 113),(R Z6482 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3434,(R Z7666 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R (R Z4911 u36 36) u76 76) u78 78) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1550 u78 78),(R (R Z5671 u36 36) u100 100),(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R u49 Z2719 49),(R Z6665 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3649⟩,⟨⟨(R u79 Z753 79),(R Z5050 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1989,Z6012,Z1989,Z1989⟩,⟨(R u106 (R u90 Z3011 90) 106),(R Z6976 u92 92),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩,Z3866⟩,⟨⟨(R u24 Z988 24),(R Z5207 u22 22),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2248,(R Z6222 u82 82),Z2248,Z2248⟩,⟨Z3219,(R Z7264 u82 82),Z3219,Z3219⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4720,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1388 u92 92),(R Z5411 u22 22),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2543 49),Z6547,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3491,Z7754,Z3491,Z3491⟩⟩,⟨⟨(R Z429 u10 10),(R Z4936 u76 76),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5748,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u63 Z2826 63),(R Z6695 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3716⟩,⟨⟨(R u79 Z792 79),(R Z5072 u78 78),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z6054 u92 92),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u127 Z3063 127),Z7023,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z3986 u22 22)⟩,⟨⟨Z1058,Z5257,Z1058,Z1058⟩,⟨Z2342,Z6255,Z2342,Z2342⟩,⟨(R u127 Z3254 127),(R (R Z7288 u82 82) u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R Z4300 u22 22)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4780,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1416 u26 26),Z5460,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u49 Z2610 49),Z6570,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,(R Z7796 u118 118),Z3553,Z3553⟩⟩,⟨⟨(R Z591 u10 10),(R Z4962 u76 76),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5785 u36 36) u100 100),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6761 u82 82),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3762⟩,⟨⟨Z922,(R Z5116 u78 78),Z922,Z922⟩,⟨(R u106 Z2165 106),(R Z6094 u118 118),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z3121 u92 92),(R (R Z7190 u82 82) u92 92),(R Z3121 u92 92),(R Z3121 u92 92)⟩,(R (R (R Z4084 u36 36) u76 76) u100 100)⟩,⟨⟨(R (R (R Z1128 u82 82) u88 88) u118 118),Z5309,(R (R (R Z1128 u82 82) u88 88) u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨(R u102 Z2382 102),(R Z6302 u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3271 63),Z7394,(R u63 Z3271 63),(R u63 Z3271 63)⟩,Z4424⟩⟩,⟨⟨⟨(R (R Z273 u22 22) u38 38),Z4836,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1500,Z5597,Z1500,Z1500⟩,⟨Z2678,Z6612,Z2678,Z2678⟩,⟨Z3614,Z7845,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z730 15),(R Z5006 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1896 u38 38),Z5872,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2987 u26 26),(R Z6906 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3816⟩,⟨⟨(R u24 Z971 24),(R (R (R Z5154 u36 36) u78 78) u100 100),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2189,(R Z6195 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3166 127),(R Z7240 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4160 u78 78)⟩,⟨⟨(R u24 Z1189 24),(R Z5347 u22 22),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R Z2476 u40 40),Z6436,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3318,(R Z7644 u92 92),Z3318,Z3318⟩,(R (R Z4514 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4568 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1200 24),(R Z5352 u22 22),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u104 Z2498 104),(R Z6455 u92 92),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3328,(R Z7651 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R (R Z294 u66 66) u78 78),(R (R Z4862 u36 36) u100 100),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5613 u36 36) u100 100),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2688,(R Z6622 u118 118),Z2688,Z2688⟩,Z3620⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1923,Z5968,Z1923,Z1923⟩,⟨(R u106 Z2994 106),(R Z6913 u82 82),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3843⟩,⟨⟨(R u24 Z976 24),(R Z5189 u78 78),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2214,(R Z6202 u82 82),Z2214,Z2214⟩,⟨Z3194,(R Z7247 u82 82),Z3194,Z3194⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4678,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 (R u74 Z1324 74) 90),(R (R (R Z5377 u22 22) u36 36) u100 100),(R u90 (R u74 Z1324 74) 90),(R u90 (R u74 Z1324 74) 90)⟩,⟨(R u113 Z2531 113),(R Z6492 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,(R Z7678 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u24 Z359 24),(R (R Z4919 u76 76) u78 78),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5711 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2745 113),Z6676,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3666⟩,⟨⟨(R u15 Z759 15),(R Z5055 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2004 104),Z6019,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3030 63),(R Z6981 u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z3878⟩,⟨⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5235,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z6228 u82 82) u118 118),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R Z3228 u118 118),(R (R Z7270 u82 82) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩,(R Z4254 u22 22)⟩⟩,⟨⟨⟨Z141,(R Z4740 u76 76),Z141,Z141⟩,⟨Z1399,(R Z5416 u22 22),Z1399,Z1399⟩,⟨(R u49 Z2548 49),Z6555,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3500,Z7767,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R (R Z4942 u22 22) u36 36) u76 76) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5764 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2847 127),(R Z6703 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5083 u22 22) u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2105 u42 42),Z6068,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3091,Z7030,Z3091,Z3091⟩,Z4028⟩,⟨⟨Z1070,Z5267,Z1070,Z1070⟩,⟨Z2348,Z6270,Z2348,Z2348⟩,⟨(R u127 Z3259 127),(R Z7335 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4787 u22 22),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1469,(R (R Z5471 u36 36) u100 100),Z1469,Z1469⟩,⟨(R u113 Z2632 113),Z6584,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3578,Z7808,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1789 u36 36),Z5827,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2932 49),(R Z6819 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3769⟩,⟨⟨Z949,(R Z5134 u78 78),Z949,Z949⟩,⟨(R u106 (R u74 Z2172 74) 106),(R Z6171 u82 82),(R u106 (R u74 Z2172 74) 106),(R u106 (R u74 Z2172 74) 106)⟩,⟨(R u63 Z3128 63),(R (R Z7227 u82 82) u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4108 u76 76)⟩,⟨⟨(R u24 Z1136 24),(R (R (R Z5317 u22 22) u36 36) u100 100),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6330,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),(R Z7433 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩,Z4456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4578 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R Z5361 u22 22),(R u24 (R Z1204 u22 22) 24),(R u24 (R Z1204 u22 22) 24)⟩,⟨(R u49 Z2511 49),(R Z6460 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3372,(R (R Z7658 u92 92) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4867 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1531 90),(R (R Z5653 u36 36) u100 100),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R Z2697 u100 100),Z6628,(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3637⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1957 102),Z5990,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u106 Z3003 106),(R Z6920 u92 92),(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3849⟩,⟨⟨(R u24 Z981 24),(R Z5196 u22 22),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2231,(R Z6212 u82 82),Z2231,Z2231⟩,⟨Z3200,(R (R Z7255 u82 82) u118 118),Z3200,Z3200⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4688,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1343,(R (R (R Z5381 u22 22) u36 36) u100 100),Z1343,Z1343⟩,⟨(R u113 Z2535 113),Z6530,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3463,(R (R Z7683 u92 92) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u104 Z386 104),(R Z4924 u76 76),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1606,(R (R Z5715 u36 36) u100 100),Z1606,Z1606⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6682 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3684⟩,⟨⟨(R u15 Z763 15),(R Z5062 u78 78),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6027,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z3049 127),Z7005,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3882⟩,⟨⟨Z1023,Z5244,Z1023,Z1023⟩,⟨(R (R Z2293 u76 76) u100 100),Z6234,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u63 Z3247 63),(R (R Z7281 u82 82) u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R Z4268 u22 22)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4752 u22 22) u78 78),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1403,Z5439,Z1403,Z1403⟩,⟨(R u113 Z2569 113),Z6560,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3517,Z7782,Z3517,Z3517⟩⟩,⟨⟨Z583,(R (R Z4948 u22 22) u76 76),Z583,Z583⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5777 u36 36) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2859,Z6708,Z2859,Z2859⟩,Z3746⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5087 u22 22) u78 78),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u106 Z2110 106),Z6082,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3105,(R (R Z7176 u82 82) u92 92),Z3105,Z3105⟩,(R (R Z4052 u76 76) u78 78)⟩,⟨⟨Z1075,(R (R Z5275 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2364,Z6278,Z2364,Z2364⟩,⟨Z3264,(R (R Z7341 u92 92) u118 118),Z3264,Z3264⟩,(R (R Z4332 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4795 u22 22),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1480,Z5504,Z1480,Z1480⟩,⟨(R u113 Z2636 113),(R Z6595 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3589,(R Z7817 u118 118),Z3589,Z3589⟩⟩,⟨⟨Z680,(R (R (R Z4992 u36 36) u76 76) u100 100),Z680,Z680⟩,⟨(R Z1814 u100 100),Z5856,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2955 113),(R (R Z6827 u92 92) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3793⟩,⟨⟨Z960,(R Z5143 u78 78),Z960,Z960⟩,⟨(R u106 (R u74 Z2177 74) 106),(R Z6182 u82 82),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,⟨(R u127 Z3152 127),(R (R Z7232 u82 82) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4120 u76 76)⟩,⟨⟨(R Z1176 u88 88),(R Z5325 u22 22),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6402 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3296 127),Z7592,(R u127 Z3296 127),(R u127 Z3296 127)⟩,(R (R Z4476 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4588 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1259 u26 26),(R Z5367 u22 22),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2519 49),(R Z6474 u92 92),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3380,(R Z7663 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4908 u76 76) u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1539 90),(R (R Z5668 u36 36) u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2706 49),Z6660,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3644⟩,⟨⟨(R u79 Z750 79),(R Z5045 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1968 102),Z5996,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z6972 u92 92),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩,Z3861⟩,⟨⟨Z985,(R Z5204 u22 22),Z985,Z985⟩,⟨Z2240,(R Z6218 u82 82),Z2240,Z2240⟩,⟨Z3213,(R Z7260 u82 82),Z3213,Z3213⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4708,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1364,(R Z5406 u22 22),Z1364,Z1364⟩,⟨(R u113 Z2540 113),Z6538,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3472,Z7692,Z3472,Z3472⟩⟩,⟨⟨(R Z400 u88 88),(R Z4933 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5741,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u63 Z2814 63),Z6688,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3701⟩,⟨⟨(R u15 Z767 15),(R Z5069 u78 78),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6040,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z3057 127),Z7012,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3958⟩,⟨⟨Z1052,(R (R Z5248 u36 36) u100 100),Z1052,Z1052⟩,⟨Z2315,(R Z6248 u92 92),Z2315,Z2315⟩,⟨(R u127 Z3251 127),(R (R Z7285 u82 82) u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R (R Z4276 u22 22) u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),Z4769,(R (R (R Z191 u66 66) u76 76) u100 100),(R (R (R Z191 u66 66) u76 76) u100 100)⟩,⟨Z1413,(R (R Z5444 u36 36) u100 100),Z1413,Z1413⟩,⟨Z2594,Z6566,Z2594,Z2594⟩,⟨Z3536,Z7787,Z3536,Z3536⟩⟩,⟨⟨(R Z587 u10 10),(R Z4954 u76 76),(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5782 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u24 Z2874 24),(R Z6748 u82 82),(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3759⟩,⟨⟨(R Z888 u26 26),(R Z5100 u78 78),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z2135 u73 73),Z6088,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3118,(R Z7185 u82 82),Z3118,Z3118⟩,(R Z4076 u76 76)⟩,⟨⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z5303,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2377,Z6290,Z2377,Z2377⟩,⟨(R u63 Z3268 63),Z7376,(R u63 Z3268 63),(R u63 Z3268 63)⟩,Z4360⟩⟩,⟨⟨⟨Z247,(R (R Z4803 u36 36) u100 100),Z247,Z247⟩,⟨Z1496,(R (R Z5588 u36 36) u100 100),Z1496,Z1496⟩,⟨Z2669,Z6608,Z2669,Z2669⟩,⟨Z3596,(R Z7842 u118 118),Z3596,Z3596⟩⟩,⟨⟨(R Z693 u10 10),(R Z5000 u76 76),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R Z1892 u38 38),Z5864,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2965,Z6875,Z2965,Z2965⟩,Z3811⟩,⟨⟨Z967,(R (R (R Z5151 u36 36) u78 78) u100 100),Z967,Z967⟩,⟨(R u106 (R u74 Z2181 74) 106),(R (R Z6188 u82 82) u92 92),(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,⟨(R u127 Z3163 127),(R (R (R Z7236 u82 82) u92 92) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4140 u78 78)⟩,⟨⟨Z1181,(R (R (R Z5342 u22 22) u36 36) u100 100),Z1181,Z1181⟩,⟨Z2454,Z6415,Z2454,Z2454⟩,⟨(R u127 Z3300 127),(R Z7639 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩,Z4504⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4640,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1268 90),(R Z5371 u22 22),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2527 113),(R Z6484 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3437,(R Z7673 u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4915 u76 76) u78 78),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5704,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2738 113),(R Z6667 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3651⟩,⟨⟨(R u79 Z754 79),(R Z5051 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1990,Z6014,Z1990,Z1990⟩,⟨Z3018,(R Z6977 u92 92),Z3018,Z3018⟩,Z3868⟩,⟨⟨(R u24 Z989 24),Z5209,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2249,(R Z6223 u82 82),Z2249,Z2249⟩,⟨(R Z3224 u118 118),(R Z7266 u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩,Z4240⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4721,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1389 u92 92),(R Z5412 u22 22),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2544 49),Z6548,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3493,Z7760,Z3493,Z3493⟩⟩,⟨⟨Z512,(R (R Z4937 u22 22) u76 76),Z512,Z512⟩,⟨Z1659,Z5749,Z1659,Z1659⟩,⟨(R u127 Z2834 127),(R Z6696 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3719⟩,⟨⟨(R u79 Z794 79),(R (R Z5073 u22 22) u78 78),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2083,(R Z6056 u92 92),Z2083,Z2083⟩,⟨Z3071,(R Z7025 u118 118),Z3071,Z3071⟩,Z3992⟩,⟨⟨Z1059,(R (R Z5258 u36 36) u100 100),Z1059,Z1059⟩,⟨Z2343,Z6256,Z2343,Z2343⟩,⟨(R u127 Z3255 127),(R Z7289 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4304 u22 22)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4781,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1447,Z5463,Z1447,Z1447⟩,⟨(R u113 Z2621 113),Z6572,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3555,Z7803,Z3555,Z3555⟩⟩,⟨⟨Z618,(R Z4964 u76 76),Z618,Z618⟩,⟨Z1783,(R (R Z5786 u36 36) u100 100),Z1783,Z1783⟩,⟨Z2912,(R (R Z6762 u82 82) u118 118),Z2912,Z2912⟩,Z3763⟩,⟨⟨Z938,(R (R (R Z5117 u36 36) u78 78) u100 100),Z938,Z938⟩,⟨(R u106 (R u74 Z2166 74) 106),(R Z6095 u118 118),(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,⟨(R Z3122 u92 92),(R Z7194 u82 82),(R Z3122 u92 92),(R Z3122 u92 92)⟩,(R Z4092 u76 76)⟩,⟨⟨Z1129,Z5312,Z1129,Z1129⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6310,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u63 Z3272 63),(R Z7424 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩,Z4428⟩⟩,⟨⟨⟨Z276,(R (R Z4839 u36 36) u100 100),Z276,Z276⟩,⟨Z1503,(R (R Z5598 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2680,Z6615,Z2680,Z2680⟩,⟨Z3615,(R Z7846 u118 118),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z731 15),(R Z5008 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1899 102),Z5954,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6908 u82 82),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩,Z3817⟩,⟨⟨Z972,(R (R (R Z5155 u36 36) u78 78) u100 100),Z972,Z972⟩,⟨Z2191,(R Z6196 u82 82),Z2191,Z2191⟩,⟨Z3175,(R Z7243 u82 82),Z3175,Z3175⟩,(R Z4168 u78 78)⟩,⟨⟨(R u24 Z1190 24),(R Z5348 u22 22),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2477,Z6438,Z2477,Z2477⟩,⟨Z3320,(R Z7647 u92 92),Z3320,Z3320⟩,(R (R Z4516 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4572 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1201 24),(R (R (R Z5353 u22 22) u36 36) u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2503,(R Z6456 u92 92),Z2503,Z2503⟩,⟨Z3352,(R Z7652 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z300,(R (R Z4864 u36 36) u100 100),Z300,Z300⟩,⟨(R u90 Z1527 90),(R (R Z5614 u36 36) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2691,(R Z6623 u118 118),Z2691,Z2691⟩,Z3632⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5970,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u90 Z2995 90),(R Z6914 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3845⟩,⟨⟨(R u24 Z977 24),(R Z5190 u78 78),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2217,(R Z6203 u82 82),Z2217,Z2217⟩,⟨Z3195,(R Z7252 u82 82),Z3195,Z3195⟩,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4680,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 (R u74 Z1333 74) 90),(R (R (R Z5378 u22 22) u36 36) u100 100),(R u90 (R u74 Z1333 74) 90),(R u90 (R u74 Z1333 74) 90)⟩,⟨(R u113 Z2532 113),Z6494,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3458,(R Z7679 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4920 u76 76) u78 78),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5712 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2750 u118 118),Z6679,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3668⟩,⟨⟨(R u15 Z760 15),(R (R Z5057 u22 22) u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2009 104),(R Z6022 u118 118),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3035 63),Z6996,(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z3879⟩,⟨⟨(R (R Z1019 u82 82) u88 88),Z5236,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u106 Z2269 106),(R Z6230 u82 82),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R Z3229 u118 118),(R Z7271 u82 82),(R Z3229 u118 118),(R Z3229 u118 118)⟩,(R Z4255 u22 22)⟩⟩,⟨⟨⟨Z158,(R (R (R Z4741 u36 36) u76 76) u100 100),Z158,Z158⟩,⟨Z1400,(R Z5417 u22 22),Z1400,Z1400⟩,⟨(R u49 Z2549 49),Z6556,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3501,(R Z7768 u118 118),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4944 u22 22) u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5765 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2850 127),(R Z6704 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3735⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5084 u22 22) u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2107 u42 42),Z6070,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3094,(R Z7032 u118 118),Z3094,Z3094⟩,Z4036⟩,⟨⟨Z1071,(R (R Z5271 u36 36) u100 100),Z1071,Z1071⟩,⟨Z2351,Z6272,Z2351,Z2351⟩,⟨(R u127 Z3260 127),(R Z7338 u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩,Z4324⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4788 u22 22),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1470,(R (R Z5472 u36 36) u100 100),Z1470,Z1470⟩,⟨(R u113 Z2633 113),Z6588,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3579,(R Z7810 u118 118),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z659 79),(R Z4989 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1791,Z5828,Z1791,Z1791⟩,⟨(R u113 Z2940 113),(R Z6824 u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3771⟩,⟨⟨Z950,(R Z5136 u78 78),Z950,Z950⟩,⟨(R u106 Z2174 106),(R Z6172 u82 82),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u63 Z3138 63),(R (R Z7228 u82 82) u92 92),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R Z4112 u76 76)⟩,⟨⟨Z1155,(R Z5319 u22 22),Z1155,Z1155⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6332,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),Z7448,(R u127 Z3293 127),(R u127 Z3293 127)⟩,Z4460⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4580 u36 36) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z5362 u22 22),(R u24 (R Z1205 u22 22) 24),(R u24 (R Z1205 u22 22) 24)⟩,⟨(R u49 Z2514 49),(R Z6464 u92 92),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3375,(R Z7659 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4904 u76 76) u78 78),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1533 90),Z5659,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R Z2698 u100 100),Z6654,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3639⟩,⟨⟨(R u79 Z747 79),(R Z5042 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5991,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u90 Z3004 90),Z6928,(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3854⟩,⟨⟨(R u24 Z982 24),(R Z5197 u22 22),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2236,(R Z6214 u82 82),Z2236,Z2236⟩,⟨Z3201,(R Z7256 u82 82),Z3201,Z3201⟩,Z4196⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4692,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1345,(R Z5393 u22 22),Z1345,Z1345⟩,⟨(R u113 Z2536 113),Z6534,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3464,(R Z7684 u92 92),Z3464,Z3464⟩⟩,⟨⟨Z390,(R Z4925 u76 76),Z390,Z390⟩,⟨(R u24 Z1617 24),(R (R Z5716 u36 36) u100 100),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6683 u118 118),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3688⟩,⟨⟨(R u15 Z764 15),(R (R (R Z5063 u36 36) u78 78) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6034 u82 82),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z3050 127),(R Z7007 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3883⟩,⟨⟨(R Z1046 u22 22),Z5245,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2300,Z6242,Z2300,Z2300⟩,⟨(R u127 Z3248 127),(R Z7282 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R Z4270 u22 22)⟩⟩,⟨⟨⟨Z173,(R Z4757 u78 78),Z173,Z173⟩,⟨Z1404,Z5441,Z1404,Z1404⟩,⟨(R u113 Z2570 113),(R Z6562 u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3519,Z7783,Z3519,Z3519⟩⟩,⟨⟨Z584,(R (R Z4949 u22 22) u76 76),Z584,Z584⟩,⟨Z1712,(R (R Z5778 u36 36) u100 100),Z1712,Z1712⟩,⟨(R u24 Z2863 24),(R Z6711 u118 118),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3747⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5089 u78 78),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u106 Z2112 106),Z6083,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3108,(R Z7180 u82 82),Z3108,Z3108⟩,(R (R Z4058 u22 22) u76 76)⟩,⟨⟨Z1110,(R (R Z5276 u36 36) u100 100),Z1110,Z1110⟩,⟨(R (R Z2369 u38 38) u42 42),Z6280,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u63 Z3265 63),(R Z7342 u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4796 u22 22),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1481,Z5505,Z1481,Z1481⟩,⟨Z2647,Z6599,Z2647,Z2647⟩,⟨Z3591,(R Z7835 u118 118),Z3591,Z3591⟩⟩,⟨⟨Z686,(R Z4997 u76 76),Z686,Z686⟩,⟨(R Z1815 u100 100),Z5857,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2956 113),(R Z6828 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3794⟩,⟨⟨Z964,(R Z5144 u78 78),Z964,Z964⟩,⟨(R u106 (R u74 Z2178 74) 106),(R Z6184 u82 82),(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,⟨(R u127 Z3153 127),(R (R Z7233 u82 82) u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R (R Z4126 u22 22) u78 78)⟩,⟨⟨(R Z1177 u88 88),(R Z5326 u22 22),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6410,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3297 127),(R Z7633 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4628,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1260 u26 26),(R Z5368 u22 22),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2524 49),(R Z6476 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3403,(R Z7664 u92 92),Z3403,Z3403⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4909 u76 76) u78 78),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1541,(R (R Z5669 u36 36) u100 100),Z1541,Z1541⟩,⟨(R u49 Z2707 49),Z6662,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3645⟩,⟨⟨(R u79 Z751 79),(R Z5047 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5999,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u90 Z3009 90),(R Z6973 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3863⟩,⟨⟨Z986,(R Z5205 u22 22),Z986,Z986⟩,⟨Z2241,(R Z6219 u82 82),Z2241,Z2241⟩,⟨Z3215,(R Z7261 u82 82),Z3215,Z3215⟩,(R (R Z4214 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4712,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1366,(R Z5408 u22 22),Z1366,Z1366⟩,⟨Z2541,Z6539,Z2541,Z2541⟩,⟨Z3488,Z7736,Z3488,Z3488⟩⟩,⟨⟨(R u1 Z424 1),(R Z4934 u76 76),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5746,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u63 Z2815 63),Z6690,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3703⟩,⟨⟨(R u15 Z768 15),(R Z5070 u78 78),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6042,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z3061 127),(R Z7014 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z3980 u78 78)⟩,⟨⟨Z1053,Z5254,Z1053,Z1053⟩,⟨Z2319,Z6250,Z2319,Z2319⟩,⟨(R u127 Z3252 127),(R Z7286 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4292 u22 22)⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u76 76) u100 100),Z4773,(R (R (R Z193 u66 66) u76 76) u100 100),(R (R (R Z193 u66 66) u76 76) u100 100)⟩,⟨Z1414,Z5452,Z1414,Z1414⟩,⟨(R u49 Z2597 49),Z6567,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3540,(R Z7789 u118 118),Z3540,Z3540⟩⟩,⟨⟨(R Z588 u10 10),(R (R (R Z4956 u36 36) u76 76) u100 100),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5783 u36 36) u100 100),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u104 Z2891 104),(R (R Z6752 u82 82) u92 92),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3760⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5101 u78 78),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u106 Z2163 106),Z6090,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R Z3119 u92 92),(R (R Z7186 u82 82) u118 118),(R Z3119 u92 92),(R Z3119 u92 92)⟩,(R Z4080 u76 76)⟩,⟨⟨(R (R Z1126 u88 88) u118 118),Z5306,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6291,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3269 63),(R Z7386 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩,Z4364⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4827,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1497,Z5595,Z1497,Z1497⟩,⟨(R Z2670 u36 36),Z6610,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3602,Z7843,Z3602,Z3602⟩⟩,⟨⟨(R Z694 u10 10),(R Z5001 u76 76),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1893 u38 38),Z5869,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2966,(R Z6901 u82 82),Z2966,Z2966⟩,Z3813⟩,⟨⟨Z969,(R (R (R Z5152 u36 36) u78 78) u100 100),Z969,Z969⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z6190 u82 82),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,⟨(R u127 Z3164 127),(R (R Z7237 u82 82) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4144 u78 78)⟩,⟨⟨(R u24 Z1187 24),(R Z5344 u22 22),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2467,Z6416,Z2467,Z2467⟩,⟨Z3316,(R (R Z7641 u92 92) u118 118),Z3316,Z3316⟩,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4644,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1287 u73 73),(R Z5372 u22 22),(R Z1287 u73 73),(R Z1287 u73 73)⟩,⟨(R u113 Z2528 113),(R (R Z6486 u92 92) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3451,(R Z7674 u92 92),Z3451,Z3451⟩⟩,⟨⟨Z349,(R (R Z4916 u76 76) u78 78),Z349,Z349⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5705,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2739 113),(R Z6668 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3661⟩,⟨⟨(R u79 Z755 79),(R Z5052 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1996,Z6015,Z1996,Z1996⟩,⟨(R u63 Z3023 63),(R Z6978 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3873⟩,⟨⟨Z990,Z5210,Z990,Z990⟩,⟨Z2252,(R Z6224 u82 82),Z2252,Z2252⟩,⟨(R Z3225 u118 118),(R Z7267 u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩,Z4242⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4724,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1390 u92 92),(R Z5413 u22 22),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2545 49),Z6551,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3495,(R Z7761 u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4939 u22 22) u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5751,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2837 127),Z6699,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3725⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z5075 u22 22) u78 78),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z2095,Z6062,Z2095,Z2095⟩,⟨Z3085,Z7026,Z3085,Z3085⟩,Z4000⟩,⟨⟨Z1063,Z5264,Z1063,Z1063⟩,⟨Z2344,Z6262,Z2344,Z2344⟩,⟨(R u127 Z3256 127),(R (R Z7290 u82 82) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R Z4306 u22 22)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4783,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1452,(R (R Z5467 u36 36) u100 100),Z1452,Z1452⟩,⟨(R u113 Z2622 113),Z6579,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3560,Z7804,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z621 15),(R Z4965 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1786 u36 36),(R (R Z5787 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2917 49),(R Z6767 u92 92),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3764⟩,⟨⟨Z940,(R Z5125 u78 78),Z940,Z940⟩,⟨(R u106 (R u74 Z2169 74) 106),Z6098,(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,⟨(R Z3123 u92 92),(R Z7197 u82 82),(R Z3123 u92 92),(R Z3123 u92 92)⟩,(R Z4098 u76 76)⟩,⟨⟨(R u24 Z1130 24),(R Z5314 u22 22),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u106 Z2386 106),Z6311,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3273 63),(R Z7429 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R (R Z4432 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u102 Z277 102),(R (R Z4849 u36 36) u100 100),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1504,Z5605,Z1504,Z1504⟩,⟨Z2682,Z6616,Z2682,Z2682⟩,⟨Z3616,(R Z7848 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z734 15),(R Z5009 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1905 102),Z5955,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6909 u82 82),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩,Z3823⟩,⟨⟨Z973,(R (R (R Z5156 u36 36) u78 78) u100 100),Z973,Z973⟩,⟨Z2203,(R Z6198 u82 82),Z2203,Z2203⟩,⟨Z3177,(R Z7244 u82 82),Z3177,Z3177⟩,(R Z4172 u78 78)⟩,⟨⟨(R u24 Z1191 24),(R Z5349 u22 22),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R Z2478 u40 40),Z6440,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3322,(R Z7648 u92 92),Z3322,Z3322⟩,Z4544⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23199 ok23199)
