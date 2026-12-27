import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s40300 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 1098993765584617508) (lf 57349)) (node (lf 270365) (lf 1135009371618508858) (lf 270365) (lf 270365)) (node (lf 180324605132808) (lf 7896026211044618059816) (lf 180324605132808) (lf 180324605132808)) (node (lf 16980484269) (lf 1098953083654012936) (lf 16980484269) (lf 16980484269))) (node (node (lf 756683911430455428) (lf 3441009) (lf 1098976173398310960) (lf 756683911430455428)) (node (lf 12349415560) (lf 6862963493724590800912) (lf 12349415560) (lf 12349415560)) (node (lf 46734814781461) (lf 9297978763947629002798) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028053) (lf 972858892767887372) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 82208726765350394861289480) (lf 95668450738200) (lf 107764488110136) (lf 82208726765350394861289480)) (node (lf 26941055115281) (lf 783720896249823256) (lf 26941055115281) (lf 26941055115281)) (node (lf 12765696388194831515674) (lf 9298276025712291807322) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16846119099) (lf 118757188206612) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450345598984) (lf 1116985077504344104) (lf 134156257230956) (lf 10330428900450345598984)) (node (lf 8120639513) (lf 7895981168451274506268) (lf 8120639513) (lf 8120639513)) (node (lf 7852564517) (lf 1004411580500721714) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 1062930883168501780) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3260741) (lf 101166210285606) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 1117010366271782998) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624713357) (lf 9150548923247225389096) (lf 13624713357) (lf 13624713357)) (node (lf 16040714415) (lf 891787497708060680) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624254603) (lf 3375485) (lf 118760543928368) (lf 13624254603)) (node (lf 6862972516324592599178) (lf 8043600150440423374864) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 134704470319253) (lf 9298122879135705120814) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986798647) (lf 8707610877302113878028) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570256915) (lf 131948912074776) (lf 1062968271664152632) (lf 5570256915)) (node (lf 133603213598867) (lf 1080959575597105176) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725718556701) (lf 1099000913752653832) (lf 68725718556701) (lf 68725718556701)) (node (lf 17249050845) (lf 882786895388868628) (lf 17249050845) (lf 17249050845))) (node (node (lf 12550627467) (lf 981879287706239020) (lf 12550627467) (lf 12550627467)) (node (lf 12550758555) (lf 7822239228152575868956) (lf 12550758555) (lf 12550758555)) (node (lf 16577781927) (lf 1004413780866187334) (lf 16577781927) (lf 16577781927)) (node (lf 3244315) (lf 11408850980) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9463472261) (lf 3162451) (lf 118758664699946) (lf 9463472261)) (node (lf 8486322021408760414342) (lf 819734300642705424) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532717255) (lf 6863008545114027376684) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175186156) (lf 7305739390291907379208) (lf 16175186156) (lf 16175186156))) (node (node (lf 9731940491) (lf 94568939282476) (lf 1098999263142838320) (lf 9731940491)) (node (lf 11068262641749675245580) (lf 8855401004873196158992) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9003002018649834291348) (lf 8855401025763917086774) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 113643749955258445950943288) (lf 801717706465624076) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1677893637) (lf 819744752848519196) (lf 1098997069488488516) (lf 1677893637)) (node (lf 1387139474911428628) (lf 954876376337989656) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 193522637176864) (lf 122606686879780) (lf 193522637176864) (lf 193522637176864)) (node (lf 2105567) (lf 7231952420594004721684) (lf 2105567) (lf 2105567))) (node (node (lf 10537361549) (lf 963865988708352046) (lf 10537361549) (lf 10537361549)) (node (lf 516143) (lf 8855392004271011168284) (lf 516143) (lf 516143)) (node (lf 8255266891) (lf 122610312216668) (lf 8255266891) (lf 8255266891)) (node (lf 3309861) (lf 882803388063301668) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 111062083518506) (lf 11208351879)) (node (lf 31338833158153) (lf 8043483056850111528976) (lf 31338833158153) (lf 31338833158153)) (node (lf 118211795902611) (lf 8855392013067104190508) (lf 118211795902611) (lf 118211795902611)) (node (lf 16309182643) (lf 115457848393736) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956875) (lf 878304191582781456) (lf 115460666966066) (lf 9731956875)) (node (lf 91277957943850287122137102) (lf 963856087935844376) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 136903762043093) (lf 9298239979323086733370) (lf 136903762043093) (lf 136903762043093)) (node (lf 1153058410315055288) (lf 9396092940) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 5838675991) (lf 1135014318951071772) (lf 129755928952906) (lf 5838675991)) (node (lf 135802102669479) (lf 1135043453861691416) (lf 135802102669479) (lf 135802102669479)) (node (lf 1990891) (lf 1004411579695415334) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 9002902902068126203924) (lf 17249050865) (lf 17249050865))) (node (node (lf 516111) (lf 1116992774085738550) (lf 516111) (lf 516111)) (node (lf 1026937276495052932) (lf 7822194198753371848744) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13429734148749317144620) (lf 81372987424776) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3457325) (lf 118760409694244) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155659) (lf 3506487) (lf 134154915053604) (lf 155659)) (node (lf 10805813393) (lf 1080977171206242382) (lf 10805813393) (lf 10805813393)) (node (lf 50033081278475) (lf 7822257249148155150376) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211047) (lf 91268592222216) (lf 7584211047) (lf 7584211047))) (node (node (lf 92368641532038) (lf 3539313) (lf 990893079265738800) (lf 92368641532038)) (node (lf 32438613270539) (lf 8043555114444149587984) (lf 32438613270539) (lf 32438613270539)) (node (lf 64327672045589) (lf 9150422825756193669166) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982863588) (lf 747674506507878412) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10035244966473436872712) (lf 102265520603160) (lf 8707746009480191049784) (lf 10035244966473436872712)) (node (lf 11215841098488869093392) (lf 954857684640038936) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8191345281055680184474) (lf 122604673597448) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558109) (lf 747678905225494548) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1946378251) (lf 783720904101576748) (lf 129756868477032) (lf 1946378251)) (node (lf 136901614297257) (lf 9297933718055750565916) (lf 136901614297257) (lf 136901614297257)) (node (lf 16443547845) (lf 1004411580903374904) (lf 16443547845) (lf 16443547845)) (node (lf 3408145) (lf 91262686642212) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7158066364012550996100) (lf 3424585) (lf 108862791794726) (lf 7158066364012550996100)) (node (lf 88859811084653856798556166) (lf 1135026963804553306) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832672909) (lf 9150666016837537234984) (lf 14832672909) (lf 14832672909)) (node (lf 62129856913457) (lf 74773770403848) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 14093533232) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 7822257235954015617040) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134704738771141) (lf 9150666020136072118318) (lf 134704738771141) (lf 134704738771141)) (node (lf 16712130775) (lf 93467883945996) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013707411) (lf 138546786885656) (lf 9003074058645175894072) (lf 12013707411)) (node (lf 1089973376418857106) (lf 927841584031383576) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 121510733455517) (lf 14966423564) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980484317) (lf 990873288056373268) (lf 16980484317) (lf 16980484317))) (node (node (lf 1286173) (lf 1080971124496269356) (lf 1286173) (lf 1286173)) (node (lf 1126002723126591642) (lf 9150404801462079504412) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7047274537) (lf 1062972120894373958) (lf 7047274537) (lf 7047274537)) (node (lf 3473693) (lf 1098971775351734308) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 7231925411090868355114) (lf 13221601413)) (node (lf 31338833174565) (lf 963849490866044944) (lf 31338833174565) (lf 31338833174565)) (node (lf 1071978770998050958) (lf 8043600165833586163756) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1990771) (lf 828737105206640648) (lf 1990771) (lf 1990771))) (node (node (lf 9731940485) (lf 107212047581200) (lf 101167015591986) (lf 9731940485)) (node (lf 11068532859376786243596) (lf 9150566924451595370512) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311441748167) (lf 9150666024534118629430) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710125199416) (lf 8707691942095406694412) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5704491029) (lf 927831143905607708) (lf 9003074065242245660740) (lf 5704491029)) (node (lf 1499191) (lf 963886874261880856) (lf 1499191) (lf 1499191)) (node (lf 876647) (lf 122607894986788) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 828743702276407316) (lf 2023663) (lf 2023663))) (node (node (lf 10805813389) (lf 1080959579020197934) (lf 10805813389) (lf 10805813389)) (node (lf 17181376672) (lf 8855401011470265925660) (lf 17181376672) (lf 17181376672)) (node (lf 15906726091) (lf 630578717038575624) (lf 15906726091) (lf 15906726091)) (node (lf 3309863) (lf 97863514603556) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3228003) (lf 129753781469226) (lf 13356032135)) (node (lf 57728186064937) (lf 6346436645261274316816) (lf 57728186064937) (lf 57728186064937)) (node (lf 133605361377491) (lf 9150548925446248644652) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389566579) (lf 129751499767816) (lf 8389566579) (lf 8389566579))) (node (node (lf 11745222795) (lf 981891930814890000) (lf 129754318340146) (lf 11745222795)) (node (lf 131403384971407) (lf 1134992876326060056) (lf 131403384971407) (lf 131403384971407)) (node (lf 136354006221012) (lf 9298276019115222040654) (lf 136354006221012) (lf 136354006221012)) (node (lf 8389615723) (lf 1062968268711362572) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159251) (lf 783718705078321192) (lf 14093713490) (lf 12282159251)) (node (lf 1107986675685277846) (lf 6862945485923151052828) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1990819) (lf 1004403883382341674) (lf 1990819) (lf 1990819)) (node (lf 2105585) (lf 14496727060) (lf 2105585) (lf 2105585))) (node (node (lf 1319055) (lf 927843788759089210) (lf 1319055) (lf 1319055)) (node (lf 5302181895) (lf 9150359772062875484200) (lf 5302181895) (lf 5302181895)) (node (lf 139104396091627) (lf 9002677715489687502856) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440943) (lf 13288128548) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 134148204068900) (lf 1204357)) (node (lf 303139) (lf 1135020368882270286) (lf 303139) (lf 303139)) (node (lf 14698537163) (lf 8855364989270316662824) (lf 14698537163) (lf 14698537163)) (node (lf 16175194347) (lf 7231889363602151653384) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885787659) (lf 3408249) (lf 891820483057057840) (lf 2885787659)) (node (lf 90068884478223274941366282) (lf 6715398548333900709904) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311307530437) (lf 9298086850338686091310) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135043461982748884) (lf 882782497342259212) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 720655664502898824) (lf 116559171977240) (lf 9002920936257845018680) (lf 720655664502898824)) (node (lf 11216124826914795094032) (lf 1116987273641295896) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1810525) (lf 1004403881100640264) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227553884) (lf 6789167512429386874900) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3959644171) (lf 837764099630121004) (lf 3959644171) (lf 3959644171)) (node (lf 11584834533905444192282) (lf 7822203199355556839452) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7047274567) (lf 1099000916973879352) (lf 7047274567) (lf 7047274567)) (node (lf 3522833) (lf 118758396182564) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483101701) (lf 3260747) (lf 134151559610406) (lf 2483101701)) (node (lf 127005338443943) (lf 1135039058432458864) (lf 127005338443943) (lf 127005338443943)) (node (lf 120959836651660) (lf 6862972516317008347180) (lf 120959836651660) (lf 120959836651660)) (node (lf 13577380161132323242088) (lf 7231925392399170682888) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 24740152582149) (lf 3383707) (lf 15838576688) (lf 24740152582149)) (node (lf 59926672416811) (lf 9297996761853464100880) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510330671253) (lf 8855274924974350483510) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 9002776796880513089548) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 756694358065217564) (lf 9002902928456405270596) (lf 12013756563)) (node (lf 7852204083) (lf 1116992771199516696) (lf 7852204083) (lf 7852204083)) (node (lf 14832803997) (lf 1004400583371014164) (lf 14832803997) (lf 14832803997)) (node (lf 1056879) (lf 7231925398996240449556) (lf 1056879) (lf 1056879))) (node (node (lf 10477894764999764770828) (lf 1116999921515298860) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12550774941) (lf 9150422815860589019164) (lf 12550774941) (lf 12550774941)) (node (lf 66528037642281) (lf 1099000918181838922) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440927) (lf 108856349163556) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 9002812842170206535722) (lf 2617319431)) (node (lf 26940786663433) (lf 1134986279256260624) (lf 26940786663433) (lf 26940786663433)) (node (lf 50033618231379) (lf 7822257251347178405932) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896947) (lf 972885280778911752) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537246853) (lf 878294295977984016) (lf 107764085456946) (lf 10537246853)) (node (lf 15906218125) (lf 9298275985030361579536) (lf 15906218125) (lf 15906218125)) (node (lf 119311441649815) (lf 8855392020763685584954) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956283609) (lf 8707745985290935238668) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85771907383428) (lf 981874339434151964) (lf 129755660517446) (lf 85771907383428)) (node (lf 93694038668630720082395158) (lf 1135023662652096536) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1925349) (lf 1826852) (lf 1925349) (lf 1925349)) (node (lf 2105473) (lf 107762072190996) (lf 2105473) (lf 2105473))) (node (node (lf 14832345229) (lf 1135014320159031342) (lf 14832345229) (lf 14832345229)) (node (lf 680003) (lf 9298140883638609985564) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 630578721601978376) (lf 16846250155) (lf 16846250155)) (node (lf 3506473) (lf 945857082320945188) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1677795333) (lf 3211625) (lf 1062942977796407338) (lf 1677795333)) (node (lf 89464347826477860678582308) (lf 7822176171160722800656) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8929188018558074372242) (lf 9150666019036560490540) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8121131093) (lf 1062924286098735112) (lf 8121131093) (lf 8121131093))) (node (node (lf 13892968591) (lf 1134996725959720976) (lf 118759202029618) (lf 13892968591)) (node (lf 130853629149326) (lf 837761893560287256) (lf 130853629149326) (lf 130853629149326)) (node (lf 51133398278219) (lf 9298140914424935563348) (lf 51133398278219) (lf 51133398278219)) (node (lf 114248065300118170422165562) (lf 747678904554389524) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 14429905047) (lf 878304193193394216) (lf 1769576) (lf 14429905047)) (node (lf 3825655849) (lf 8855193845887406506012) (lf 3825655849) (lf 3825655849)) (node (lf 7315726437) (lf 1099000916034355242) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 134150351650836) (lf 3260675) (lf 3260675))) (node (node (lf 1826971) (lf 963877535123947578) (lf 1826971) (lf 1826971)) (node (lf 963883583311200390) (lf 7822203205952626606120) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726061) (lf 801715503818375176) (lf 15906726061) (lf 15906726061)) (node (lf 3178801) (lf 1098987168514752548) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 91266444820518) (lf 1204359)) (node (lf 1368227) (lf 1117009268907638868) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 8855392010868080934952) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 8707628889501600137224) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 3506553) (lf 990899676335603760) (lf 5033517067)) (node (lf 129204361732267) (lf 8855220860888101011472) (lf 129204361732267) (lf 129204361732267)) (node (lf 134705007206611) (lf 9150539919346505515054) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147479) (lf 76972793561100) (lf 8121147479) (lf 8121147479))) (node (node (lf 87970662154376) (lf 117660831105048) (lf 129754720993336) (lf 87970662154376)) (node (lf 7717969971) (lf 927837185984806936) (lf 7717969971) (lf 7717969971)) (node (lf 68725718605853) (lf 14966390792) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599005) (lf 8707628896098669903892) (lf 16980599005) (lf 16980599005))) (node (node (lf 10537361547) (lf 954857689941966892) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124557991190806554) (lf 9150368772665060474908) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6912794663) (lf 1004418178778546244) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 801734195516096548) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3440975) (lf 9003074048749571244070) (lf 4630618117)) (node (lf 127005875364007) (lf 702640708586242064) (lf 127005875364007) (lf 127005875364007)) (node (lf 129757137633420) (lf 8043564137036567134252) (lf 129757137633420) (lf 129757137633420)) (node (lf 13577380161132323209264) (lf 801715507442368520) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 9887652997286160605194) (lf 3539327) (lf 120960775323696) (lf 9887652997286160605194)) (node (lf 26941055082509) (lf 8043735258429244735504) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117540287063797563540) (lf 8043735279319965663286) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2039929) (lf 76972793659404) (lf 2039929) (lf 2039929))) (node (node (lf 1220629) (lf 774704902311346204) (lf 129755526299716) (lf 1220629)) (node (lf 3825508373) (lf 981886979388424216) (lf 3825508373) (lf 3825508373)) (node (lf 1827031) (lf 14966489108) (lf 1827031) (lf 1827031)) (node (lf 14093889000144529899582) (lf 972875385979420692) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 10478164980977407000588) (lf 878301994572759086) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2072733) (lf 9150512887853136592924) (lf 2072733) (lf 2072733)) (node (lf 1925227) (lf 15839518828) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 6979715108) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 882798992432857130) (lf 9597689991)) (node (lf 57727112241161) (lf 6715317483540607893520) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438002440724053245970) (lf 9150422824656682041388) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 108860778528776) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973579) (lf 878297594512916496) (lf 9002893911361545863218) (lf 1140973579)) (node (lf 26941189316623) (lf 819740897712504856) (lf 26941189316623) (lf 26941189316623)) (node (lf 8191327264458147414166) (lf 9298122885732774887482) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315284696) (lf 111060070252556) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 116558702747780) (lf 1116982328255512604) (lf 1062958370959196230) (lf 116558702747780)) (node (lf 101717107957927) (lf 1117012562409111576) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925351) (lf 134155384815652) (lf 1925351) (lf 1925351)) (node (lf 8658034801) (lf 9002893894868871446548) (lf 8658034801) (lf 8658034801))) (node (node (lf 270351) (lf 954870335600754742) (lf 270351) (lf 270351)) (node (lf 1728707) (lf 6420241649148895789096) (lf 1728707) (lf 1728707)) (node (lf 68726792478765) (lf 6567707497755597504520) (lf 68726792478765) (lf 68726792478765)) (node (lf 3326251) (lf 1062950674377408548) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2751668233) (lf 3342701) (lf 11945787440) (lf 2751668233)) (node (lf 12349415590) (lf 9150341744470226436112) (lf 12349415590) (lf 12349415590)) (node (lf 51132995625029) (lf 7822239238048180518958) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028083) (lf 666609713886167052) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 26939175854093) (lf 92369915805720) (lf 8707854092572713254962) (lf 26939175854093)) (node (lf 62125695688749) (lf 981877083783626776) (lf 62125695688749) (lf 62125695688749)) (node (lf 67626072694859) (lf 9150666042126304673878) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980598971) (lf 828743699055018004) (lf 16980598971) (lf 16980598971))) (node (node (lf 84626873552489231146975240) (lf 1080956277062172707) (lf 129757136912476) (lf 84626873552489231146975240)) (node (lf 66524279136297) (lf 6715389547731715719196) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852630117) (lf 14967046192) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 118757188763668) (lf 3326211) (lf 3326211))) (node (node (lf 999887088542466190) (lf 1116994970222805027) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 7047012421) (lf 9150368779262130241576) (lf 7047012421) (lf 7047012421)) (node (lf 16980517101) (lf 9127100424) (lf 16980517101) (lf 16980517101)) (node (lf 3326257) (lf 14764703780) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 120960775323684) (lf 90117)) (node (lf 2214797329) (lf 1135014320964337722) (lf 2214797329) (lf 2214797329)) (node (lf 180326886850568) (lf 8855256902879259574312) (lf 180326886850568) (lf 180326886850568)) (node (lf 9298240007368016167084) (lf 747672308155727880) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 79174032212100) (lf 3457393) (lf 882806686598234160) (lf 79174032212100)) (node (lf 1400875) (lf 7600833256674315042832) (lf 1400875) (lf 1400875)) (node (lf 64327135158293) (lf 7822257252446690033710) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641205973) (lf 666609717644263436) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10035172900632860393480) (lf 107214061027352) (lf 7748515317645549535288) (lf 10035172900632860393480)) (node (lf 62125695672361) (lf 819749693805658136) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510733439179) (lf 9298276037806919712880) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 81370840072212) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428900450345582600) (lf 1116999921246863400) (lf 1098997070428012626) (lf 10330428900450345582600)) (node (lf 66524279021593) (lf 8043555121041219354652) (lf 66524279021593) (lf 66524279021593)) (node (lf 6778560549) (lf 122610043469874) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 1098959680724336660) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3293509) (lf 828753597881057318) (lf 1597579)) (node (lf 1368103) (lf 1117010368419266646) (lf 1368103) (lf 1368103)) (node (lf 15906611403) (lf 8855419032465845207080) (lf 15906611403) (lf 15906611403)) (node (lf 8855513644349823500462) (lf 9127198728) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476787339) (lf 3391869) (lf 108858631045168) (lf 11476787339)) (node (lf 8633913991695816810658) (lf 8855256889685120040976) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 121510599237829) (lf 8855419035764380090414) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986667575) (lf 765688905688498188) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570453523) (lf 131954482479128) (lf 9003002001051137835064) (lf 5570453523)) (node (lf 837769598262853778) (lf 1116988373152940056) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12839492372788973043740) (lf 1004393985764278284) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104664527069) (lf 9932505108) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698111115) (lf 981891932693938220) (lf 14698111115) (lf 14698111115)) (node (lf 16845856939) (lf 7896026204447548293148) (lf 16845856939) (lf 16845856939)) (node (lf 15503777959) (lf 14966898758) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 118758664650788) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3227987) (lf 93465468076074) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 837748699420622864) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813078204559) (lf 7600878308063751618604) (lf 113813078204559) (lf 113813078204559)) (node (lf 140753663541484) (lf 101164197019656) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10537246859) (lf 102265520676922) (lf 129749620686896) (lf 10537246859)) (node (lf 11068532859376786292772) (lf 9150548910053085855760) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1761367) (lf 8855419040162426601526) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 8707664920497642422284) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 46730922074117) (lf 878301993364799516) (lf 9003002007648207601732) (lf 46730922074117)) (node (lf 1387172460663029796) (lf 1080977167783411736) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 193522637176864) (lf 122606955348004) (lf 193522637176864) (lf 193522637176864)) (node (lf 2056439) (lf 101165002326036) (lf 2056439) (lf 2056439))) (node (node (lf 14832345243) (lf 963877534318641198) (lf 14832345243) (lf 14832345243)) (node (lf 1515681) (lf 9150539909450900865052) (lf 1515681) (lf 1515681)) (node (lf 7181262891) (lf 129757339123820) (lf 7181262891) (lf 7181262891)) (node (lf 3326245) (lf 891810587452260388) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 14496907306) (lf 13355835527)) (node (lf 57728185999397) (lf 8855139796094808195088) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605361361107) (lf 9150539918246993887276) (lf 133605361361107) (lf 133605361361107)) (node (lf 9224480056519836713138) (lf 14496628744) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956871) (lf 927831143100301328) (lf 14496972850) (lf 9731956871)) (node (lf 91277957943849737030778894) (lf 981870486713761816) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 136354006221012) (lf 9298276008120105762874) (lf 136354006221012) (lf 136354006221012)) (node (lf 1153058410180837560) (lf 129751768203276) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 3691175955) (lf 774711505823563816) (lf 134153975529546) (lf 3691175955)) (node (lf 135801968418983) (lf 6346436651858344083484) (lf 135801968418983) (lf 135801968418983)) (node (lf 1925315) (lf 1004413778718703654) (lf 1925315) (lf 1925315)) (node (lf 2105597) (lf 111060607123476) (lf 2105597) (lf 2105597))) (node (node (lf 10551816850932691550222) (lf 1116999922186387510) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1630279) (lf 7895981175048344272936) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314407980) (lf 972858892499451912) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3506477) (lf 107759119400996) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 120953259130916) (lf 77978150488493595035746308)) (node (lf 1319069) (lf 1117005968225271886) (lf 1319069) (lf 1319069)) (node (lf 12175256455500754599946) (lf 8855274917277769089064) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211023) (lf 972868788104249352) (lf 7584211023) (lf 7584211023))) (node (node (lf 92368641532036) (lf 3277173) (lf 101162049536048) (lf 92368641532036)) (node (lf 58827831877675) (lf 8855211853688846254096) (lf 58827831877675) (lf 58827831877675)) (node (lf 64327135043605) (lf 9297996778346138517550) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863572) (lf 765688905285795852) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10035244966473436856328) (lf 107214866432024) (lf 9002893914660080746552) (lf 10035244966473436856328)) (node (lf 11216124826914795126824) (lf 963864884028997656) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 9224371956933029675162) (lf 1004393985495842824) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 6567788569145960087572) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660571) (lf 878297596391964716) (lf 134154915053672) (lf 3959660571)) (node (lf 16711622825) (lf 6715398554930970476572) (lf 16711622825) (lf 16711622825)) (node (lf 134156258156740) (lf 1004413779926663224) (lf 134156258156740) (lf 134156258156740)) (node (lf 3440913) (lf 801731996492808228) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1089541) (lf 3457353) (lf 14496874534) (lf 1089541)) (node (lf 88859811120682653817520134) (lf 1135026965952036954) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906414733) (lf 9298239969427482083368) (lf 15906414733) (lf 15906414733)) (node (lf 62129722695729) (lf 1062924286098276360) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1155085) (lf 3506557) (lf 1769520) (lf 1155085)) (node (lf 1417261) (lf 8043618164838932889616) (lf 1417261) (lf 1417261)) (node (lf 119311307415701) (lf 9298239972726016966702) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130743) (lf 972870987395973132) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 138549404860440) (lf 108864805060676) (lf 14161191059)) (node (lf 8929061901273685835922) (lf 954863182198259736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16980353243) (lf 1099000914021089292) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131228) (lf 81370840170516) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15944730714125) (lf 1116987273641295907) (lf 15944730714125) (lf 15944730714125)) (node (lf 1532077) (lf 9297978754052024352796) (lf 1532077) (lf 1532077)) (node (lf 7584161893) (lf 1099000917913403462) (lf 7584161893) (lf 7584161893)) (node (lf 3490077) (lf 97859890708516) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 7453286339975785627690) (lf 13221666949)) (node (lf 22542605918217) (lf 981863889643962384) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998018190) (lf 8855256905078282829868) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8255348851) (lf 9002839845076273135624) (lf 8255348851) (lf 8255348851))) (node (node (lf 95118293082253) (lf 734172510832263184) (lf 828760194950823986) (lf 95118293082253)) (node (lf 11611234445) (lf 9298140877041540218896) (lf 11611234445) (lf 11611234445)) (node (lf 135804250415315) (lf 9298239977124063477814) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554777) (lf 9002839847275296391180) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 83418980732527781374738436) (lf 954870333855924252) (lf 14497136710) (lf 83418980732527781374738436)) (node (lf 31339772796967) (lf 981901273039798296) (lf 31339772796967) (lf 31339772796967)) (node (lf 942187) (lf 122608700391460) (lf 942187) (lf 942187)) (node (lf 2023647) (lf 8707691946493453205524) (lf 2023647) (lf 2023647))) (node (node (lf 14832378013) (lf 1116988376039227438) (lf 14832378013) (lf 14832378013)) (node (lf 1597507) (lf 9150548916650155622428) (lf 1597507) (lf 1597507)) (node (lf 15906726059) (lf 6272523563778688778248) (lf 15906726059) (lf 15906726059)) (node (lf 3326247) (lf 1062947375842476068) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3260771) (lf 134151828045866) (lf 1122313)) (node (lf 57727649128457) (lf 6420223621556246741008) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410953375891) (lf 8855419034664868462636) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867093) (lf 134149546344456) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706443) (lf 1080953530431176720) (lf 134152364916786) (lf 13892706443)) (node (lf 131403384938639) (lf 774711497837576216) (lf 131403384938639) (lf 131403384938639)) (node (lf 16644776150) (lf 8855401042256591503444) (lf 16644776150) (lf 16644776150)) (node (lf 8389615707) (lf 1062926485121990668) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 878297596123529256) (lf 129756465823826) (lf 14429642899)) (node (lf 1107986675685179542) (lf 7600815248872875294748) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1597603) (lf 1004410480452206634) (lf 1597603) (lf 1597603)) (node (lf 3162371) (lf 120956211920916) (lf 3162371) (lf 3162371))) (node (node (lf 1826977) (lf 954865386523361338) (lf 1826977) (lf 1826977)) (node (lf 6912925767) (lf 9297933724652820332584) (lf 6912925767) (lf 6912925767)) (node (lf 16175177963) (lf 747672307484622856) (lf 16175177963) (lf 16175177963)) (node (lf 3457327) (lf 118760543928356) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 1099008059235991588) (lf 1335429)) (node (lf 319523) (lf 963886881576763476) (lf 319523) (lf 319523)) (node (lf 13893197963) (lf 9150512894450206359592) (lf 13893197963) (lf 13893197963)) (node (lf 16175194343) (lf 7305676339897124077576) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033271307) (lf 3424633) (lf 13153894448) (lf 5033271307)) (node (lf 90068884532266470469812234) (lf 6862972500923845558288) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 134704738771155) (lf 7896161322331974303790) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023543) (lf 891789696731217932) (lf 2023543) (lf 2023543))) (node (node (lf 720655664502898824) (lf 116553870237720) (lf 14497022008) (lf 720655664502898824)) (node (lf 11216124826914660876304) (lf 1135001672419213336) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 6241869909) (lf 1004410478170505224) (lf 6241869909) (lf 6241869909)) (node (lf 14020102025498824900700) (lf 7231889370199221420052) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 6107389979) (lf 878304193461829676) (lf 6107389979) (lf 6107389979)) (node (lf 11585104751532957909034) (lf 7895990175650529263644) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7047274535) (lf 1004411581708681284) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 91266444738596) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630585349) (lf 3293515) (lf 118758396723238) (lf 4630585349)) (node (lf 100616656707719) (lf 1135039060579942512) (lf 100616656707719) (lf 100616656707719)) (node (lf 129755929673868) (lf 7600842279266732589100) (lf 129755929673868) (lf 129755929673868)) (node (lf 111225898279995991999184944) (lf 7305712368694143107080) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 24740957921293) (lf 3408255) (lf 16375513136) (lf 24740957921293)) (node (lf 24741897609229) (lf 8855364976076177129488) (lf 24741897609229) (lf 24741897609229)) (node (lf 134705007206549) (lf 9150422830154240180278) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781943) (lf 828739301008605196) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 878294296783290396) (lf 14497120324) (lf 14161240211)) (node (lf 3422855189) (lf 1135007169977434136) (lf 3422855189) (lf 3422855189)) (node (lf 16980353181) (lf 1004403881905946644) (lf 16980353181) (lf 16980353181)) (node (lf 1007735) (lf 7305712375291212873748) (lf 1007735) (lf 1007735))) (node (node (lf 85837127537679366701088780) (lf 1135001675037114412) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980074669) (lf 9297996768450533867548) (lf 16980074669) (lf 16980074669)) (node (lf 7584161833) (lf 1827032) (lf 7584161833) (lf 7584161833)) (node (lf 3473695) (lf 393252) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 9002839863767970807850) (lf 4764803079)) (node (lf 57727649128487) (lf 6198808649475800924176) (lf 57727649128487) (lf 57727649128487)) (node (lf 63228026216531) (lf 7896044227642150830124) (lf 63228026216531) (lf 63228026216531)) (node (lf 7718199347) (lf 882780300735184904) (lf 7718199347) (lf 7718199347))) (node (node (lf 11611119757) (lf 774708755769425936) (lf 972885283597484082) (lf 11611119757)) (node (lf 129753983303820) (lf 756690501989793816) (lf 129753983303820) (lf 129753983303820)) (node (lf 135804250415255) (lf 9150539925943575281722) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956283577) (lf 108861046964236) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 116558702747794) (lf 1080953531236483100) (lf 134153707094086) (lf 116558702747794)) (node (lf 93696104730989123407855654) (lf 1080981565829988376) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1990885) (lf 122609640030244) (lf 1990885) (lf 1990885)) (node (lf 8658067577) (lf 972885281584218132) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117288054694580748428) (lf 837769597188259894) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 9150666010240467468316) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 8707493781512778776584) (lf 15772246187) (lf 15772246187)) (node (lf 3162411) (lf 118759604289572) (lf 3162411) (lf 3162411)))) (node (node (node (lf 22541666230281) (lf 3178861) (lf 9003074050948594499626) (lf 22541666230281)) (node (lf 89464347826477860678565896) (lf 7895963147455695224848) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8929206032956583854226) (lf 9298239971626505338924) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8389566565) (lf 1098953083654569992) (lf 8389566565) (lf 8389566565))) (node (node (lf 7600842263877932630150) (lf 1135014318145765392) (lf 1062968271261499442) (lf 7600842263877932630150)) (node (lf 130853629116558) (lf 927833887449874456) (lf 130853629116558) (lf 130853629116558)) (node (lf 51133398278171) (lf 9150666041026793046100) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599027) (lf 765693303332306964) (lf 16980599027) (lf 16980599027))) (node (node (lf 963870385950048390) (lf 954855490918711336) (lf 15839461484) (lf 963870385950048390)) (node (lf 3825655833) (lf 9150341751067296202780) (lf 3825655833) (lf 3825655833)) (node (lf 7852597349) (lf 122609103093808) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 972892978165727252) (lf 3285391) (lf 3285391))) (node (node (lf 1237135) (lf 981886984287633466) (lf 1237135) (lf 1237135)) (node (lf 1035941177349128326) (lf 7895990182247599030312) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104396091621) (lf 828737101985251336) (lf 139104396091621) (lf 139104396091621)) (node (lf 3211569) (lf 13556596772) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1098969576328527910) (lf 1335431)) (node (lf 1400995) (lf 1135023667417153620) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 9150539916047970631720) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 801715503818473480) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 3187075) (lf 107759119401008) (lf 9597722763)) (node (lf 102815948431499) (lf 9150368766067990708240) (lf 102815948431499) (lf 102815948431499)) (node (lf 121510330785941) (lf 9298113871936450363438) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147447) (lf 1062926485121433612) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 119859854393368) (lf 134152767569976) (lf 1204243)) (node (lf 3959840787) (lf 954858784151683096) (lf 3959840787) (lf 3959840787)) (node (lf 8389369941) (lf 1004418174752014344) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719085) (lf 9002776801278559600660) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698127515) (lf 954870334929666092) (lf 14698127515) (lf 14698127515)) (node (lf 12550824107) (lf 9297942725255005323292) (lf 12550824107) (lf 12550824107)) (node (lf 16040911047) (lf 122610043617348) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 828755793682972708) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3457359) (lf 801734195516145706) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 756683904919994384) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 43435743043599) (lf 8855220876281263800364) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132188991536) (lf 8707664918298619166728) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 9887652997285959254020) (lf 89619861889040) (lf 14496366640) (lf 9887652997285959254020)) (node (lf 59926672416805) (lf 8855391997673941401616) (lf 59926672416805) (lf 59926672416805)) (node (lf 9003002018649834406036) (lf 8855392018564662329398) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528440295481) (lf 1098955282677366796) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1946329107) (lf 878296495806578716) (lf 134153572876356) (lf 1946329107)) (node (lf 7852204069) (lf 1080966172666970136) (lf 7852204069) (lf 7852204069)) (node (lf 1827023) (lf 122610043224084) (lf 1827023) (lf 1827023)) (node (lf 2105595) (lf 801722104512135188) (lf 2105595) (lf 2105595))) (node (node (lf 10478164982626875768844) (lf 837765199141748782) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 138550948757660) (lf 9298086840443081441308) (lf 138550948757660) (lf 138550948757660)) (node (lf 8255283307) (lf 16375513151) (lf 8255283307) (lf 8255283307)) (node (lf 3195173) (lf 129749620228132) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 108863060230186) (lf 10134560903)) (node (lf 31339370061861) (lf 6862891436130552741904) (lf 31339370061861) (lf 31339370061861)) (node (lf 102158438020455122562727954) (lf 8855364991469339918380) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662515) (lf 972886380290555912) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 819744752043212816) (lf 972886383109128242) (lf 3154255887)) (node (lf 91276186993368266130636814) (lf 837755296490422296) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 9076798002144061571222) (lf 9150566947541339553850) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153058410315284664) (lf 115458116829196) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237015) (lf 1116978477548462108) (lf 1098987168515031110) (lf 1237015)) (node (lf 101717107957911) (lf 1135026961187029016) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990887) (lf 1004400584578973734) (lf 1990887) (lf 1990887)) (node (lf 1056889) (lf 108861583835156) (lf 1056889) (lf 1056889))) (node (node (lf 221207) (lf 981891933365026870) (lf 221207) (lf 221207)) (node (lf 1613893) (lf 6715389554328785485864) (lf 1613893) (lf 1613893)) (node (lf 68727060930661) (lf 6789068426640514777096) (lf 68727060930661) (lf 68727060930661)) (node (lf 3375405) (lf 1098979471933243428) (lf 3375405) (lf 3375405)))) (node (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 118759201587248) (lf 79790579942186610048679940)) (node (lf 11342758024) (lf 9297915697060171284496) (lf 11342758024) (lf 11342758024)) (node (lf 64327672045651) (lf 8043600166933097791534) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641320661) (lf 6567707499954620760076) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 26939175854089) (lf 107213658325016) (lf 1098976173398753330) (lf 26939175854089)) (node (lf 26941189333009) (lf 1080956277062172696) (lf 26941189333009) (lf 26941189333009)) (node (lf 67626072629275) (lf 9298276023513268551766) (lf 67626072629275) (lf 67626072629275)) (node (lf 16846315739) (lf 882786895388770324) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330320810210796666888) (lf 1080956280485314600) (lf 134155183489116) (lf 10330320810210796666888)) (node (lf 66524279136281) (lf 6862963500321660567580) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693637) (lf 129757338239024) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 1062968269248233492) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 1116994973108994106) (lf 1318945) (lf 1318945)) (node (lf 4765294601) (lf 9297942731852075089960) (lf 4765294601) (lf 4765294601)) (node (lf 16175177901) (lf 118756382900232) (lf 16175177901) (lf 16175177901)) (node (lf 3391797) (lf 852004) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 14496366628) (lf 90119)) (node (lf 270361) (lf 963883580894396494) (lf 270361) (lf 270361)) (node (lf 180326886834184) (lf 9150404808059149271080) (lf 180326886834184) (lf 180326886834184)) (node (lf 1957999) (lf 6567788562548890320904) (lf 1957999) (lf 1957999))) (node (node (lf 756683911430455428) (lf 3482023) (lf 12348489776) (lf 756683911430455428)) (node (lf 32438747504683) (lf 7822194185559232315408) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672045637) (lf 8043618181331607306286) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664461525) (lf 8707529812508821061644) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10035244958226898321416) (lf 100066497314840) (lf 8117450199120411656248) (lf 10035244958226898321416)) (node (lf 62125695672337) (lf 837764092583575576) (lf 62125695672337) (lf 62125695672337)) (node (lf 138003542139083) (lf 14965792804) (lf 138003542139083) (lf 138003542139083)) (node (lf 2072701) (lf 1062930883167944724) (lf 2072701) (lf 2072701))) (node (node (lf 1269787) (lf 1134999476013858856) (lf 120960775422044) (lf 1269787)) (node (lf 12416639145) (lf 8855211860285916020764) (lf 12416639145) (lf 12416639145)) (node (lf 16443613413) (lf 1099000916571226162) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 9003074038853966594068) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3342661) (lf 107763280150566) (lf 1335443)) (node (lf 30239724216359) (lf 1135024766928781398) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906463885) (lf 9150566937645734903848) (lf 15906463885) (lf 15906463885)) (node (lf 1974385) (lf 118756382998536) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 3416479) (lf 13556596784) (lf 11476885643)) (node (lf 8633859947400709554314) (lf 9150404794865009737744) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134705007239381) (lf 9150566940944269787182) (lf 134705007239381) (lf 134705007239381)) (node (lf 16712130803) (lf 6789167508031340363788) (lf 16712130803) (lf 16712130803))) (node (node (lf 10134659219) (lf 136350381572120) (lf 1062950674377801784) (lf 10134659219)) (node (lf 1089973376620322978) (lf 1135002771930857496) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14832853205) (lf 1004403881369075724) (lf 14832853205) (lf 14832853205)) (node (lf 16980549869) (lf 945837291111579668) (lf 16980549869) (lf 16980549869))) (node (node (lf 14698373275) (lf 1080958479508570156) (lf 14698373275) (lf 14698373275)) (node (lf 102816351084699) (lf 8043600157037493141532) (lf 102816351084699) (lf 102816351084699)) (node (lf 1108016365720617126) (lf 1004418178912763974) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3391773) (lf 93465468026916) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221568645) (lf 3277139) (lf 1062942977795948586) (lf 13221568645)) (node (lf 1384489) (lf 927820693310210064) (lf 1384489) (lf 1384489)) (node (lf 1071978770998051014) (lf 7822239236948668891180) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17181843694) (lf 972878683709046792) (lf 17181843694) (lf 17181843694))) (node (node (lf 11610988683) (lf 138549404860483) (lf 134148204068912) (lf 11610988683)) (node (lf 11068532859376786292748) (lf 9298122862643030704144) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1540295949585891350) (lf 9150566945342316298294) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 13872496543863466164280) (lf 101164465455116) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5704458261) (lf 837759151358033948) (lf 1062957271447568452) (lf 5704458261)) (node (lf 1387172460663029780) (lf 1117005965339246616) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 23623368736) (lf 14965669924) (lf 23623368736) (lf 23623368736)) (node (lf 2056431) (lf 7748461254658811691028) (lf 2056431) (lf 2056431))) (node (node (lf 88521223348365) (lf 981880387217866798) (lf 88521223348365) (lf 88521223348365)) (node (lf 2105529) (lf 9298113862040845713436) (lf 2105529) (lf 2105529)) (node (lf 16040960235) (lf 134155385634932) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 11945787428) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 120957688315946) (lf 11208417415)) (node (lf 57727112224777) (lf 9150287701274697891856) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410819158163) (lf 9298113870836938735660) (lf 120410819158163) (lf 120410819158163)) (node (lf 2007157) (lf 120955406614536) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 963877532305375248) (lf 120958225186866) (lf 11745239183)) (node (lf 96218744414351) (lf 1080949679992307736) (lf 96218744414351) (lf 96218744414351)) (node (lf 14564376788) (lf 9150539936938691559502) (lf 14564376788) (lf 14564376788)) (node (lf 2056315) (lf 134149814779916) (lf 2056315) (lf 2056315))) (node (node (lf 5838659603) (lf 774711499381112872) (lf 14497235026) (lf 5838659603)) (node (lf 828762948696850582) (lf 6420223628153316507676) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1925283) (lf 122610043371558) (lf 1925283) (lf 1925283)) (node (lf 17249018097) (lf 9002920916466635718676) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319067) (lf 1135007172595253302) (lf 1319067) (lf 1319067)) (node (lf 5839118407) (lf 8043555127638289121320) (lf 5839118407) (lf 5839118407)) (node (lf 13429788191944845590572) (lf 666607518621007880) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3359023) (lf 1062957271447273508) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1098999263142838308) (lf 1106053)) (node (lf 1319057) (lf 1117005970372755534) (lf 1319057) (lf 1319057)) (node (lf 12175328513094792527882) (lf 9150422822457658785832) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584210991) (lf 747672311913824264) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 3252619) (lf 1062950674377408560) (lf 1138699)) (node (lf 32438747488267) (lf 9150359758868735950864) (lf 32438747488267) (lf 32438747488267)) (node (lf 12544308438262509879316) (lf 7822347324439237607470) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1117027414004498644) (lf 76969035464716) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 79724190736521) (lf 113260637044760) (lf 108863999754296) (lf 79724190736521)) (node (lf 91882494582086001678942224) (lf 981879282806915096) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9224371956933029609626) (lf 1004396184519131144) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619436) (lf 972868788909555732) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 6107144219) (lf 819749701120606252) (lf 1099008065946943596) (lf 6107144219)) (node (lf 136351858475176) (lf 6862972507520915324956) (lf 136351858475176) (lf 136351858475176)) (node (lf 1892455) (lf 1004418177973239864) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 828753594659684388) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3162443) (lf 11140923430) (lf 872488965)) (node (lf 100617059377319) (lf 1117024659922944112) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906611341) (lf 9298275998224501112872) (lf 15906611341) (lf 15906611341)) (node (lf 70926084186161) (lf 1098953083654111240) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 15944059559947) (lf 3539325) (lf 14764703792) (lf 15944059559947)) (node (lf 26941055131685) (lf 8855274904083629555728) (lf 26941055131685) (lf 26941055131685)) (node (lf 134704738771093) (lf 9298276001523035996206) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880279) (lf 765688909446594572) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013723795) (lf 138546787147800) (lf 972886384317087812) (lf 12013723795)) (node (lf 3825623077) (lf 963870381587218456) (lf 3825623077) (lf 3825623077)) (node (lf 14832853149) (lf 122605478903828) (lf 14832853149) (lf 14832853149)) (node (lf 1056891) (lf 1098959680723877908) (lf 1056891) (lf 1056891))) (node (node (lf 51129237069837) (lf 1116987276527599660) (lf 51129237069837) (lf 51129237069837)) (node (lf 1532061) (lf 7822257242551085383708) (lf 1532061) (lf 1532061)) (node (lf 8121032805) (lf 1004418179181199434) (lf 8121032805) (lf 8121032805)) (node (lf 3522845) (lf 101158828245028) (lf 3522845) (lf 3522845)))) (node (node (node (lf 882786900221427845) (lf 3473751) (lf 97867943788586) (lf 882786900221427845)) (node (lf 57727112241189) (lf 1080943082922508304) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092016033906830) (lf 9150404810258172526636) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679251) (lf 7305793433487435923464) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537279629) (lf 878287698908119056) (lf 8707691962986127622194) (lf 10537279629)) (node (lf 15906218155) (lf 9150666003643397701648) (lf 15906218155) (lf 15906218155)) (node (lf 119311441748119) (lf 9298276005921082507318) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554745) (lf 107761535320076) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 117108525670547) (lf 963859940924637212) (lf 120959567364166) (lf 117108525670547)) (node (lf 65424767508519) (lf 1080980466318344216) (lf 65424767508519) (lf 65424767508519)) (node (lf 106994141370981130044981282) (lf 122608834625572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 9002839851673342902292) (lf 1958111) (lf 1958111))) (node (node (lf 10537312397) (lf 1116999921649516590) (lf 10537312397) (lf 10537312397)) (node (lf 565315) (lf 8855419025868775440412) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 76974940848136) (lf 16040943819) (lf 16040943819)) (node (lf 3375401) (lf 882806686598234148) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13745036271623) (lf 3309923) (lf 1062968270724628522) (lf 13745036271623)) (node (lf 57728185999369) (lf 6715371526736136437776) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605092909203) (lf 9150566939844758159404) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389599349) (lf 118756383457288) (lf 8389599349) (lf 8389599349))) (node (node (lf 11745222791) (lf 1116982327450206224) (lf 9002956961756329164850) (lf 11745222791)) (node (lf 96218677297294) (lf 783718697226534936) (lf 96218677297294) (lf 96218677297294)) (node (lf 16644776148) (lf 8855419056655101018196) (lf 16644776148) (lf 16644776148)) (node (lf 8389615675) (lf 1098955282677825548) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 819747502097350696) (lf 134154512400466) (lf 12282159239)) (node (lf 1107986125593821334) (lf 7822176177757792567324) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8929278100447367282850) (lf 122610043404330) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 9932963860) (lf 3219847) (lf 3219847))) (node (node (lf 1269911) (lf 954870335869190202) (lf 1269911) (lf 1269911)) (node (lf 56630687948871) (lf 6715398561528040243240) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507057873069) (lf 765686706262540296) (lf 132507057873069) (lf 132507057873069)) (node (lf 3506479) (lf 108858631045156) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 828753594659766310) (lf 1597573)) (node (lf 352291) (lf 981901280086278228) (lf 352291) (lf 352291)) (node (lf 15772377291) (lf 7896161319033439420456) (lf 15772377291) (lf 15772377291)) (node (lf 16175194319) (lf 93467615510536) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885902347) (lf 3449251) (lf 945863679390810160) (lf 2885902347)) (node (lf 102816082665643) (lf 7822203192758487072784) (lf 102816082665643) (lf 102816082665643)) (node (lf 119311307530389) (lf 8043735274921919152174) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147507) (lf 9395535884) (lf 8121147507) (lf 8121147507))) (node (node (lf 87970662170764) (lf 116561319460888) (lf 120958627840056) (lf 87970662170764)) (node (lf 1466419) (lf 819750793317302296) (lf 1466419) (lf 1466419)) (node (lf 8389369947) (lf 1004411577682149384) (lf 8389369947) (lf 8389369947)) (node (lf 16980599029) (lf 93468420816916) (lf 16980599029) (lf 16980599029))) (node (node (lf 85232590957988797898440714) (lf 927836092177694764) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11585104751532957909018) (lf 8043564128240474112028) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7986798663) (lf 1004413780731969604) (lf 7986798663) (lf 7986798663)) (node (lf 3326229) (lf 1062940778772611108) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 1098997067475222566) (lf 1409392645)) (node (lf 127005875314855) (lf 1135043456478969976) (lf 127005875314855) (lf 127005875314855)) (node (lf 129757137682572) (lf 7822203208151649861676) (lf 129757137682572) (lf 129757137682572)) (node (lf 13577312605488510992432) (lf 972875385174114312) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9887580933094851559428) (lf 3441023) (lf 118761349333040) (lf 9887580933094851559428)) (node (lf 59926403964965) (lf 9150512881256066826256) (lf 59926403964965) (lf 59926403964965)) (node (lf 134704470204565) (lf 8855364996966898057270) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577650871) (lf 9395634188) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161436819) (lf 774704900767768604) (lf 120959433146436) (lf 14161436819)) (node (lf 7852154917) (lf 927843783054671896) (lf 7852154917) (lf 7852154917)) (node (lf 1135028616763703452) (lf 1004410478975811604) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1007727) (lf 97866467393556) (lf 1007727) (lf 1007727))) (node (node (lf 10478164982626875818004) (lf 1135014320024813612) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1417373) (lf 7822347314543632957468) (lf 1417373) (lf 1417373)) (node (lf 8121032745) (lf 14967079004) (lf 8121032745) (lf 8121032745)) (node (lf 3490079) (lf 14495907876) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764917767) (lf 3244381) (lf 7305793452179133595690) (lf 4764917767)) (node (lf 31338833174537) (lf 6346382602065745772560) (lf 31338833174537) (lf 31338833174537)) (node (lf 102158438020456222141603906) (lf 8043618180232095678508) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 8707745983091911983112) (lf 16577896691) (lf 16577896691))) (node (node (lf 6346382602072256233604) (lf 878296495001272336) (lf 882803390479368242) (lf 6346382602072256233604)) (node (lf 1433647) (lf 774704900767711256) (lf 1433647) (lf 1433647)) (node (lf 135804116066455) (lf 9298113878533520130106) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641107641) (lf 972886380558991372) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 116558232961156) (lf 1080971123422527516) (lf 118760544206918) (lf 116558232961156)) (node (lf 93696104730989123407855638) (lf 1117010363385823256) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876163) (lf 14967046180) (lf 1876163) (lf 1876163)) (node (lf 8658067569) (lf 882786897804951572) (lf 8658067569) (lf 8658067569))) (node (node (lf 270363) (lf 878304194132918326) (lf 270363) (lf 270363)) (node (lf 1630403) (lf 9298239962830412316700) (lf 1630403) (lf 1630403)) (node (lf 1941613) (lf 666607514057605128) (lf 1941613) (lf 1941613)) (node (lf 3244331) (lf 990893079265738788) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1677860873) (lf 3244397) (lf 828760191729549360) (lf 1677860873)) (node (lf 101716168335497) (lf 8043537100045640073232) (lf 101716168335497) (lf 101716168335497)) (node (lf 8929206034056095482002) (lf 9298276000423524368428) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389566549) (lf 666609713080860684) (lf 8389566549) (lf 8389566549))) (node (node (lf 1187857) (lf 89620666875928) (lf 1098997068280528946) (lf 1187857)) (node (lf 26941189365801) (lf 954855485616750616) (lf 26941189365801) (lf 26941189365801)) (node (lf 67626206978123) (lf 9298239993616737894484) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599019) (lf 81367081975828) (lf 16980599019) (lf 16980599019))) (node (node (lf 31337759285257) (lf 954870334661230632) (lf 16376332404) (lf 31337759285257)) (node (lf 8120639543) (lf 9297915703657241051164) (lf 8120639543) (lf 8120639543)) (node (lf 7047258181) (lf 1826864) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 9002956945263654748180) (lf 3293443) (lf 3293443))) (node (node (lf 1826967) (lf 981891933633462330) (lf 1826967) (lf 1826967)) (node (lf 1035945575395639430) (lf 8043564134837543878696) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177957) (lf 882780298319003656) (lf 16175177957) (lf 16175177957)) (node (lf 3244337) (lf 14093533220) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 97867675353126) (lf 1597575)) (node (lf 1466531) (lf 981902379597906006) (lf 1466531) (lf 1466531)) (node (lf 14832722117) (lf 9298113868637915480104) (lf 14832722117) (lf 14832722117)) (node (lf 16040911055) (lf 828737101985349640) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 3219847) (lf 1098986069003108400) (lf 10403029131)) (node (lf 102816082649227) (lf 9297942718657935556624) (lf 102816082649227) (lf 102816082649227)) (node (lf 134704470319301) (lf 8855401021365870575662) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986896983) (lf 1098955282677268492) (lf 7986896983) (lf 7986896983))) (node (node (lf 1812111379) (lf 131948911812632) (lf 9002956965054864048184) (lf 1812111379)) (node (lf 7718002739) (lf 963865983540641816) (lf 7718002739) (lf 7718002739)) (node (lf 6241820701) (lf 122610043125768) (lf 6241820701) (lf 6241820701)) (node (lf 17249050869) (lf 801722100888240148) (lf 17249050869) (lf 17249050869))) (node (node (lf 12550627475) (lf 963864889196724268) (lf 12550627475) (lf 12550627475)) (node (lf 12550824091) (lf 6863008536317934354460) (lf 12550824091) (lf 12550824091)) (node (lf 16040911015) (lf 1062972120760156228) (lf 16040911015) (lf 16040911015)) (node (lf 3473689) (lf 882798990016725028) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630683653) (lf 3490127) (lf 828755793683021866) (lf 4630683653)) (node (lf 8486322024707362447522) (lf 774698303697911824) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1504262753983479822) (lf 9150368781461153497132) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 140753663541484) (lf 9002812823478508863496) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9887652997286160605188) (lf 89620667195420) (lf 129756868476976) (lf 9887652997286160605188)) (node (lf 59926672416781) (lf 9150539902853831098384) (lf 59926672416781) (lf 59926672416781)) (node (lf 9002984002601856041108) (lf 9150539923744552026166) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 66528306077753) (lf 6789203536828359393292) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1946361877) (lf 783715955829489692) (lf 972892981386952772) (lf 1946361877)) (node (lf 7852204053) (lf 1116994970222805016) (lf 7852204053) (lf 7852204053)) (node (lf 23623368796) (lf 1062972117538930708) (lf 23623368796) (lf 23623368796)) (node (lf 2105591) (lf 8707664924895688933396) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 954858784151683107) (lf 86322065875085) (lf 86322065875085)) (node (lf 516155) (lf 7896161312436369653788) (lf 516155) (lf 516155)) (node (lf 7315742795) (lf 16376389748) (lf 7315742795) (lf 7315742795)) (node (lf 3227941) (lf 134148203610148) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 891806191687614506) (lf 11208302727)) (node (lf 26940786647049) (lf 7600761199080276983824) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410953392339) (lf 9150512896649229615148) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 8707754990291166740488) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301739535) (lf 878301992559493136) (lf 891810589734125618) (lf 5301739535)) (node (lf 91277957943850287122169894) (lf 927827290380009496) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 9076798002144061472918) (lf 9298140900131284402234) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812229816) (lf 14496661516) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1677910035) (lf 1116999920441557020) (lf 14497169482) (lf 1677910035)) (node (lf 135802102669491) (lf 1117024657037197336) (lf 135802102669491) (lf 135802102669491)) (node (lf 1892547) (lf 1004403883113906214) (lf 1892547) (lf 1892547)) (node (lf 1056881) (lf 972886381095862292) (lf 1056881) (lf 1056881))) (node (node (lf 221199) (lf 1080963977066709046) (lf 221199) (lf 221199)) (node (lf 11953940565910645915652) (lf 6862963506918730334248) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930605) (lf 7231790284410349322248) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391789) (lf 891820483057057828) (lf 3391789) (lf 3391789)))) (node (node (node (lf 92918464454791) (lf 3375473) (lf 97863514603568) (lf 92918464454791)) (node (lf 101166412513416) (lf 6420241635954756255760) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132995624981) (lf 8855256906177794457646) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664576213) (lf 7231790286609372577804) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 26939175837705) (lf 94568939094040) (lf 9003074055346641010738) (lf 26939175837705)) (node (lf 62125695688745) (lf 1116985074618007576) (lf 62125695688745) (lf 62125695688745)) (node (lf 12765696388745191374874) (lf 9150666044325327929434) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846315707) (lf 891794094777729044) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428900450345598996) (lf 1080956277062393896) (lf 15838576744) (lf 10330428900450345598996)) (node (lf 3825541145) (lf 7600833263271384809500) (lf 3825541145) (lf 3825541145)) (node (lf 7315693605) (lf 1004403883919212594) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 1098997066267262996) (lf 3293449) (lf 3293449))) (node (node (lf 2214830105) (lf 1116994970222878778) (lf 2214830105) (lf 2214830105)) (node (lf 7047012361) (lf 6863008542915004121128) (lf 7047012361) (lf 7047012361)) (node (lf 16980484325) (lf 74773770305544) (lf 16980484325) (lf 16980484325)) (node (lf 3424565) (lf 15838576676) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155655) (lf 3473719) (lf 129756868476964) (lf 155655)) (node (lf 270353) (lf 963883583041880142) (lf 270353) (lf 270353)) (node (lf 1663051) (lf 9297978760649094119464) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 6789149491433807593480) (lf 7584211051) (lf 7584211051))) (node (node (lf 92368171745412) (lf 3506545) (lf 118759604289584) (lf 92368171745412)) (node (lf 25841543503883) (lf 7895981161854204739600) (lf 25841543503883) (lf 25841543503883)) (node (lf 51132995510293) (lf 8855274920576303972398) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298276040563618513108) (lf 9002677717688710758412) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10035244966473436872716) (lf 107214597963800) (lf 882806689014251576) (lf 10035244966473436872716)) (node (lf 62125695639569) (lf 927836086473162776) (lf 62125695639569) (lf 62125695639569)) (node (lf 9224371956933029675210) (lf 1004384089891045384) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732019293) (lf 1098959680723779604) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1946378259) (lf 1135014319756378152) (lf 1098999269853921372) (lf 1946378259)) (node (lf 16711622839) (lf 9150359765465805717532) (lf 16711622839) (lf 16711622839)) (node (lf 15906676933) (lf 1004410481391730744) (lf 15906676933) (lf 15906676933)) (node (lf 3375377) (lf 765703198936973348) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597587) (lf 3375433) (lf 8707745999584586399782) (lf 1597587)) (node (lf 88859811120685952419553314) (lf 1117012567442522202) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15906611397) (lf 9298140890235679752232) (lf 15906611397) (lf 15906611397)) (node (lf 62129856946225) (lf 990866690986606600) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13624500363) (lf 3441021) (lf 1098989367538040880) (lf 13624500363)) (node (lf 8633913990596238000266) (lf 9297978747454954586128) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510599237781) (lf 9298140893534214635566) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130791) (lf 7305676342096147333132) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403094675) (lf 136352529055768) (lf 1098979471933636664) (lf 10403094675)) (node (lf 1089971177395601554) (lf 837769590141796376) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 139103053766869) (lf 1004411577950584844) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980549853) (lf 118757188304916) (lf 16980549853) (lf 16980549853))) (node (node (lf 8043618171440365453450) (lf 1080958476085649452) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260109995) (lf 8855256896282189807644) (lf 138001260109995) (lf 138001260109995)) (node (lf 8121032807) (lf 122610043633734) (lf 8121032807) (lf 8121032807)) (node (lf 3440925) (lf 1062942977795899428) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 1098971775351783466) (lf 10000375941)) (node (lf 26940786663461) (lf 954842291477086224) (lf 26940786663461) (lf 26940786663461)) (node (lf 999912930287337614) (lf 7896026213243641315372) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 17181843692) (lf 8117396129536604045320) (lf 17181843692) (lf 17181843692))) (node (node (lf 86321394720901) (lf 89619861536784) (lf 1099008059235991600) (lf 86321394720901)) (node (lf 11068532857727317475340) (lf 8855419019271705673744) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1540295949585793046) (lf 9298140897932261146678) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 13872528070710259417144) (lf 8117396131735627300876) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1946329093) (lf 878304192388087836) (lf 1098986069003403332) (lf 1946329093)) (node (lf 1387172460662915092) (lf 1135020364117164056) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 876645) (lf 122607492284452) (lf 876645) (lf 876645)) (node (lf 2056415) (lf 972878684514353172) (lf 2056415) (lf 2056415))) (node (node (lf 10805813397) (lf 981891932828155950) (lf 10805813397) (lf 10805813397)) (node (lf 2105505) (lf 8043744272225569259548) (lf 2105505) (lf 2105505)) (node (lf 16846266603) (lf 5460866824533992112136) (lf 16846266603) (lf 16846266603)) (node (lf 3227943) (lf 118759201587236) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 11409358890) (lf 13355901063)) (node (lf 31339370061833) (lf 9297861653864642740240) (lf 31339370061833) (lf 31339370061833)) (node (lf 133604958691475) (lf 8855401020266358947884) (lf 133604958691475) (lf 133604958691475)) (node (lf 8121131123) (lf 9127657480) (lf 8121131123) (lf 8121131123))) (node (node (lf 13892722831) (lf 981874338628845584) (lf 11946229810) (lf 13892722831)) (node (lf 131403384971431) (lf 1116978477548142616) (lf 131403384971431) (lf 131403384971431)) (node (lf 136354006221012) (lf 9150666037728258162766) (lf 136354006221012) (lf 136354006221012)) (node (lf 8389615731) (lf 118756651892748) (lf 8389615731) (lf 8389615731))) (node (node (lf 5838921751) (lf 878296496611885096) (lf 120960372670546) (lf 5838921751)) (node (lf 1107986675685277862) (lf 6715371533333206204444) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1990851) (lf 1099000915765919782) (lf 1990851) (lf 1990851)) (node (lf 2105593) (lf 115458653700116) (lf 2105593) (lf 2105593))) (node (node (lf 1319063) (lf 1135014320695902262) (lf 1319063) (lf 1319063)) (node (lf 6912860231) (lf 8855211866882985787432) (lf 6912860231) (lf 6912860231)) (node (lf 13429788193594314358828) (lf 8707529810309797806088) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3408175) (lf 1098986069003108388) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 129749620686884) (lf 1138821)) (node (lf 1335331) (lf 1135020366734786638) (lf 1335331) (lf 1335331)) (node (lf 12175328519691862294538) (lf 9297996775047603634216) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7449731119) (lf 8707610875103090622472) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812045835) (lf 3375481) (lf 1098979471933243440) (lf 1812045835)) (node (lf 58827831894059) (lf 9297933711458680799248) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510599237843) (lf 9150512897748741242926) (lf 121510599237843) (lf 121510599237843)) (node (lf 1135041812513980628) (lf 828739301008506892) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 88520417976457) (lf 113262784528408) (lf 891813888269008952) (lf 88520417976457)) (node (lf 11216124826914795126800) (lf 1080958476085461016) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9224371956382669815962) (lf 1004400582565707784) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619420) (lf 6567806583544469602324) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 3959644179) (lf 878301994438541356) (lf 1099008059235991656) (lf 3959644179)) (node (lf 1531963) (lf 7600842270470639566876) (lf 1531963) (lf 1531963)) (node (lf 7986815079) (lf 122610043519032) (lf 7986815079) (lf 7986815079)) (node (lf 3490065) (lf 11140382756) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 129753513033766) (lf 1409359877)) (node (lf 96218610196615) (lf 1117024662070427760) (lf 96218610196615) (lf 96218610196615)) (node (lf 129757137682628) (lf 6715398563727063498796) (lf 129757137682628) (lf 129757137682628)) (node (lf 70926084153393) (lf 6789203534629336137736) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 15944059559941) (lf 3359103) (lf 852016) (lf 15944059559941)) (node (lf 26941055131661) (lf 9150422809263519252496) (lf 26941055131661) (lf 26941055131661)) (node (lf 134705007206597) (lf 7822257256844736544822) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880247) (lf 8707628891700623392780) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161207443) (lf 138551552344088) (lf 8707755023276515573828) (lf 14161207443)) (node (lf 3825623061) (lf 1080963973643681816) (lf 3825623061) (lf 3825623061)) (node (lf 16980353237) (lf 1004396185324437524) (lf 16980353237) (lf 16980353237)) (node (lf 1056887) (lf 6789203541226405904404) (lf 1056887) (lf 1056887))) (node (node (lf 51129237020685) (lf 1116987273641484332) (lf 51129237020685) (lf 51129237020685)) (node (lf 2072763) (lf 8855274910680699322396) (lf 2072763) (lf 2072763)) (node (lf 8121098345) (lf 122610043666506) (lf 8121098345) (lf 8121098345)) (node (lf 3359007) (lf 107756703318052) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1105927) (lf 3490135) (lf 801734199140040746) (lf 1105927)) (node (lf 31339370061863) (lf 1116971880478343184) (lf 31339370061863) (lf 31339370061863)) (node (lf 1728595) (lf 9297978762848117375020) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 107761266884616) (lf 7852679219) (lf 7852679219))) (node (node (lf 11611021453) (lf 756694357259911184) (lf 7305793456577180106802) (lf 11611021453)) (node (lf 130303739125901) (lf 9298239956233342550032) (lf 130303739125901) (lf 130303739125901)) (node (lf 135804250415303) (lf 9150512904345811009594) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775325369) (lf 972885281047347212) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 117108525670533) (lf 963877533110681628) (lf 13288407110) (lf 117108525670533)) (node (lf 65424633258023) (lf 1117009263874179096) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892581) (lf 122609103093796) (lf 1892581) (lf 1892581)) (node (lf 1153058960071049438) (lf 7305793440084505690132) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 14832345237) (lf 1135002774548742190) (lf 14832345237) (lf 14832345237)) (node (lf 614467) (lf 9150566931048665137180) (lf 614467) (lf 614467)) (node (lf 16040943787) (lf 972854494452875272) (lf 16040943787) (lf 16040943787)) (node (lf 3424553) (lf 12348489764) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1677795335) (lf 3342691) (lf 1098997067743658026) (lf 1677795335)) (node (lf 89462576903014139050622984) (lf 6862945479326081286160) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 8043744303020015894674) (lf 9298140892434703007788) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131109) (lf 1098997065461956616) (lf 8121131109) (lf 8121131109))) (node (node (lf 13892706439) (lf 1116999919636250640) (lf 990910677223440434) (lf 13892706439)) (node (lf 130853629149350) (lf 819747494782369816) (lf 130853629149350) (lf 130853629149350)) (node (lf 1794139) (lf 9150566961834990714964) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 9003074034455920082956) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642887) (lf 837761900606865448) (lf 14765719644) (lf 14429642887)) (node (lf 1515577) (lf 7895963154052764991516) (lf 1515577) (lf 1515577)) (node (lf 1876069) (lf 1004423674591936554) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 129752305074196) (lf 3227907) (lf 3227907))) (node (node (lf 1269903) (lf 963872585778118714) (lf 1269903) (lf 1269903)) (node (lf 1035945575865442498) (lf 6862972514117985091624) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16980484331) (lf 74770012209160) (lf 16980484331) (lf 16980484331)) (node (lf 3522863) (lf 1062958370958917668) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 11140464678) (lf 1138823)) (node (lf 417827) (lf 1080980469741125716) (lf 417827) (lf 417827)) (node (lf 14698504331) (lf 8043735271623384268840) (lf 14698504331) (lf 14698504331)) (node (lf 16175194287) (lf 765686710423339016) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033385995) (lf 3473785) (lf 118760409694256) (lf 5033385995)) (node (lf 96218878664843) (lf 8043564121643404345360) (lf 96218878664843) (lf 96218878664843)) (node (lf 121510330785989) (lf 8855392014166615818286) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147495) (lf 118756651335692) (lf 8121147495) (lf 8121147495))) (node (node (lf 87970662170760) (lf 117658683621400) (lf 12348883000) (lf 87970662170760)) (node (lf 3959873587) (lf 837765192095219736) (lf 3959873587) (lf 3959873587)) (node (lf 6241869853) (lf 1004413776705437704) (lf 6241869853) (lf 6241869853)) (node (lf 16980599021) (lf 972870987932844052) (lf 16980599021) (lf 16980599021))) (node (node (lf 10537361555) (lf 927848737165393964) (lf 10537361555) (lf 10537361555)) (node (lf 11585104751532957843482) (lf 8855220867485170778140) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7986798631) (lf 14966882372) (lf 7986798631) (lf 7986798631)) (node (lf 3375385) (lf 93461709930532) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483134469) (lf 3359055) (lf 1062940778773151782) (lf 2483134469)) (node (lf 100617059360903) (lf 1135043458626453624) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062970471896088716) (lf 7895990184446622285868) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13577380161132323242032) (lf 8117369107938839773192) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 9887652990688889487364) (lf 3506559) (lf 1098993765584617520) (lf 9887652990688889487364)) (node (lf 59926403964941) (lf 9298086833846011674640) (lf 59926403964941) (lf 59926403964941)) (node (lf 9003002018649834406084) (lf 7896161326730020814902) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9150697582724241866934) (lf 118756651433996) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 7748434236364146507923) (lf 774708756574732316) (lf 13154189380) (lf 7748434236364146507923)) (node (lf 7852154901) (lf 954865381221548056) (lf 7852154901) (lf 7852154901)) (node (lf 1827035) (lf 1004411578487455764) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 7748434233061047418900) (lf 974959) (lf 974959))) (node (node (lf 10478164982626875817996) (lf 819750800632234030) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 2072749) (lf 7896134290838605381660) (lf 2072749) (lf 2072749)) (node (lf 108807751488355205487820840) (lf 1826920) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522847) (lf 120952453464100) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 107763548586026) (lf 4765048839)) (node (lf 57728185999399) (lf 6420169578360718196752) (lf 57728185999399) (lf 57728185999399)) (node (lf 102157552558725185994768402) (lf 8855274919476792344620) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846332147) (lf 9002893888271801679880) (lf 16846332147) (lf 16846332147))) (node (node (lf 1171471) (lf 783715955024183312) (lf 8707746006181656166450) (lf 1171471)) (node (lf 26941189349415) (lf 783712100156669976) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798002144061571270) (lf 9150548933142830039098) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141303956054201) (lf 8707754992490189996044) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 954848892909928580) (lf 1116978477548199964) (lf 1098997069622706246) (lf 954848892909928580)) (node (lf 93696104730989123407757334) (lf 1080983764853276696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1876131) (lf 122610311200804) (lf 1876131) (lf 1876131)) (node (lf 1056893) (lf 8707745989688981749780) (lf 1056893) (lf 1056893))) (node (node (lf 270359) (lf 927841589735833654) (lf 270359) (lf 270359)) (node (lf 1663171) (lf 9298275991627431346204) (lf 1663171) (lf 1663171)) (node (lf 68727060930667) (lf 666607514862911496) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309867) (lf 101162049536036) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2751602697) (lf 3309933) (lf 882803388063301680) (lf 2751602697)) (node (lf 101166412513416) (lf 8855193839290336739344) (lf 101166412513416) (lf 101166412513416)) (node (lf 1744981) (lf 6863008546213539004462) (lf 1744981) (lf 1744981)) (node (lf 112434676557187077582389332) (lf 6124985642184786214924) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9346855575561) (lf 107212852920344) (lf 990889781536456754) (lf 9346855575561)) (node (lf 26941189365777) (lf 963862685005709336) (lf 26941189365777) (lf 26941189365777)) (node (lf 51133398212635) (lf 9298276022413756923988) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599003) (lf 801722100888141844) (lf 16980599003) (lf 16980599003))) (node (node (lf 31338296188937) (lf 981891932425502760) (lf 14764802140) (lf 31338296188937)) (node (lf 31339772715033) (lf 6420241642551826022428) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047258149) (lf 122609640030256) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 990910675210174484) (lf 3318163) (lf 3318163))) (node (node (lf 1826959) (lf 1080966176089964602) (lf 1826959) (lf 1826959)) (node (lf 8486466157489704943750) (lf 8855220874082240544808) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507057823917) (lf 891787497707962376) (lf 132507057823917) (lf 132507057823917)) (node (lf 3309873) (lf 1769508) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 8707664934791293583398) (lf 1204363)) (node (lf 3020234789) (lf 1080981571400237142) (lf 3020234789) (lf 3020234789)) (node (lf 15906463941) (lf 8855401018067335692328) (lf 15906463941) (lf 15906463941)) (node (lf 16040911023) (lf 882780298319101960) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 3244411) (lf 13288128560) (lf 11476770955)) (node (lf 129205167055019) (lf 7822239221555506102288) (lf 129205167055019) (lf 129205167055019)) (node (lf 117112149942421) (lf 9150548926545760272430) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986896951) (lf 747674510937079820) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570207763) (lf 131952334995480) (lf 118759604682808) (lf 5570207763)) (node (lf 133603213631667) (lf 981880382318559256) (lf 133603213631667) (lf 133603213631667)) (node (lf 8389369885) (lf 1062972116733624328) (lf 8389369885) (lf 8389369885)) (node (lf 17249050861) (lf 828743699055116308) (lf 17249050861) (lf 17249050861))) (node (node (lf 14698111123) (lf 963877534184423468) (lf 14698111123) (lf 14698111123)) (node (lf 16845856947) (lf 7600878299267658596380) (lf 16845856947) (lf 16845856947)) (node (lf 16577781959) (lf 1099000917779185732) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 891806189405683748) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3539279) (lf 11408900138) (lf 4630814725)) (node (lf 8486285992611741450374) (lf 783705503086870544) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1504262753983447054) (lf 9297942734051098345516) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 140753663541484) (lf 7231952413996934955016) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 86321394720907) (lf 92369916026920) (lf 134154915053616) (lf 86321394720907)) (node (lf 59926403915789) (lf 9298113855443775946768) (lf 59926403915789) (lf 59926403915789)) (node (lf 9003002017000365523092) (lf 9298113876334496874550) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13872528070710259515496) (lf 97865930522636) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 46731190542357) (lf 878297595318222876) (lf 118760409989188) (lf 46731190542357)) (node (lf 7852040213) (lf 1135009369000722456) (lf 7852040213) (lf 7852040213)) (node (lf 23623073824) (lf 1099000914557960212) (lf 23623073824) (lf 23623073824)) (node (lf 2105583) (lf 9002812830075578630164) (lf 2105583) (lf 2105583))) (node (node (lf 10537361557) (lf 954858784151855150) (lf 10537361557) (lf 10537361557)) (node (lf 516151) (lf 8043735265026314502172) (lf 516151) (lf 516151)) (node (lf 7315742763) (lf 122610043732050) (lf 7315742763) (lf 7315742763)) (node (lf 3260709) (lf 828760191729549348) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 8707755008982864412714) (lf 13355786375)) (node (lf 57727649128485) (lf 7822122127965194256400) (lf 57727649128485) (lf 57727649128485)) (node (lf 133605092925651) (lf 8043735273822407524396) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315699) (lf 9002902895471056437256) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985295) (lf 837759150552727568) (lf 9002902918560800620594) (lf 5301985295)) (node (lf 91277957943850287122169870) (lf 954848888546885656) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798001593970114710) (lf 9150666026733141884986) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1121531563521802424) (lf 120955675049996) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3691192343) (lf 1134996726765027356) (lf 13556842570) (lf 3691192343)) (node (lf 101717107859607) (lf 1135039055815114776) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892515) (lf 1004410480183771174) (lf 1892515) (lf 1892515)) (node (lf 17249050873) (lf 891794097059708948) (lf 17249050873) (lf 17249050873))) (node (node (lf 188431) (lf 1080971125167358006) (lf 188431) (lf 188431)) (node (lf 14295801989) (lf 7600833269868454576168) (lf 14295801989) (lf 14295801989)) (node (lf 68726792429613) (lf 7305577260705321746440) (lf 68726792429613) (lf 68726792429613)) (node (lf 3440941) (lf 13153894436) (lf 3440941) (lf 3440941)))) (node (node (node (lf 92918464454789) (lf 3408241) (lf 1062947375842476080) (lf 92918464454789)) (node (lf 101166412513416) (lf 6715389541134645952528) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327135158341) (lf 9150404811357684154414) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028069) (lf 81373255860236) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 26940249612301) (lf 107213926793240) (lf 7305793459875714990136) (lf 26940249612301)) (node (lf 62125695688721) (lf 1134999473395925016) (lf 62125695688721) (lf 62125695688721)) (node (lf 12765696388745191309338) (lf 9298239996915272777818) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846250203) (lf 9932406804) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428896601853558792) (lf 1080971124227833896) (lf 16375513192) (lf 10330428896601853558792)) (node (lf 8120639529) (lf 7822194192156302082076) (lf 8120639529) (lf 8120639529)) (node (lf 7852564549) (lf 1004410480989077554) (lf 7852564549) (lf 7852564549)) (node (lf 3178765) (lf 990873288862040084) (lf 3178765) (lf 3178765))) (node (node (lf 2214830097) (lf 1116999922454822970) (lf 2214830097) (lf 2214830097)) (node (lf 7046995977) (lf 7822239234749645635624) (lf 7046995977) (lf 7046995977)) (node (lf 15906676909) (lf 1062924286098178056) (lf 15906676909) (lf 15906676909)) (node (lf 3506485) (lf 16375513124) (lf 3506485) (lf 3506485)))))))
set_option maxRecDepth 524288 in
private def p40300 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x116e1e8845a87c30f4c1f041598a6e0562930c21924c149ae10d926aa54b081c917524b8b86492a944c20d246511d63308474a3b30f348ec5207877a481a907c537241d113629d844c8543086c15042a584360a92151c21b0545141e29b850688370f5c20d5045843a4112223c53b088d111629d8444889714ec22542418432090211ec2190479090e10c8242854f086c1534323843a0c8a193c21d064d11be1ec846e8477086411d43f587aa0fd226fc53909bd137629c84dc89b714e426d432b843a0caa192c21d06490ca610e83288553086c15443f787aa0fda1f9c3d507e50fbe1ea83ee87e30f541f8447387b211ca26bc53909ad136629c84d88a1f14dc287450b8a6e142a284c5370a11143629b850ca4d30f54944525d843649722b5c56b24d1475e29c91d6a403087490052a38c2e1912950c0cd24654a7e08b8061047d4a760be929b90ba1e6e44a879a820307fc059810103ba06c294cc23b048216741784e2b80e638aa94bc2ed01da039404052958ab61a223e7c8950f9d213e431884e900b2254402529380c207e2948c7e50f994a3e2d086daa51b17a42f9856ca5171d3c17581f8a51301a42d183f6a27b03b407480289ee73dcc241847f1ea53dce7b9848b227911c61ec8470a50f03948e15285831606d2941c1a3250303840fc527f83ae131293ec75b0a3a49cc93dc20124f321940da87ad90361eb21f0c04507c149de30986110ad949d642e8893912a224a939c2010a3a1502938c73d0e861caa238c66108e149be84e8f2d090242da238c13508e149b660d8b4f00e62af2902c761240a497c2b6526b87ae174c2b652698aba0074120526780ba02023ecc8190fb1499692f9260a4c714e4273526180ba090292fc5a10b3a1d3a902c76124091df61ec84708ef7215c3be46518086021a2cbc0db05c10d3e2cb8651069e1534115877b10dd49762e980a7054d496e3a9866d0e1d032e10480cb02294966929913ea4af0bbc92ac61f0c3615b289fc21501220a4a896d255227e0ff489647d3856e1f4a92ac3ff07f64552929c8710efd49463a1873b0dc1493e3aa870ea49b195c32d83a8881b0f3c2e1840d2495491e01c9246a497085404c8292a4931a2c32c84b8a48f15ec1ee47d38af616fc1e68215012200e414987d307b9208e42b88228f27215c3c952458daa490e256815307721a2a920c5850e4a1a2291fc727247b1294345479590321e5291dc5510aa61c0a8d0c5a3234148e60a481b4a46f18341e082ff01b60b7a91ac8a3114a21fa919c0e5022948c630685dd0c6d48be3ae8542a45b1bcc3af874ea4570f5429d853907ed48a604c8290a44f039c0895149a44e16042be9148a44f3f942bc8fe688eb04d423a4355877e0d5290fc3d500c603c41fb5021a43e09841259020a44b14e48d18029032e07e23f2c8b10fc906ce2a181b32447216c910c8a50f49487e6fc8f8f04aa3f3a8dad1b5106d1bce37a86f30ad94876106921b81ca045a90cc5cd0c4508fe10c823ea34308648d052178ece0e1c1e4521583ba041a08cc20d0231484e0c684fea423183417e8638889314ec0788448a41f1bec231850a90c3218c430520d841a045a905c3bf044a183417081df06ad482602391bf0051481e377819307294816308874ea40714dc380874ea403198409a8326a3ff03941068110a3db15348f685e4a3fb185c32151fb808e07340a846e38df21d3a36fc6e30e7a1b7a8fcc7610e5547de43a87bca3eb21244588796a3e71c2c2f251f184be0ab411051ef8a9a47b6439889b10cd47ae31585e0a3d316f42f051e780b6016400691df23cb0e840fc51e3903e21d64468874a3bf072408780d48fa7477c3e951e18d6a05c41b4482d905a477e44d881ca3bb005c0078082a3b720b444d87b8a3b315fc01e848b07b9475e35a817109b5475610081e30a821ebc4588858a3a702ec416889b0efd47460d780bca39f058434c8181239b1b1c8e5c79f10c622628e4c4ad02a5471e30a8642a38b07a40f382f30e920daa8e1c61705e5374e1df815f0d360d5c36385e7900222c444741598dee142a0a9c1590022054a2f1c5e305760ae46e945e39b920af46ff408b813e0352044c08b001a02222a3c5e70a8e178a323d1bf02a11906320873f0c8d47062de85e4a37f049c09281f8a37b135435b44498c4211228ddc53b0c4211328dcc0670051466610e9198a36f468c0fc47cb8a7611223bdc77b0f9546d6458887ca367226c41651b188563ff2438c89b0fa5211606a801f02a11dce3b988448edb1db4438440d881a1ddc3eb51af905a226c43948338bca17843aa86388eef1ddc41951ad895646aa3e2c89b0f8946ae1e983e08fab22343ea51a9825612540ab51a78216469642f878d910a1e328d1c16b02de00a20b4c16d02d200a28d0c0690481467e29b8411089107860f081dd0dda0e5c388919d901a22c4450504582520c9a348c07d00fe00a2080c0b302011a2e34885530d153a8e7578ea3057e4112757c2bb05720ab47574fbb9d1a3eec15b8f969d2f401c7da82bd1d2d466e8098fbd057a3a72763c2bf05763aea723cec701fa391a8ccc1290cb60c9a72dc3f907fe396a110c2110441465e10c855b063e090a8cac06100ca07e28c9c04702ad46468c89193005a00c473a5193a322375401b8dc6a32300bc01a803b1b91) (ReplayFast.packedGroup 6 0x20929d5d34d1899061e09d8186a5ef4eac56685dd25ed4eae0599214a7530dcc9a553a781b618340848597274b01ac111827ea747010c94c8028a743010c96a539fa56e15029cec1ef022d4e6e2e987caa733167c1fa5379840204fc9bc9272a72f12d48d5539582520552456c2a50542174c456539390962172704ce671bf20934704485390a6216a9c8c0dd020d4e3e30580dd24c94e3630a9356a71721249c4c8590a894e1e0cb81990d214e160639224a707065c0cc8028a703057c0c048898b6601dc31a888902151ec63c687b0a6ff088c1b5537d8c6e46d421e52c58b6601dc962537b8a8a4de694d8182a6cf183406d883f106e1e443f7887d26cd4dde2a293758c1a036c42c885f0fca1e344419367a46e4d9c0835329a65214329b9c5e526e31e1443c536f830a0e5a9b6c6ad0e9d4dae307843c8cbb19743a753698c1e0b7a9b3c2b70c6d1dde3bb87b2a6cb017c041536381b61834932536190be220c3c688590fca0c1c06d860d2422165c12c8108a6bf062c3768396a6bb172c151535b8b1246aa9acc2b91d514d5e3b48644a6ab20ac42f52e78ec24b9a9a9c285072d4d4642584c6a69f01d4084463b81ae077431d530783364c1a96ed2dd0c6d4d360af934b840e01d49a4c545253606029a3c73b0e7e1434285925d08ca44f4178534581a2053c0e952b98eba4ae4952533f81664cfa9a1c2ed05e6186c15353418f361e2a987c075261e042a99fc30501b60a140839237267b1f943c3533b90c2151299cc0df087d4cde28f9332a66b1c042874187830e06d2999c201060a02cc95292eb10be07743c68106a66317dc2b6532f87ca4cb63518167098d4cae2fd8640a653101c972c60b25c91bf674a8ea9055a3ad2190c6fd033a0c841d45327a4020ea2992c7a70f3605f2456c1a50a191eb63d688aca647039c08b5321857e3aa298fc15b03f14c7614182d2a57b35d403992bd1c454c6e3b49289085a47f298cc05d047d4c5e40a88610a814c562088508a627185407391c7022a10943e5531182124c3e3c6885f0a89485690a81b6a61b1bdc35a874ea61705840c053098dd613fa983c4110a194bae10092eaa5e34bc421e53058822112296bc6ed113a1834142887d0fca203496b82dea607033408a41e18dda1c440f088a10fca0b7a980c8870c714bfe20892fd834a1c0428652fb819e045231dc39705060bc231ac63b0e6218d297cc2010a854bde38887350c6d4bd60738114a5e7039417852f1880e10da977c5fd25db1a1439552eba54a4ba691181b6a5cf17e48e352cd81ca4b32972c0dd08794b8e0c581b6a5c3182c1f2843ea5bf48843cc52dda5a2151296dc3011bdd4b661f28402a5af07741cb52d5a5320212969c54325a3218444352cf91120422966c61705e14b2e31082f0a593183c17052c78baa0b4a962c109111218e2961c10b0f531e343d452c18ee6208295fc6eb09f94af694c8081029e01040e952bb8a824ae638892b79116216a95ad2a52567469408452b184b23ee2957c0cd03a51ed63ec87b4a55b036c08452ab894e054a954c77910b14a9e03980b302154a8610583c8a533016402d81f8a5071dd43d951a7a34e4a92932c1070c6e22263c88888a46318542255229802e0202909c6eb2425482e06e8108a40b04d419451f38eae47c628f8540a3cf11fc79051df910618da8e8c61705dd205e40b8864a04304d433083289ba7003400c8156917302ac08c48b78e1e15e438848b584324812459c01723cd22c610c9298869f084c1a748af843249920d9c2010365229617e920a914701ac810489f8eb6150244ec7552461226e01a91d0912b15e48f9488d86f6374a442c20b2541218e29b9282881b026420645978782165a42bc5c3245120f602091de903715dc8f842df87820b7a149c21505250a4610a829086af0efc1ab422b842608aa113c213044d08a6109822885c30f0417042db87820b6a1a9c3bf06a50d461df835087270ef41c942e387820b8a16ec3c105b90f761e683dc88b30f4422c445587a2115222bc3d108ad1ebe40d87ae902f206c40b480b9036202a3f7c81b0fdd1e4640d879083c7218c0f147ab90c61eaa40cc86310791e3e431878e8f3f218c3cf400b9032002a3fcc8190ff11f0e40c87c28f0b20643c2477590ae1dd23c1c8570f05220e44288829077221441d482b910a20aa3f5c8850fd51f8644287e0908f225442347fd912a1ff2425c895109520a644a8828911722944514853914a214a407c8a5101d1fee45287fa8fbb22943ee4869916221a23bcc8b10ef121464588850909322c44244837916220da406c8b110192006458880090f721ec44546f1911a1bc20cac88d032921564468854905f223441747f5911a1fd23c0c88d0f011fce44e87f28f6f226c3db476b91361daa420c89b10811ce645c873890df22cc39c486d916e1ce2435c8b50e7121a645787388de3227c378454d90d61532433c8690a991ede433854c8f6b21bc2a647b390da15320f1c7b503c51ec63d981e28f5f1edc0f147a18f62078a3bcc7af03c506563d0819480171de400547758eea002a3b8c77100151dbe3b7800a8ed71dac00547a58402150c42d88a50f4a062c0da88a30dda1c3c42c88b1101a0cdc1ca4399877a0e621c8c3bd07210e561de8394872f0ef41cb440b879e102a207c3cf081d)) (q (ReplayFast.packedGroup 6 0x48549d353b5884a42c290ac30525ae0eb41da83c90a6248549b38c2517f226044c193bca6cf0df410f8fac999f0c1439d853113f627fc66d819b260e14349a28ccf080e4d1c06e860b087a4d9c6445215875a0ed41e4853125ae48549da8cc518fe278c4f093bd83364ae29dac373210948561e4873b0e7a0eb4298911513962734652819b241e4d44285934502d2119490a53a78a6224944938b3d16b24b5c0cd8b2325734d149a347ef8e7614c44d889ad18da066c9da9307268a4d1c41f883718ba30f43c887ef10fa037430582ff274e165c084863904b22fa2844c7550a621e9484493bd06de0ed49a68c4d070a2fa418392b8a77b0ed45885089a54a216c4458859106e20343d282070eaa14c41e483b5075a1cf439f8c590dda1c3c9da8c6d0326481c19883172112313417f89f90c7630f29dac9ad13621cec298819b260e14349a2934718ba101c61e80dd26d527f65ae82070eae27f41e4836f076a31c42a2885d10be1e6c3c6887719920e14614807306024ea60c081df021127f610387570e7a1cec9d48cfd0a2a1bac2a0885d10b2216c3cd888b0e1e27f41d68cde93fb20340c9920706620c5c19b8cc902fa060c0ef807313fa0e1461453b18d460d529d7c45d0a12136c20b91a2a753066c1038531260e14342858ce7080e113c22e80dd19f205842a2885d10b2212c41b84c50e6e10f29bec44924ba4b2a9a8c4170346143299dc04301064ca600c8150a5bf4b7c0d852f7a6a220e295cc0891c4e01dc03a8afca49f4d040bc521586520da2909c19f03f1481628681ef0f95477e37686eb19b544561c283c90e7a1cfc9dd4cd78f5a06da659c7ab1029256e40787e692af060c3ead34102051b9e3cd87a0869b1d5c1a686e717a6299410387d51732036c17f83ab170e4d9c3d285110a2a2f3c38081a525fe14345dc840726d51f563ab83ab170e0c142ee87a50a2214545e78701034a4c149be47a58bba0c143ab92a52572217c39a91de8dcf0d343738acd0a3e08043ab83ab151a17748f9885b10be4884445878d11061c4438992f70dca1bac33a8ac9157a0694292850d22f2109476f82b91ff11b9e1a687a50a3e4a9442d888b0dce0804910818710be220c3c688590fca4cdc3ab87d512ae48541d580ad015e26ac4d78c3d01b6183491b810905c218e402886370b7e15c42c9928292af0bfc1d58c3c8fab147c9528859106e4cdc38283ab0faa1b9439a86eb18da06949828c5d01ba10f4203850d0a4a1a2c6318675029220ce0a98f708fab147c952885b1116216441b93370eae1c3c33a8c63106631b438087d490674cdc28f92a510b60804910818d277e06d23eac1a5260a14949948c5c8f4b147c100834d23e6216c91093c3075631c22c7c04701a9103628f87a4869b1d5c2068bd314ca2ec4376858f0a22146c28a8bc3179e1f545cc80db05fe0d344198ba9062e4edc83c434d8c1a0bfc06d8bb10b1e14545e7851b1786144437683bd040e1d5c1e490850e7a1cec4ab87e510d2165c111895b069a2ea24adc9f9030a483c285920506cd255e103875727111f561038bb1260a2ee406e87d510662ea418b895703b64ea45734957872a4cec40a4833840e0e145b98ae70a8a0c1c03992b28fab4c145dc860b01ba2ec410383c90e761f545d48317275e4e223eac3c90e7e1cf49dd8b73060e4ed48424609852e0bc22c7c6ed077a081c4ad89570eae4a943ea92b910b2216c42f85dd0bb6175c44588830dce20cc2c78b9901b61822206c7570a3e10343d28aae881b147c3ab840d0f4a337a4fec80d13f20e5418b8cc893f30ef44068779072a056c45bc31506d1103628f82010eae4cdc95287a510b2216c42f89fd13f21f9441b88512442222c3c68883030e1b9c45b9215015a02bc9278ccf19664294224840d246e3222659c4070822484c66d48b78a3e4a9442d922110ba1e6c3ab87a504020c1c60693bd0a3e1d5c3d282ff19120c1c606870507921cf439f93bb196622dc3458cd30cea05248bd8f71255645d245bc51f254a216c91082012782222c37381870eae1e9445b86eb19b6149488a8cd70e260cec7fc4cd78c5645da45bc477077e147c952885b1116216442889f913fa1d5c95c88b710d2175c35086a30a9a335c3b984592762336c0c684fca763149422e9166a75f203441b8395087a0614203850c8fab1bb41de830716e6081c18282ff12b6255c3ab854327824ae442c885b10d2176c2eb880d11161b9c9d8838517520c5c350839310ce1f549d78394a7631a4c5cc895b12ae0f249d8873f072a0e4c9dd819105222ea43ea86a110cd4f160af817ca78702cc0dd813d16b94ee611682ef05da1d249dc53c18e6a189c95c53bf827a2c429dec36f070a2cf4659813d02be06ec07e81788eef10fc21e85910eee103a9ddc22d05e64ee60f9836aa6fb2ee428680dd0c16101c9be53b7864a0c8c098920ea76b0df457353b38b4601a41fa53b1862a0c5c5d4822d06cd4ebe0c8829090ef057c9d44833840e1d5c2a1885f1106216c4458859101a256c4ab83bd0dda4ae445b85d70b1e182406e863b0c422ee2304c85f0f1a21644068109020e00b405d819101220e5a2c7c77f0f061edc43b86091066163c43452cb81e24b2a927c0dd0c1610f421f81090c6e18e42de859100a6176c94146e78cd21b9c92753ad8f0a) (q (ReplayFast.packedGroup 6 0x1512a14c6a302ce0d5aa13c20d284b0e2ca095423875a4d0aa10c28526bd507e28f81b6a83b058434c84c4a83720144085419901e21ba851d0a307f6426aa0bc2611f71505695b8712a8271d9c1e45411a822504c7eb825d2115504e13582651f59504670e8e4904be37caa07c85d10be224c44186c70e6e18c2a06c545280e202e4058864a817124c26f5209813e086c90454098402063428b92e9a5d21502099c37b0265501e1bd815f0d360d5a75cceb9057e0af47dc4eb99d720aec74c5405a80a3acc15d8e8ea80b0afc15e8faca8073b2415c8fd8a187403c86182b91dd549fe34c93f311322184427927f0a8950069ff8c6f0a2e2e229ffc5150a3e2e0a774c5af18593a5e74b8ee9057e0aec75b4ee9a17a0ae477453fd8bba1c4a9fdc17109bd4fe628a8ae8a7ef1bac66d53f5840a06029f9c6990d8545561f29154a7e3057c0b08c468267057c9f2412f826604bc0fc53ef981630ac9af8b70a7db16cc20153eb808a021a9f4d29b02f14f9e0078017010d4f963ad9349840a4d229f1c0190036007400b8209019a1a440718112a7c3066c20a850c81a314c406883df08714f7e39d8644a70301d49c053dd96c214545ac53db8a624d140cb8028a7b31d742ee86eb0a2a1c429cdc2a50c324e6a9ebc0cd0231112e31080f108954ec60b393b0a7ab071c8df53d3813e4f462e582a4a79f17e432053cd854a028c04f8114a797196c3464e8d860202cc74653c981ba07fc9e3d1f3271f4694083431d8eba081c9c7423781da08dc179431b863a0c6c3b8877308b51ec63d88106a787081c98853c1808203529dfc45d09b54b0e96181b0a5530584954854481f7062c1de81ff01f606c407c80fd0f421e6c0bc40fb8f4e1e8c3cd877901f605e295cd2b9033e0c8a9dec5850d11333e3108ccea76f0bb40f9836ca76b01d40c052b9a4024ae419253af8ba20a9a9d5c1db072d4e9e0da81db02f14dde09e81fd03694d9e3758710a69b0bfc31b532585fe2e6296ac181257b1e7c40452bba64a06ea659ccb303690d3619a8e2c833306641a652b98cbe142a936c0430105485694c8082a22b10f4715c83b10bd33be14192c683c3088c13c4197832e05340e94199833207845668abd075a2abc6778a4e9a8b0c5c9034cef8dda19d43aa8ce58a36081443f41e1875a07823eec1670fb932f615c810283c306646a2836f1c561d541da9115257207843aa87a50a364d3465e41e18eaa445495c8203070a0782669c21f1f7907862ee83050eaa1e9428d851519a64aec9368cef0dda14dc0cd81e101ae03c40848ce50f1e182c4438636a3bf05c426e4e2b8eae38aa88acc6318b219d428d86ed0e1e4adc9524d4587921d441da87050d1638ac8ef91151a8a485495c87510f4a146c43b8cbca5732d3c28d87a49a8b0c146318d4518b1477e8ef921525724aee66992d7193148566318b110a3619d40a290c1039e3cb28efc2ff060a30f288ac7050d16445484491df242a4ae633a90b2a42b2d3c9b38c1aa3bf318c5888be90cea0df48475089860e0c145f44e2b99be33cc6a2c2070dda146c33a887f8a821fbe95b870e8fbb0ef4351831706aa1ce640587388f9b037406d8c8e83c317743aa81f906be0bb417982830c0a18dc43e887f101a1f7444582c30e1a087c19a8393181906660cc8acd075a1fbc5578d45076a2a342ee81e10a2a2b243e692d715351f36298819b268a23bc47687cd277e48541c641e1951a177455787571c562a6c306828503c138ae3ab8aaf0dda2a342ee87111152220c450880d19b618dc0ea860b072e2ad414192ca9a8b2abc37687ef11de23b429883b5151a177417c8303153629e41c28a4f154a081418b8cdb0a2a2b249db819b0a624d1490a814d08ca074c284842521d1336e3ab92ba93fb0bcc117823707191fbe47788ed0a620f241da83ad151a2abc2ee87ef13fa1454564819b25ae4d149a38a9a93fb2abc37687570e2222ac4308a4f040a15023f7c3ad155e1bb41da8a8d0bba0f243ab88ef11da14c417c8303153629e488a8aa5062e1fbc40688a10e2214549de8ac88fdf2abc47788ed0a62481c1ca8ac9030a4ae20ccc9fd211206643f74cc5a27a0bca0ccc515075a4af40cc819b0a62483c18285dd0f9a0ca49a282ab0e0a33141c68cdb1c564b5c59e8d45181938ae5918bf91a8b087c0398d4499b71f449df821b043215942ab892513024a5c3018e2a998b1f442ee83050556081c1b787550e0a0e14662921519b64ddc644507fa75e11743a1850a99b70c143aa92d716464d3463f4cc58aca155c4f089fb0c060c5c83f47d187b20f5c28447cd833614c40a6846503a64ed42844199a57a1774182875523be336c96b8ca5040e0dbc5ac8199070a4d34662419996b2336c18282ab184a087c0398d4503de06649a1822304de1f443e687cf0f1e203444081090c6e181431d4d458a624d146a292d51bdd4af61d68755076a31b49d393ab17d214c40cd92bd16214efe89e853703f205a41af93510e8a0bca9d5c36f070a4eac58853a78a62066c9a289ad13620c1c17f8be9187a0e149db9215029a1194284850b026e49743a281f305e1485629b913d03f248543a2861b26a200a4153806505d9485617882f324ba08bc284845d02e51fbe3f79088999f03c417947ef87920eb41da8755040e14543f78305199e) (ReplayFast.packedGroup 6 0x1f646d981231b6e001c68b87d9000e35dc6d981231b6e54441fc8da0816b1b9c0bd40079aee1f646d98123007236dc2ba847907ba207442087c50a9615243a085390e96170c278883108b6001c08d80b51ae236146ac83ff1a4213ac36d95291ace0934115839b06920c8a05ac54b0fb235dc6d9812308f200e46db857507ba207442084f108b6046c8d98093081620c42e185bd104221ec41287850b72048422a94ed07fe343c6868d1f016a0e6c166800f054d1156049853900d6010c69380b58cee1c240a881a9017602d415c816581ba4f0a090c54b0fb235dc6d9812308f200e46db857507ba207442084f108b6048422a8165023646cc049840b104221ec41287851abe010ca7686770e1205440d480b501ba081c2a288591a0a1de26afc7d91aee36cc0918db707fe34223ffd4750ffd048e0918d949a2714e429d85930b221dc66af92691b25048e6cf951b1b3211ec3268db70ae6024c3a0874b2a4a1b6c3b88d9307fa164468995291abe084c02b94a11afe54b409154a1aa52357c1098043012604a40a881a929420c8ca95952d806e352aa50c3cf294154ae1a48389011203d46a580b5049a1dfc3e2822aa9430e3c1cd8d6b1a960acca504771aa36366427880930a7214dc29d926907de0fc46af855b001a013c00c805f0426344c0168259024635fc194904502a20e241d8839b17ca352c1598d6a82470f3c41881230ee1359629c853b1aca49a46d3552980864b7613a94ee9b8314e429d8d6724d236aa6bbd2dd1b8235daa93c05f0ca1549629c84ea9b8312ac6e04d6d809620d62c391aa8fb31f6441a8d6d1aed4b76a828dc0a27f172c3014d798eba4b726bbc0ab0861345e1ff8d169adb1624a2b4835aa0a34ea3ecc7d91a7120c627894c48fb312b46e08db708ee12d425084ad1af235b46d785c31aee366427894ab106a20c43ec8773298a35fca91838f227e0acc6a54d778b8615d401c83dd103a20948d987c32956354c40d8d76aa47196ca67c129065135e625084b508ee36dc6bc8d4b1aae354c6a7857500720f74278881d108253146a3865b0252533a6bcc4ad096a11dc6db8577006e548c6cd83dd104a1f0c110825f1af1548e15c8d78aa43196ca67551f912621aa3b8c7730ee1547693a86c6aa371254237551982c208143ab9517a53a1502a8ac2052a2705f43cd885d0a8948ae02f922aa3a7474c20755118a7214eca75550f89220f8244ac2b71129543629b853b2a17029c2e9841aaa131c9c29a55078cb60ca2a82c53909c9540e44986c6aa0300e496054ff8a7214dc23a54fd8a7214dc29d83ef07e2156400b841aa8f300fca3c54fb809612ac0aa4ae395c6145c28f8b5aa9f31b6c275536981be4da2a7bc539169153d69688542a9e71d7495292d1a5a218e23c0c0b70f021dbaa78c6ef28323512a77c05d010d11be29c8537025611ba23ac3d908e953b629c8d278d7213aa691cd2724d2348aa75c05f07e153a63ab8712977f2f1428a8bbea96f16f42bd94b6a9cf49d42a054e5843209e2a71c51b0cd6227c9fcd2750d852b8e9fc8ae2a9c312741f054df8eca1b82371c7610dc5537602b8228a9b7536c19a83371ba9536e6ec833f1be153662a5845aa9af1bdc28354d5854a156411f54d3812602daa2fc5470bc219aca2f54d189da1aa427254cf87360ca2a66c5bf056e44faa65c3590481532635a93fa8f8f1fd43e352c1a5820f72a63c6d5247d5316091865308b5530e2df85e48e47161439154c18daa1a2a66eccdd0a2e2ecaa5fc5610d0d52f6278845aa9771f1411454b98b7e1782a5bc3dd296b478c2f054b388fe0f728ecc7c110464762a3cd479044152c600f8322a95f12041ee5479a8f21f02a56c2bf044122562df8894a957024c278840ea95347dc2f054a789261b828e0c0bb26e24702a52c05d24d9528e3eb878328d152862e187b52495520e15194830541527e3b685b6a93b05849f9949ba39605f2a4cc4ad0dc1525e2b08688a92b196409584a10ef9524e006801902a9524619283230ab60064121548f812202daa46c5590485522e2e980a7055152262df87b6a90f037c0f154858b4601a412154838ab2520600b8242a8e7024ca39547f899251f602f83f4813302642e1840ea8f7024c05d547990460f72a3bc80928eb1e7c0be54738f821e0c05d54718cb21a1aa37d465016d51b62b891eaa8d7196c1925469812202eaa33c01f02a951963c087bca72f012c9cb47238cb21c8c3475463813e0a82a30c7bb0eda1ef443a8577057618ac2f0945f8a9216daa2ec65302461162a2dc12b02a951662c484a907c14e5e2c49396a8af012c8d554558b120f82a29c05d04754d36306934ca8a30ef437688689f3b3e741fc8f9ea89f156c1f9846ca89b086c10c82ee88db11b426f465d8cbe1972a25c69b062e0dd41a954498dda1c42a23cf4322360cfc7e74609805244f4304544585e20bcc14c82310ad9510e93a86c8a6d7037c9b554418e7a1d2431f543f8a2a1bac88ac75704021fbc8f9484d840e037488a85449077037442688491076216421f8731285546e60fc812f237150f60d287010a1550ee3af86810db921fe3ab887ea873081403a937aa86f03840718028a86b062ca19c6ed072950c6359836ca85f1d5c28a8542a85b07fc42c885f0ef21e340d58102a723081c9c8542b840e)))) (q (q (ReplayFast.packedGroup 6 0x4c1a923c3cd248d215e10a8856a7a70b3c9e9523181ce48c2a98d06705ae40b2a97c1e503de0452a96c5910b2640a2a95c2fb05ee258aa92c8cf05ea234aa8dc013002a49daa86c62b17cd5426a08825b04d237f2a79c0910b7e0a42a76c09f0596016402e88b326860a82a6cc04302a9477e35a91dea96b14a4a5a54cb8d360d52a5ec09f01360bc2a5bc5431c5610faa5ac45d295552ce2158118a957066c28554a183ea079c0f6929929130114041547586720cf4700544f80f20ddc9fa54178e921d143319276a7171bec9c553fb80ce0fc29c7c1ed03ce074a9c5c19b08d214b428552fb803205aca2745cd8b9a106a96ec59b07e5498e3a4853902de1374915c06303f1484e119836a84db099c1369416a3d742ac73180fd1db944ae10480e303f13936726912b1b860ff489b512b9b82393a726d12b1b823932895cdc32255478e1fc8fe8a34f454c1fc917ea07340e48c791938b2608a286fd0df21f70ccc19f90eaa1bf3dc419a8f349ec3437c19a83331ec1437e799833f21bd3e0e7c190fb067e3cea7c1c33506663e0a6e1c3ff07f6453a6e0ce6707f239626d8c65d0651246629d80e703f11bce10c83d50b461bca48bd3fb02e2124c26e48558a2e1502421c917123215b2291c52310aa210a5e1cae7028a2f0a6d6c51d1eed0d1618b83449b53191413d8613048536967b58ff9067e45ea6d1c6190ad9368617f80db271e4a926cec5dd0eaa18da6cbc0dd0c1610fa6c9c09f054d360639f87450e5535fe0c5875b0402145c2a0885d10b2216c449880d24421b249038337036935ee29b92129aef039c6b9c20d25f535c630594f29adf06346b24d6b840206d26b3c207285d359610081b69ac31d6c9f94d5b8eb608149c5941c9a8f0cfc19b8d468817102c6d94d57823e52f26a7c05d010534be44986c29a470c1c0844d1b8cb61a22205c40b1b2e12a4a824d1387360da2685d51f27e502863db85b901411dc63ad94088b1f13c4a6c94aa88170fe42c785390a76102a2c7cd2f1a2637042c78d0b07fe35943b884ab067e34e2689cd57000e34e46918d65095a346c6898d4e9aaf0ce46a78d650daa54923b8c5390a761dc2689c047065a344c0e681578252055a697d5051ac934561f8800d2355163ea888da288ab07342c741218b1a164c2c881211a1648ac6b084551a7234bc6898d152a52353a697c58d0b2616440908d0b2456115469c8d5b1a9e359c6978dc1095a359222ac5930b220484685858d1ac2115419983391a26355c6a74d15865a1152689c5390a763452090c5910b26359409083ff1a2504862c885930a7204846a78d671b8212a42724d2f8b22164c0038d391a4611541968d2f1b01359e19d8454824304842c68d530b22164c6b38dc109521b542c4868d0cb6360419984549acf0cfc22a4121824234e26aec04525b9356ea888d611aaf09d402e94ca9a2b36049348d5a9a1714e429d8d1524d2342a6a9c5390a760fba6a7c5390a7636249348d5c9a4714e429d8d229a8709d493044558a7214ec22a4d3d813e0a92697c129039a464a68dc6d5095a498a687c3590649028629b853b0142106a686c3f91b3522560e78152903f081c8d34709842a15c4a4445e58a2e2f52091cd0d17a9001e00381230bca107c6db87091a9517962f281231a5917966878123000e35546db950d1a8634646ab85e50242352a2f2c5bf056e02442b883cd007222546ac8d552a36354c23c92470fa62074412881f071e21043c288752a4602ec2f28d470a32531268ccd4f1aa919de3858676912b0f34242889523c6491a68bc67119e9343e6db80071a7a53f46d483f91b8604846ce4123824635d2686c51719fd048e6db80070246107c237c7091b2d048e6db8d5f0f7a21d415c8577000e54340918d2f08de34f2091d50d01560b4c3a687410c7e36dc6af87bd10ea0ae42bb81231a1e345c6864d0faa1a02ac1698d5f0f7a21d43e08823057200dc2bb84772a1a0f7468784ab1b86345e29b862b23d6151c63585bf0a2a35ba687cd9d1ad611be2df91ea8247107468d40079b6e001c69c8d510aee00dc6b38d171abe048c2378d0daa0a370a237cdb7042215dc01b82b91abe048c6878d0c82471f04411846f096212cc25381229a2f001c69c8d511ace00dc6b98d7b0b7a0afc0e78d1902a5343e2de809308de343c23b84b10966345a6b3c4271a37346c6cb4d63825205426afc0370aee0ae412f82209a9f129ca824d418e821d343224d2787ba347e9d680ba9a371c246db4d19800e34e425884771b6e15c42378d191b5a35cc6ca83d10c5652d49234d19800e34e425384b108ee36dc6cd94b70c5635d268bc3cf0f721f0441183dd1b32367c689864d0f6d343e29b87c10f7a1e0c43a80bb0bca06a438285349a1b54146d74d058b26014412c8228905b15dc1104821839e14dc25995088fb3172c153470987fe0fe46d195111a3111be24d846e88ab164c2c8840b9a8249a46a641239b363714a598dbe800f34e40038db3024312aca8240079aee1f646db8db32a36048c1e685750072001c0908dad1b6211e432683dd103a102c3db82111a9d102e29c853b0b2616446b192691b4104866db857508160ffc090440b807211e4a55882d07b904866db951b0241001e6bb87d91b66048c6db951b000e0ffc090cd1b2a220fe46d240079aee) (q (ReplayFast.packedGroup 6 0x397e34d94e29cb739b472d8e509caf07bcadf82ec83332124ad441959cbe39cc1fc8e56823b0664681406d8cda1d4c06e82030d862264447879f1032078ca28886902fa060421e811d012e1bac09e814100da06543b7560b834a58260cd83baac0f581c53b82f51531581e17b830117ed581652682f71641580e03384d107e958061ce8328abfb2a8c931c20524c5575617b8ca918fa2c8410392638d36057c3ad95fca3cb498c8f295d4abff580453b82f52bfe2a62b00c2f706022fdcaffc62107e63932afec54510ba57ee3cd8805112657eaaeac6210e9a0fdc90f80172ba957eea65817d066e1b0aafcc62b227157de18b94caabeb45c43159172a4c7188493151e58c421d3426892dd002e03b48f255f19ede18ac7b64319828a19c41a3430fab8e0c3cafa831900d61cfc3a483c92b1a079c1058a8b161e57dc638875b026650ac625885d24260da43fe8083008a162cacd95f0abef2e14587873f0e921b6c37091c9027a3bfaafac3192be71cfcac68088abe30c54332834286330a0439f8be72b1a2a2c58780731bf10c3eae3836f063201ac187838507162c3caf6cc4b18e2057c9fa94ed8d361e5c3cf880111320d5418b8c57075e31cc9d6c7530cda1b0a778cc710eb60dbc5878205239e319c8ef838c861f571c18c80891de231c45f385510a9e16d41878c3b26323e4c16b8fa527ce0a92187d00f01ea0f0c16a80e5061e1fc443894ed2b92011402093ad1d3153b6a9e94ef1f4a0104a798e98a52f1d34020808129da4a5a778c7450e7e1d341c388af07862f9c04495ed1de157be80282531f213bc65878c4b0aa615442a7874d0c4630ec07382252b663e2c18b8c57075a2e1409e8ef10086191aaf6cb0f0e8a1cfc3a68387115e0f0c07295c9001e011402194230b162e1436a813d1e0157ae1f28c669bff017402d836c8633571c18c47099d2a03f46fc431987860dbc18c8385071609ec587870918e137ae3ad89a7840a1512384cc4b0446501c404879f2702564c545431987860c64ac98c7117ce2a2c2da80771bf90c665f383c30a9e0e1c6258b0f063230ec11e82251f2609ac6f5431998962f9c4d3855305aa57ac07a80e5061e56cc18c87f08b5309ac802431980f237fc6fe8df104a616a418c8deb0e1254f46f655eb951601d46fc55e980f216d46fe55e79ffe0cc47e255e5ab060e04ae255e3ab6e0e048445557a01e555c7f755e18736364aaefc3371f1557765f083071509576e0e080d4ab9f573c17e830714f921160238844abb32c0417e8aeaab2715442a79592abaf0bfc03a8b00abab019c8f2d34323ca0bb2931d2dd07de005c076926326860e8417647c784521f1c18455c9810e1d3400b95c925314eb62c58fe3200a48fc922900b1e06121c44d93ad248d5726ae4955caba70b5c5ec55d186be0902ae7ca6905fe2f62ad0c0752b41571eae38ffca5db4bb45f055cd88ee054aae5c06907e557261d09342a8532014a14554ba01e552c6ff55c78c563feaae2ca3d2b870bfc58055c1985e0bfc53f52d99bf63f841fd8fea904f0f9496c84c71092209aaddd5bb17bd4d569aa85448c631d64318402f805e37d2415c4050d8e20ac44b55bf874202949a155bd87420a9aaddc3e517c556e63ad95709ddb3bb407e8e72ab6f28f41838aeaab6b0dec1c18bdaab671d341938325073a04b40fc55b1840255c2ad7c09f05d956b60f481c901160bb2ad5c13d2a2556a61f284c6ab4f05140be55a58a8a051494e55a3875e0ca2ad0c07914d142268448a8c9d833bb474183371d81567e0be81db036156762da8be6ab370e0458755998e9a07343235597827a2c3aacac1f30221564e90e81172b23039c311558f87fa0ffc897558d841a0f22ac5c6bd231956263369128ab0f446435e9180ab0b16bcac1ca8d2b030bfc61e46f18de2219aabfcee301fa39a2abecc3f05fe2a3aabdc19918e955e6632866d18c521160e68844aaef007c06a55758a5e1caa95dc13d03fa4aeaab9cde707fe3d5aab8d51d0a8955be0a28b7eaadb1e0ca69556b860e2952ab4c4772acf1b5427640bd817a1512a81c69b0d8d02f642e869b2a0502e605e800301711ce634d8738aacb49d42a2556384120334088556197d60c1c54746318d3618c4363955f91262202aaec0e505d9556e42f9559910618c2aabc3f91fc95526aa48be6aaab19d43388c74aaa707940f78110aaa305849a4554f80be0fcaaa6c62125b9552e1fe8feeaa7b15442a7953caa9316bc5f45547801202eaaa2c2090221550e4349541911e1b0aa9fd13b07fe39aaa9ec2e7047e54ee00b82a4aa730b9c151553784a63e3aa9ac06100d2111ca92c4211c991826a268608a88b4954a22537b840a4dea9efc74527bd4aa610292a893fb03b44fe536385fe4d8a9bac30526e94c3e101930e91130c1c44452a783fe4a9a459c2cb116519de2bc8676a95f00f4a5754e38ea6538aa30c25f28c14fde28a93f6a1873ae486153fd8eaa4ff2a0fc201283d33963ab8ce4a703080c9c04dc3aa5654926e0cdc31b81215610088549b43081c6d04d6f8a2e35baa56c0372959355e23e8d56a90f0f04a4353458a624d12977c52f25dd227617c889ca9e70adca79472389321c8aa99c7690791484e0b69212922f1ad448b54e18b125382236c6ad08d94f8629693e0a3e708048f953078a5a) (ReplayFast.packedGroup 6 0x80c3aa85890cca213443f84070a2210da4b2d5cf0c4208442b787450e7e3e4c1e481fb04164bac5348be716c64a5c01b82210f722594ab083af0e564bbc5ee851117c2062c9529223247125965349297015a1d745ef80dd12ca181428f91f3296e216c910818707d21daa7c9d2eb1f262f9a975c2bb1d5e0ae4abd839b1dde0cd47614f93a5d655ac1b793e917d21d64575813d14d207fc7c99296a7d355ac575836f070e2f6c0af8aeb027a29a407d8bdd075e55840ff929723e603f49f452eb875a55ec5f383ad25d655ee2a9855105763abc15c82a71dde007c19a83291d854bae1dc95610eaa4bac09c8aeb14d255ce1b79438a5d70ee4ab0875515d6573c31083ad07862f743768a6904062f7cb23957b0cda21fc28885152c92066c5f24f9381fa4dea706c30f0e7e38341e48f9303f6082c975825b28214bae42280ab0aa24bacab98be715f62dc415d82ad027a593c78c9611185555ce42280ab0aa255acab982bb055a0c1451d813d2c9e584c78c5573aad602ac575813d2c9e558433f95e32ca14bae4229657108a02acab59655252f1d1439f8a6915d604f4b2792ea9c1b0c3cae788452ae6097c123825d2c2e087c7068b85252e56bc587561784ba091c12f884506063834b0b956a9c1b0f0c2a781c12c9a4a5c706564d8e8a1d3439f87492ba24a2ab0bd2972b6e56be09e8de4aae72114b2685892b5e2f9c15d82ad2c2e2dc4ae7929715f604f47c0d5731f01585e332855107720eb46158d9318163c64376961706660e4c614880d0ea6592e450870cab5f593433288450aa2592c15d82ad060a5964ab5965d075e1a146c995af02923c62b2ec30514f6597451d565f8a3e47cc95b93fcacbb55ac055965b827a07f4b27565987720eb453d8d9314de1d5478c86ed06661c348ce8392ac975934ae7836f2c9656dcb28ca692ad607fc055813d2ca20ebc5ee818b03621e9c3cd95a10305594653481ff2ca1592e33283b9075a07040e8956117ba1bb43aa862117be592c534564d908a1544b269657acaa2f9ab26c8450aa25934b2ac2bb055a594eb29833f066641ccaf090fcaca73e1478c83351b260e6c79e564dac9a55ac05587450e7e29a4b2990892b6e04f4b2a92ebaac20ebc3958bdd0a22062c97556558cda3dc2b29d56b14d207fc1b780ab070e2f6cadb815f027a03ec5ee83af2ca35584b27c51f23e6488c0dd564d8aa20eb40e68d932c9a0aec1568f19067e41cab26c1cd03a207041d683b92b9e18845348bdf2ac22f743aa86ed2c8e4224336964bab6e592610187450c0a213443f84070a2a14345f246c18c561b02b23c553070e0c9486f56438eb64deaaf9c13d2be155aeaf983032ad557ce529830516c5573e53595cf17ce2a2c17d8c3aaa9b1d5c20655398a9e0d2c2a8854f0c463fc61f980ed05d90d2eb0c80692a990c3e39f830f1fe20d2caf983c903ce590c74582791a2715442a7874900ba0b9ca9c8d1304855916b1d83052c29590e39f958d242959062988436ac7f13b4275848f09bd06760ce8690abe70d2c7f895f2a4533efc19b8ef89f2701041e4958d245220f2127c269049e3e4a1a5c30f0696588ab1ecca905ee2b32b1dd63b07020dd4520563b954a0dcc527563994f20c146145637870230a21a5cff1061e0a041a55635ac6e0bdc5678acd2c6a298ab1bcca919562e5cb1ac3810cda04f47a6562594ae04f451f5615ac2a0e041ba8b2eac2b33241b98b5cab5f0c141818a70ab5b3ffc19e8efe9147300c1b98afa86971cfc1e4958d0aa2571c53596151f9e37e47fd960d2b5e4714ad68f8f11460ffc1cd8c0300920d2c7e053c1a23218ac88b4e9b80ca0902745ce8b1d35499e1e1874d24ce020472b92989fe34f047f883c32b2315442a792892b2204529cdc05723253fc6b12939b278201fc13a830f021e04341c58ff10aa234f4b065633866e3bca7f8c5550e9a395caae81f9013e3f0e8d184eb1fed3bf67f88efd066e3f0ab18ccab05ee2b3aaedc09d2bb54f069cd93c1061d58be6c9962b875a022a9e0c551278148568ee80412bb647743a68041107a4852aabc05b09bd3fbe7f790c307f2555c15e8e90ac0f08149fb4fef9d260af47f752978082499c94b4a6bac0e0c1417c830314d55896187939b2c4a15442a796290c460f0c07381151a7a58ac02085530e9a1d24043838d00324a64b008dfeac5b245c1c6562b8786039c08a8041010e017c22384210b161b547d15629a5120104ae4c0e507865722b13c0e5021e0104ae4d4ef2b915896044939aa7835834ad79623013e0eb49e056239ffa0af474a56218a561caab0fc3fd1d25587631180e72419586e0d283a8a7374e6c1e19592ac3301a411f55d180ca57429cdd39b061d585e3418afb028a30627d1d00705623e8a8e6d0050c56401a7d3c69b239a4e0274dcfa7055e3a6ab09ca7b2c230ebc6c955af9ffa583415e8d931d29552e07495aea7370f0c2a8854f0e9a584c1c2827b2c22188c121800d002e01940308069273607e4aa595db1d170af41588e8a9c03536c70056159ffa583415e82e71a7a3a52b09c3c32b8e581c2a78df91ff658341fe953d23ca3fa2b06d60d1ff95846310827b045e0b9c96e960faa9658361588fa08fff19c40a28f7c86330c640a287fea7f319b49fc8544ab7f19b49f94e5f840a397a68bc66d1a2d))) (q (ReplayFast.packedGroup 6 0x188c16a82450ade3574aa78e7104f20dbc3ea94ad0f721ef43dd88710f8a21d43b68eeb0ade2a2ca9686050e922c3c11383f907ca4e6c8128c6720561624a50903109be1244a2f8c60844f03748148227087d1f563ea82789ce3153caa785510c460b54122856f04ea39c4a56901f8f7a1fd41854e718e7e1d247698ee11d8a0fe476685890db63b9435e8c709abb0b540c18245061e15bc140827b05ce1f54a5680fd0f72385443894f28b6f013c54585510a9e188c16a82450b6d089e11388390f364e022dbc56f0a9e45f4771957f1abe553c3dc87bb22a21f143b6859107f24e6c2db9139205e16246ae9586809f4a5c0274dd1a25e37448a2488d894e2252027c2450ade22340278e71006e52b43dc87c110e21f143c1862b23ba15447758621054a419c04894f305fe02da775c5510a9e188caa782d5229e53cc83382e7036640b2738c62b1dc1013e8be888d048a154c7718d5f0f721f043e288230b5e39c42c480450106013c00c805d04f20e141c58327151a0bfc8c99039066a407a738c56f0a9e44e4b09805f07ea45cc04184c9008645aca5795f09ba34e6c813488d848a15bc13d888d0c5a18ac6e887b90f7a21c43fa8ee12c020b54173830929e603f470b488d84f6088c140838b070a41147388eeb01fa28f453f8a8d0eb22232822c281071615bca9a95849d073bbc19a833f1d8641147415617808a353a114cea104523b5aa5dd4bb0f71476e00c808284530fa41f382289da33bac8ed8ed0ac2744e48be83f922a1374611094ad00623742a9ac2451dc65194abf8e3a8003060c187855100020aec15692ed242a5192000d2152a6a02ac122856f161e2a2c1018075000230ec06d82810fab2c3c03a820306de0e14625815f0faa0602000ca8b0156181416a86210616316c3f887f90fe6037443887c510f21eec08182210f0e000441b843f087a0f9c42b822923d2383e70c82e71c1d584618b8a80abc7310c62383e51b2d54d6a9a862b0c5a0aecaf19601850209ec73383850716088caeb95c12b06223451e55e3aa6a18ac15d856f2a4956be1e4820b0775549631082d5048a09ec73382e7045e00c483392dd04421ee443888572a4a457aabdc2e720d14566738914507f64562a9ac5510a9e55ec311854f050209ec1c29535048555ee310827b045e4b74a6ece6922fa0ff48a85465a0d20b9c13d51a5840e15148d2810283671664a6e4183830606cca32556186663a12a9ec36f070e312c587815f289e4d24a6dc7970e5e533e4008356a8cb0834ac854439ef20ccc87853e9826258029d3c7f30f76088271dc0371c1a523a05cc03701723836a3282209bcf379c1998e3a8367060c18781b3055a0aec7064965817e07044b24e0d8aa23834976cd3d20d1335e0c68cd726cd38f682f83fd20e137a6a6d8de9066638f2764cec91bc906ce2a7830f030606cc106824704be4bb4ac9931920594e86b05850ca5db060c706c73f01925634ae48e05841a564a4b2c20d0e7e5634072964d284506e60dc81d503751b0633687550f4e1eac44988ab24b61c4c39986c08367060c0558be7019a2d8c1008965075e2f740c581b317d238146b2922110b6227a702c7450e7e144428e92ec83670ebc5ee818b0eba19fc5758d81027a14440d9496581562d8c5f5820115d61ba609e964e8bc700ec1104183861e38342f1824703060aec75782b92a7a3a820c1c1830bc60974123825b2b9e18842a9873f0e922a2c62d80dd0dd20f240f3820b161e2e1409e926712ca31cc62583af06d2533c7a146e98306178c12e824704b61ba45c28a8b2b9e188462d80dd1c094bc621f83e309b93816587813d12ca312c1c3964318e125960ff83bf02be05e43cb879d0f3620043bc878d10ba0d5c081872f035a150a374d5cf04ba091c12f825b075a0ee46398b0f18ae1bb454582030dd21d5c3328ce518c21a0c4b28c708dd32a2c10187570dd2381463846e998ae082c2a9854f0e9a0e1cb238c4b064a1ba20c1c5e304ba096c18181832ad61d74adb88a3827a4dea0c1c5e306060c1c12f825b075a0ee454095610dda56dc45181829d930ccc71c48a38cca1d541028ce5150a1a0c4b290888307178c181830704ba091c12f825b114656da0bfc18303ae05fa451c3b92ac21d5439f820b07920eb4ae7820511464224702c66d12cb510c2a248a39502082c2a9854f0e9a0e1cb238a7f208a1ba60df93a1062e593470245e3ab9e1cfc4b285e30dd22f9c15d8eaf057254f472b92f107923b248e288a2a5e31624174874d078607e40ad836f0c422dc453b874515f604f407d8e851816054c250829d0966142c2e684368dd31ba494bc2bb05723b8a8edc3f91dad1ba62f1956b12ca1994ae786210ade18145348bdf03fe1d7494b8aeb0d0619fc09e8be12ac2593c672943f109a00dc05686e9081e476c110529797d2162494b83af0d0a2f745f092eb83164a960a4927ca52f29a406e86652ac21a2c8f9943f10b22f9441b852525e13a0e741862b1d09499e0ff851f23e6593c42e885b01fa1e6c91093a69f27076c0da45e392ca1624ae785530aa20eb42f18be705763abc15c82a724ba007c1948ec306663a140e784368bc71cfc10583c9075a162431085511f260aec75782b921863b44153800f07fe499c2f14f9397be0ee4ab083ad17ba1bb4534860515d6) (q (ReplayFast.packedGroup 6 0xbdc5cb47d58e7e1d245458c71040a01d43ad81330faa39c42a28c4b0792216c90981e70416222c0418369170a0044ad18c730a3e19b43894dcd9c0a089c00085870a9e573c044862129422f9c53b95ff1c9a060c03a800d002e03b4a9c834b0572508c0458dcc9c0b0004702961c9f87062c9764f9d98e2312c5c2815f29da07f4b284e058bfa1cfcac68385041a155c2aa85530aa21d14702862101ce56ccac99591208a34f406083bb033a0ea2702c5510a9e188c39f958d1f863812760c21f1cb63b047ce83f9055e3a42b0ec0010aa2153cb13961cab0b010408a4ec1843e3b041578fa48c6316bc3184227ab0a089cae78621011200042c3854f1c9a060ca5083e32a720d2c1f982e9001a005ca11956b011607f4b2a82b917be29a43ae85451c56365ab2acdcd1dc20ffc766565381ca1cfcac687450e9a5724457800f2685594609e817cab0b000411385510a9e5614b0ec62301ce0834b0e5627841a3814b139590ac3b564cac88041084a021caccc05f088d3f2619b833f1f91561639f958d041a089c814ce052b920104ac842278002161c2c2854f044e01acacc92152b0a5874b2395830c42553cb28836f2b0e0c148148aa4aca3560c310873f04f20f24173820b23c65924a9682b91dc159261028a8d189a31745c3875d0a8a0efc0af80dd10ba50b43cd817aac8f1cfc3a4838b0db5587639f8749070a09e436d822d2b07560cb00c2f9060a2a6aae0d5c12bdb0be41828a90ab331cfcac694272b0a08341c2822704ea0dbc035902f05f240a471e4fc384ea01fc2c28fc29c7b1d3463f80e51cae38f27e1c0e50e9a083439f8e5703f2154cac683852b66509c2ab85552b224e6caa590df1f85561600085d52b0940e66fe83351c71089e0008281071638142ea836f070a09ecac282050b0e1814ac382f9060a089c54d8621045e40e496e952cab0f2a346268075205156163029534978704f45e14199a7ea4d243cb872f03314bde97b843ea3c7478c7fd557f84122462abdd419072555860a987feaa6b08148a8552da3c60ab482dd05b07f2415aa92d1a72275478e8f18fdea25b058489654a1a94209ac12f8df8a9e7057ca6552e384024b8aa57c50d0a0e067c3be54a19ff6097473354658eb63d82a2fc15f25db04f470752df87ca396a896c3e51fbb1a642634f61840a503277ec75d0a893b5e3ae853c9d4f3e0c7814e838eba103272dcf611df9383e0fe92df02f9374678d82ad1e0d16ee96e8e4c8adf077c21f430fa25a396a114c3ff07fa3f720c1cdf91fbe0ffc7fd40018aae0004106874d25da039439f8e0f0306563413a8e5703f2153c310954f05aa374418785bb05720ab415d80f5048a3a0c5a183110fe21fdc3e288230ade08a2741c73f2b1a0e142a786212a9e154c7538ed10b123a0a753c73f2b1a09d4a13945e9c1f155c18781830b765284707827a9d43395c0fc4e0f85760ab4abd4dd18aae0c3c2dd82b9055a0aec00080f5030609142a78e0f1d4e4bb416a862106221fc43fb87c51046519413a954f0ade3a840d98ed68adf083413a955d0a9e1884aa7942701ca0b5412285510ade4e6c6c983af295e16243458dd108ee537601f83dca95f1544b2952ed8aae0c3c2dd82ad0576000410695910aa24bb2a50c557061e16ec15682bb000215448348d3d023152068df8172a8bf01fc2ab85552a96468c2759172a737011cacc52d5819205a2707cea70aae060c1c58e0ea29f0ccc1a84e0f9d4e0dbc2ab830f0b7600040c1874d041a453c0728e0f04f6395c0358e3d83f2056c8134e0f8c420ab415d822304ea08bc1738e0f25ba38f28a7cea70aae060c18780010b760e141b782f9057618148a7827b00d608143ae934922a2057c63f51518b5e40e28a7c20d04ea564a897c69b06f61b1a81cc75d2ab615123f9c6e702f916ee2ab8001030616ec03587f3161e40e4753504584120334ac8503986de509c1c295ec9dd71cfcac6482b826207e23f9c55703063a9c1c58557000216ec753820d03060e141b7806b01ea0914187856f1dd60b5418487f30bc21eec5888b0304421d742d7869b007e20aa775c5bb0aae060c753827506de01ac18785e116022c442d78eea8bc31784817cc4d2053057c813c75d269117863ac85af0bc13bae2ab80010aa2564469e95308bc308142a2937b10ba224c2f04ea78aae1cfcac680008b773a9c2dd85571ce2060a761c4ed08ba13aa753c5570502060a2ddc5570002060c18785bb0231372e24a84de9abb130c27545e1867e1b222ddc5510a9e587413d856f0c4208bc96e94dd0c565492113c5510a9e09ec14082e7054a0e14a40404f8eb606048e586c280030c3c0c180010aa2089c310804f05763abc15c82a3054a0eb41cd800f003e3b0c0a89560809f013c54586210e7e39c41e4820b170a2c3c0f38d5d040609142b7854f0e92372c13c805d0486020c1b4801100560114110858b0f7a1994a838875075e31cc28f887f0b7617826e5c6211b9539c6587836f070a0e2c625926318e1372e2a88c3b23ba0a946e5827900ba020c021911906723dba6e5c27520d20b5c8174d5d809e2a2c587820300ea1f5613d828104460dbc1c2838b189631c4a03815f25a9089e1878001252e089a3b6c17106d516de6e58ea707fa3ab2113c30f030600042db804f1516316c06e85510a9e) (ReplayFast.packedGroup 6 0x5b7e336875b2dbd5bb63ad869b0d8622644478861103220042a281d903ae10fc0d983569a5f21743388d2eadd70c5cabd56e98d36540c18b9571111e075cb73c8012995550634d9540adcb5b9418082f515355b965fc82f714f15b8e338866d18395b863389578ab631d6cad856dfadb614f2ac8d59116c55b76b0583a8adb7217442d889311161b0c399925aadb32a1417d8be0a4ff49fc5f551f1a3e214fab6bcb0907720ebc56a8b050292062cb43c2010a3a5a1ab6ac44f0a1d5b4e05182a4ad9713b4b6556d1828a05fab67d52d23c60ab483356cd9f4655bc7b456cb9f4634f474b56c9a2e244cc1fc914aad4f5a9cb63c13d170e5b169318b78998f34049318cc6ad872f5c9318baaad83143c0f684dead7f05145b656a7840a5a0c29f81db02be216cb598b78a0db0aecb534fa3a0da3e8a8fac15f289d32466488bfb1902328403c815f265e47d49fa56b5840a057cb5a56bd995a5aee9318c80ad730814b5bc15f2d055ad609e9682ad6748846b556b181be4bde0b392f69a5f1a6c69756ab9fbe0ab415c96ab20ad5abe375818d2d5b1c3c0dac7ad03695aae69e8eccad5319b433a8c98ad4f41a41568ffcad4b1bb41c9539fa73e51226d4c11701c636a26e6c66d1b994bde1f286a325ed54de275953709d941b615682bb20d95a8e15280a302215a866fd825f1cd95a7e0af96778eae4d22886d117221a0fe488054e38922137a757ceaf29c50006b3b8641000102f610080bcad3b16d4202553788ba5322a71cffb048e40b294fd319253d3abe12f95369d173abc745466b840a538c335873319c95a6e3ad9438ad330a1418b9050ad2f526c361569587360a8ab49c6ed13f15a461c0875b2cb1255e10180b3027a255ab47c51d03715a363ad8544aa835144aa0568590025a12b45c75710ed5a266318c590a3a062cb43d2790a7d5a16406835105ae0e4ab41d29d0a7d5a0683383ff20ad59fe0b8836cacfb19d47b8567b8dda01d41018757269250ac0ed885910be20343c68397055e040ab3cc13d23e6147c42e885b0f3648840bd81db1ad559de2fa8000ace72fec17b8a7aacdf2fac5ee8bdb17c61bb43ab87dcacd741ac16b9030ac974e7ca74561d947a0bec58055d997d22a3417d8c3cab23295417d8b76a82b45fc12f8ffea4ff2a3c17d8c3ea08b1d6c33694149f931a6cb25422796420bd457d4001844e3f24000858524fe0834b0e964716ba1d6c2fe87452b224114055842d084a2b94a0495d8ac3b587493f55d9a7422d5a93fc2271f922c3c00085850e8a2934b02830115f6591cb2a8b5d2c2a2cbc34d8a4d040e17f43ad85d516be19b4a7193f7282a2d345ab8ae50a6252aca5a844f24fe2d4aad9d5d906060be457650299f06396c1fe8de89f931cfcb37820d205256341c2966b05f200042c29647044e154cb398b2301ca56cc7e45673a0521cfcb37958d070a0dbcb3582f9044e00042ea86052ce659d63188b14ace759bc07285532cde083439f90292b1a0e14ad980010b0a3f22b37d66b060a0be400085852052591c1138a4f147e5954b37566b8002161481496470e7e089c2ea8605162259acac6836f070a18c4581566ba052089c00085852c8e2c443ac8a3d05fe2c04b2a8b030d3659aab38c167098959be520869b0baa59bc3ac86050cda59a451c83ad2c96290ab37c5fd14a159ae2ea966b0bfa2c4ab35c6050cda505456a83ad2c962c12a0ac51f282a47ca814c2272cd659bc18182f90e7e0834ac6902915d959be39f966b041a563411390292bb159b6aa59342acd7089cadbd5b706060c1451d56698cda597aaffd5ff16e1599e6158301159d599609e814517813a1e78382b91d0d55be09e956eacc7312c0998c70acbb01cc099411d8772082c08e4cb18eb6081493185451962332cb2e885aacc31d6c9319659174d592e37694512c955976445866d0dda1c32b2cc2050a8a216c910813d2a264dec0ed80fd036153c61df94f0a4f749ec2a15657ac7a31c2b2ac385045a09e2b1cc73f0e9258d61c386daac4f3ea41578e9cabff2e141808a62abfb42241819638abef1d6c6144ea784d6097475355e98316383aaeacf01055a3c5aac9d263174154e69318c449f930834ac8939b29d93e0e7c18ea79d4e3f2480854eda1be3ffc77f83371f8947c69118d649c0331a43ae95509bd337a47004f9ba3ca0bdc63e8f9b190d47965518aad1f37057cafb4e058cda1d4c3cc879f111622646e6c70d0e661b0a68bcc2906022b32689c34b23c91f5610f95e8844f381411380010b0a17542a9873f1b9a591c3ea8f9b1a2e0a0413c83c9242a079c68996451d49345e6e6836f1f36154c00085d5044e38142c296470faa161c1e191f10772047468b95d52bf9345eb2383c3077204743108d172a720f0c2ab85550e9a09d48ee92151cae4a649ed4d1789da345c8ba51f19b9a0dbc7cd8553000217541138e050b0a591c3ea94ed2c7a39c4102875b027a50e4551815f02fa1e6c2fe885d23e22b3aa76ce050c420f0c6e68f9b000216142c394ed2a7309ec11785baa9db18842a9854f0e9a09d4aa78e572532020c0088043064e4bb686f91e29f37154c00085d5044e38146e685852c8e1f5439f8749070a484c14082790792020c11681e70416004402183692b4658d2752cf9b1d1e0ab47524f9b85720abc7cd4e7194c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1de43c687f702f6025c0818783027e050c05d49658c2e31844d289a924aa13b45878617151631c4103875b0a8a217444987492dee319cacd8964adef2a2cb7b966380ea598a7bccf7b0c563de2b82c46329555c0e310874924aa4bec34857018c0a0eb41dc8b0528a22c4a94ec893253a19949f956fd828a19c4b4b56f7845a05c48eb866106d911a63a2860503ba06140c6843d161a101c234850eac931384b2456f18eba56ae0af820506e656aab26c22d2c9a05c4aa7836d274a5322b47c22d07121db2b29c4630cc55936116827aac93117c0b7c4db09ae05bc1f955e387b20f5426b53a5843a0f64330856c8bc316a4b2a861b0c3e188400086050bc2509ca12838b03ce4e94af18b071606542451e80dd2c924bdc58556498e7e1d2426f86590db5578ea1281fb284e1d742a2885d10b2212c41b96492bc62a0c53f932f150d578e9f8875d26960dccaf15649a84a07ec3ae854510ba1e6c1c5820b03ce509c3a484dd09c21f1e0a9956f1e861f1c0bd807522ab0dcc53f47c783b6057c5bc96871889178639f85a90c3e18842f083ef09d61f1c5838b11161616bc8aa47c789d659549f887c72b1a0f241059171229616bc1fe96488f8f1d741b7934b204e561c035921c8bc3187c000875d0b52595439f82450c36188416a87450c0a1d24b06836f0bc22c1c5888b030b5e1a6ca8195711132223c0ec81d7040e2064400843f06ae0fa41f387c6ac1b0f24a7281e7274a137c26e83d909da117c2b645e1840a1d742a2885d112659541b785e12b0e5a84b06815f204e544c03591ff019a5b1ab06c98f189a15b42d792fb0d8a1994338866d188a313c22f83af2bdf0c8c3315587951a498c53f45e186de03d403a95870bc216bc7fd55bb8e8a18145838b03147a2c2c1df81670d36081c06e8545109a217442c8407109621a43bc84c509f6061422795a98a1e2c329d2d54f07e608bc13b4f619ec24e94099550991fa23fc2b6499b935a26c42b64997932a265c2b649999332266c2b654d98d321d74ab886c703b2226440c92e09d4f3a9c6f454298cb61b6a9bcc041010d4a7635181670e8a1d2442588052e093fb619b8fc69de3081409f929d24e5356e0af8205285125960b08d5b27e6120ca8948279fda0fec7f145a98c3e1cfca84820d1a2656341b796a10c2e18842d4838712ca209c5878c5b17ce5c24625820502be0604af793490f2e138439788492b52319a413c0010c421cfc3a48ef10b664de447f8b071606495433d86d909c22c2c1f286a302ce3fb412e8826a6f301e4af784e127e2409a778c6210e7e1d245758bdf2c1a2f6c102867b1dfa1b6442e84e110964cbc5f14965aa12185c4b28b0f18c25c24b4749658e7e5424ac685a9070e3bc49bc94d916122594af754d980f257ba9bcd5090e7e56342d483871de216cc00096a10c421d143a687490daa13949bc88ff1612495497d896529b237f4739833f2b752596a84861f00d65c048ff814912ca2b529bcc4e51de216cc03c9378a9b3594c45794d92aba0e6c7c155bb81ca08348ff939b1bc94de630f873f041a344cac6836f0e921d74813937b02b604e426f92011f053bc65758bdb0eba057cb7e45a98c3e1cfca84820d1a265a84ac6861700020e349bc95dd09d616a463897092b3a3bc22d4c0012a125a8430f873f041a344cac6838d26f25774275836f2b765c0c27585a8abbb53241ec845f24a94de6000873f2a1256341b7861f041a344c1c695bb0c2e57749bc8c60abbb187c39f9509041a344cac6838d09da00041b7964d2b77185c5f38aeb2c1a2fa42d7875d040a55c434c8be323be5324ad2c45f09d9542630b95092b42022430f86211cce398cad2959d211213841f78e59294256eaacec5af2b39569630b95092b4202247318e672bba13b4ad285b304d25bdc72155a58c2e0004ad08e672de2186c5f3862b1cd2180c33c95a52c72057c5ed570b84ba4012b84c61717ce2c3c30f806b2e0247fc09e896517095c0e58885b122e15a8610d82192ab957be3a2874d0e7e5a844578e01ae0657ba2d4c5a90e7e56341b7875d040a5c2470085450b6221748028893067e1b12b84c75d0e7e56341b7937aae0f55bc584814915a95a3e30b81450e7e56341b7861f02fe1e64944922101562594b478b84a6f3185c58781450e7e56341b78c712e0219ac3ad93792de95c0e12f9702adfb081439f958d06de187cb7e5701841a0394b805705898a4ec422783150cc55bf69a4951300d655bc4b291fea85350a42a2564d8e7e56341c696fd06de593458881450eba4dec2d4c25d0b51593639f820d2b1a187c2d89005048e40ccb26835921e20ccc7bc81bf02a55bf61b78c630b625bf480283592e07091c819570180d6097413591ff27363c0ab7fc6590d193b5e3ac85b10ce21b1444c88611dfa3b5c93982050a362b541dc8b12adfb2c2463182050eb616c42a2885d11261b1433295791f065bee1dc81528d93462c12f90088d8b1b2439786c4adf31c9c3455429a69221741289428adef08141b78387189605140af96832cee1474b7acc732de70ee45c256f18c2e186c30f80012c1a235418389a51352495246ac8d511a615b2b06c96312ce4952ad2c75d040a1cfc3a486db06de5692a84d5b7161d42268448c7084cf54241339410abbb5774630506da0da5832b77c5f50c81) (q (ReplayFast.packedGroup 6 0x1cfc0a1820d281a56341b780971172156c31285610c461d146d1867d2a721d64b47964cad9b04f495ec31702fa4af4a65568f81ce04cc0358116ac9b2de409e8f930a22145c62484630822141aa9cc143012e1cfc93c964d2b35368e3ac958d06de368ca9c96c4a81b025c0a1873f2b1a50341b796cca81b1d64ac6836f24f2566cab082052bad22e639f81432b1a0dbca0680970e8a1814b4788b907720eb4b848c3d189a31d462c875d040a057cb86c6ed062e1f74b428c6910b252d4a178c6cae131d6439f8143075a0ee4ac6836f0e8a3106102854524c621746278c41112619b4a5a8d61188d31066278c41189219b4376851510fd22e6a0688b92de32e1cb788c4cadef30bc17e8bda91735a3ca0688b8aafb011c0a84c538b8a180a45cc73f028656341b796c52d9a1cfc0a183af040a1d64ac6836f0c4a025c3a28749027a3e4c28885172afa1994a4e8c53031622e46248c4708ba142c28381ed18ab104490c859b09bd314e3ac813d1f26145c2888c4118aa314c45c845d030a142aabec73f028656341b78759027a3e4c28882050e8a1814abe872a917304cca2f806b11715b36b6287592d9a56ac62756cd840a1d64aeb568f8e7e050cac6836f281a1814b4783b9075a5b34b79cc6318ea3164b6dc67519cb1bb467256cd8eb25506102954118ca259462755418cda19ac622954118a15a3e39f81432b1a0dbcb478c63170e1d743e3568f8eb21cfc0a1958d06de5034102968f16fe25945bc568f8e7e050c3ac958d06de54e63e3953892cb057c4b2567dacfa31943e38b88acfb081433595d716fd598e10c821d06cd58b62e78d3caac749d4362540da81a050c04b873f041a49e4b16959b075a025c0a180cd0a62558c0f681f302da4d140438110aac71d143a6873f0e9203340cb832906da497c11f931900c2558ab16c0970e7e050c93c8ed70eb25634000836f281a1d240fe813d2c9a1994344949d075e57940b8962d07aa166cb0c836d043a0ca42b680190c324b72b26c0970e7e050c93c958d1dae0dbc09e81fd0eb2025c30295d72ac23e4c288957d1b01579661b82fd17c53e4e0fe854110ba216c3cd92211f2605f2aebc51f0cda5716b6d8540ab372d8c17e8b76aafb17548a8556197d60bf461f540d8286025c39f8da3a4f2368a659d435031632ca94ec5af0d8949e61c2958c9b471d74ac6836f0bc21f1c6d18ed7987a0bf45f44da38cd63b5c541cbeb07722d8a3e3c205027a3bc428e927303b649e22f0cc3505fa2f820a1c625012e1d24ae78da3284a0e2c0f385e12b820da40a1865b2c8d178604b86252b9e57146d194250eba082cad5929c8287025c39f86252b9e57140a187c702c2368ca1281fb07161d742a28859106e21743cd820b253a079c00087450e9a1d241b4836b043a497c2f08619027a05ecaeb8a7d1506037c9704143812e1cfc31295cf2b8a368c0a1838b284a082c94e81e70e92138436e84db2876128424c957d0a3e04f47bb5389a41e2a226d1c0972b0657146d185a92b81368e04b95830c4a573c1c285af2bca445a3e3cc3705fe2a1a2d4c37b24c506ee30e8da28287025c31295cf2b8a1d240a185a9284a0e2c0fd81e704161d7494e851d027e49cc42e885b0f3648846b581bb03161f1c0ed8ef102f603f454083732b82341618f83688f8f025c31295cf0b525094105929d028657143ae87c71a0a57049f883731de14a765bb82ff14a934163e380970e7e1894ae795c50b520e2ca12820b03ce00043a2874d0e920da41b5821d24be17842e785c509ca054cb6647c7812e1894ae795c50b521d741c59425041607ec2a2885d0f361f1c31280972b9e16a4a12873f0716082c0f380010e8a1d343a4921306d20dac10e925f0bc2186496e94c9026a568cabe81432b8a55bc0a9868f2cf9178646a856d05fe262a2d4c0972b06050c39f86252b9e57143a485a91a0a57041c285e10792139c0f3820b06d2196cab04d05ab8a08143ac929c8bc305c41c283690cc213b48eb45a9812e571410281432b061d642f085a927e23414ae045a9812e1cfc31295cf2b8a00043a483850792079c10585a906d1178604b958302861d6410285e12b824a760af8d0586f6259634d96fc8bc3025c39f86252b9e00043a48171070a0da41e4820b0b535794ac181430cd655f4ad181290d1a55bc3388f4c828730d417f8a84812f000416a85a9048a178404b80f5061a1fc43e294270c2e2c3c30b8c710eb626944d49255040a050c633965518960dec94e885d2d19050e102861718e21d6c310861b0c3e0b543a4964d18965034099837b0d363414ab840978c2e178400085a9012e2c3c30b8a8b040626944d492550c42316c30f860502862594633883b82c203741f2883b087e131c41b872f271125963a496488287185c5458203134a26a492a8c710eb65a3442e814318ce5954625837b2539050e310861718b62a2c06e8605040631c4b468859106e10fc1f189a52bba598a04bc6170bc22c3c0a185e10c2e188462d861f012e319c1f283ef2295050e2f08617161e139404bc0010b5217844b28617151631843a4968f1896178430b862118b616a412282d50c0a025c0a18c72a537147409f853f0fef4a6c0bd414382be081c0a283732d061474b79409780ea057c1df820701ba1d5c426854510ba216442f830b0f36) (ReplayFast.packedGroup 6 0xf0437686991a15503610e836d019a4ffe0f981149347268c3a2873f127624dc93b92a9077619f4981c5f92ae94aa63a28749063e50341b649a38c2618443ad82050e8a1cfcaeb813d1f26144428b92a927fe268c981927693470f641eb850713454ffe3ad8205133a17e4a4e93898cca3602975c17106da4e94a6483f32a9e018c08b52a9936a31bc81ad60b241d3d86234820d012e1cfc93c8001017e0344309929f0c224f34ac68f6107721a2c93384e72dc241bc8049035048e574a933c6130c221d240b8836d274a13b426d4f618eb60dbc9e7967c81a31cfcac6820d06de26944d48c391ec22e141dc8c53019a14c40688115032e50da7b0c73f2b1a0dbc1068c3918760f043ad82052bae04f46398f93075e144428b8c5718d6062c6b38c671c1f05840be8e0f0f2e02ac3bc80d70229359e3a2845d2992141c2cd8411243130e63ad8c610cd61f1cb7a49b5936626d42b646c989da1b2245cc17129921236ad284dc88d302fc04b80010e7e1d2424684692bb230f463889ad13622a3458880db0c2218543099277040e359c1e481e704162e1c45c8c4d16220dcc61c48b998ba0f049098369062a4e9418f8c59031622e463481612552521c39688150729359e5888097187a1d14302836f070a31340af8c3907720eb463a8c590eae1bb418b87dd2d0a31a442c94b51ace31b261ccb11189a057cb638b8701f631641d7926718e911a62468469187134be3ad8f6098731cfc1e481e703ca07ec3ad80bf00021d14302874918722c3c51e88fd11fe184430a861324ee2c1c42685451a5e101c42c8375101a2c0c1b48315274a0c7c2878b05240e2c32697c0bf161e185458380971602036c30986110e7e0f241058ad503ce07940fd875b00021d143028749109a15149c4840710b22c4c1d78b0503164bac581836913f24e9437795a898731cfc1e4820b03ca1d6c05f8001070234bc308861327fe295446a813d18723e4a9ffc0bf0e7e0f240fd81e5041634bc30986150c220e040f3875b00021d14302874927124ffca9c83af16fa2dec426968d24c6101c42c8b79101a0da418a93a5240e143c5c153ffacb22e229c4c75b0e8a1814382814316fa2134b6f84070a224e849ff4d2f87021d6c5459659170930e62888517271111a62468469075a0ee41b7875b012e1d143028c391ab62c4c58283850dda2c0c3ee869b161653c4a5a8b0c98730eb41dc836f0eb61d146978c39070a310261cc66d040a025c00095cf0c22184c61c8a8111aa1bb4298887f0a2a2a240cd920e9873025cae780012a56558493b866d040a5a34b6f885d0a2a224c6b08c3905f62f949c58be2987330e49c58c3688d31234a258468aac3262c17d8966aa5754ac4c45543804649da234c75b017e025c00087450e7e2c3c51e8b0111fa23fc56a8d5b0c2a081c06d9277070a2c1cadd845f08d221648f98543162614449814469878218143a48837267211a41f1877902b6137aa25c36f012e512cac883852d89512e102836f0eb61234aeb8d2f28960e14ac39539827a50e2a25c13d06de025c00087450e7e573c30886131f261444b2c88d5260719f4978c5f90e5534be1b7809724fe0e149318c4e891b12341dc83ad1a5e5bcc5884d2f8e7e123410583c9075a0ee404b86051a5e28f45848b13160a081c28d86ed0ce221fa697c75b06de55041c291b70cd649fa246c73f1a5e0f240fd848d151a2c446318b870a3a04fc29f968910b60ebc9108c7503723b5e07e9678908f1484b56448d8e7e34bc1e481e50eb602fc3a286051dae2c3c51e8b0915aa18540a4851d0ce249cc93e8b0710ba06344268847161a101cb6a848c9daf054cab7838109da3d1a697ced7070a0dbc6978a8d1622318c5c38c4d040e04f428e96b69a5f3b5c1c2836f0eb634bc56a8b7f16f248e610289649a5f1d6c1b7923916122c0c6979272a4730dbc0a1875b017e4bc49e78c612472312a978cc4f18ca48e60af8ef0a36f5b6461a4ed7812e5764ae7959106de050c9e7927e9ab7587457541438ea6356a05fd1b7012e050c05f873f2b1a48e41b787450c0a3b5c1dc83ad25e249e45818b1116262c143ae869b0dda53c43ee8b0d296a2c2a76bc097028602fc39f958d24720dbc978927916062c0456a8b110eba080476b8b13075e2c140c5854525d70c5c42e8859100a2034a2582d7072146de04b8143017e1cfcac6923906de18148db83b9075a4bc493c8b0316122c4c5888b050eba0efc34d86710dda550a8dbc097028602fc39f958d247246dc1d78b0915aa2c449758b04a5e3025c05f95b2a473509cad951b786de2b545898b111daf1d746adc2012bad22e61f994c88bc3062c91c40bf812e22e40a19427041a54e405f93031dad02fe04b88b90286509c39f958d06de0e1cb7b815f0eba54e41dc95612a2e17841d682052b36083430285452692216403588371ab6138405f4d5b8eba5bdcaf28d5b2cdd02fe30287492bc602fc06b81f325e102fe3a68111018e070405f91b6aa2f08140a2851b2a2d566e4c482fd12c554e645c80970286509c3ae873f2b1a0dbc1c396f702be566c09e9514a81b07b41d44ed797be0bf46194da384124c0a45cc0971172156c31285610c46050c10693031b461cfc0a180971dae49e4b784da38286025c45c855b0c4a1584311820d1b464c0e07393029b47))) (q (ReplayFast.packedGroup 6 0x76c03581b1156702ac8ff4a838bba3732516caa306f604f46348aa302be19b456783b9075e298c8f2813d28ed26a60af869b2bf505b60af82050eba56ac2a2951314ca216c0a283b9075a222c55e8ad1155e17749ec944902da2b224ccca51077228e24cbcc1106022aca4c5d68d0d3254724bfc617012e000439f965512fe49544cb898b13320c144ef837b1245266646e837b1191262e04b86171315265e517830511dd262e4c589df24c6248a4c5c30511ba498c464497f8436086417681e913160f241b7897e931728b418288ec92ff25fc4ee9263123d25fe18288db24c6231a4b3c8d1060a25fa46ac21b043208749db4199aad657fa068d5fd1a2d02feb338303060a29ea05ac2050eae146c2a0885b111621743fe81450cea53a415d8346812f034405a80bf012e00040cc461d8e92484c8f0817108af4b749d284de8333184c30a86110e7e18143a49427284a0e2cb2381fb0dc2066433d84e12a1223544cb883b0c3906661c5873f0e921b84a7294250416079c0f29647284e139422b81991331115e3a486790cb20eec26f924d2a760fca0ccd50911aa15b4a95893a82bb196c347856d004e568a05fc0bf016a184c30a861101a2025c000873f0c0a1d244c5815d1602542458396492b1a0e1c58596b11605057639f958d06de03441c380b501a2025c0008967033226a44b3819902be184c30a874902ba01e433d96492cee11a464841998c2618543a48c4308ae01e4b2493f10332311a4b3c6130c2a18143a4896312ce2f6c9818be32c9249da4c5c0bf016a185406880970e8a1cfc302898b16022bac5838b0901be5b5cac6838716260dbc58187570a3619d4112853d10ba216442d88050fca222c171870f05061ccc37686eb06a62c1458683152db9262e05f873f2b1a025c05a8613131608f41b78c331d5e08145ed814502be5a0c61c851d150530ce5f08c35188a26a6112807902be4d24a6d93f493170e1c0684849862e2c1230ec99f133a49da0aec98b131249da05fc0b518ba025c6ad86130c2a03443028749017e4bac0af815d236e592461b93030d46513c1bb8797100221241ab932f044a30ca0aec09725d6057c102873f2b42057494d836f254256420aec2052b4259dc94d927f0772564205fc097016a317430980d10e7e1d241c3942902b902d606880b5284e02d405f8b0f012e30ec068873f17ce56341c38c4b044a01e4a9e40b5817e3e7458789a9134a025c61d80d100021cfc3a495cf1516080c06d8075284a0e2c0f3820b170a316c30e86190ada19ec36e84e118ce058405a8c4b04060dcc09e967901f631cc72cc3af18ad02d661d83c124260dac1b4919718ae04f40c580b498b70e2c61d873f0c0a1d2462d8e5918965ac463384e10dc1396662d8a8b161e50940f3838b00ea1d143a6873f0e92484c1b592dd24be188c90c85c51cb248540418045086539667318e5909c257aa7cec0bf161e31847ce9540aa2f0f94a8b85449f3b025c05f8c3b01a21cfcac6942706de0e1c5f38c4b044a057c0a2820502fa1e5c3cd880110ba0d5c1a8872f062e49cc7ce5541817e318458780d1012e573c545942504162e14a95c51d027e080c03a853f2536216c0ed96b2aa2f38ac99c544b80360fca981cbd92d622f7a2f3c5e72a054bc62158e4ca5d730bc5ed82fb14fd45ae3a2873f0a224bc27cecb85075a315a7b0c55b0ac2188a685c99324ed317600086110c26235404b956118b930de5438be305f630da3d6c7ad24b531a60af869b2d2d31763098611012e000446a952b24ed31061ff86c482db1444b82415d86d20d9c0b6823e81a302fc00080d1161e23f447f8b1124ee05741dc83af15aa2c140c592a51612264e33e84698e8a1cfc981415d81a211a4589815d16222c0c34d875b0e7e56341b7866d02861b0c447970115a905760688b1311fe23f4588873f08d20834ac6836f02ba050c4da8ad482bb03445888b130e7e11a4ac6866d070a057457540d18e7e11a4ac6836f017e025c0688c3d18e20f0430a820518ba037c4c98c4d02be310463a83b9075e2e1c62c813d03161fca620c0d10e7e11a4ac6836f132631340af8c3918c61d5c1028097187a1d1430289a3170e0eb4b868c5898731d5ca8b4993812e034461e80bf18e2185462e80df040a0004309861107821cfc234820d2b1a0dbc3a4927913260ee41d78b8718b204f40c5929f25d61fe4634499381a21cfc234958d136226b4106836f18ea264c4d189b5170d268e3ab813d0a3e3e4a4c9c0d118ea1cfc234927917d2318c34586750d91263e0f981168ff305843f947c782e2117c1b696192991057634586c881a311a4068815c88af263c4c6927682bb02fc39f958d13261d6c1b780f500021d141c6824506261fc43fc884110f21f1c931898f131a49dc0ae83b9075a31020aed26308ee1d6c10296c72d4e268c5bc95130a3e145c0b0815d27e2151c22b845f0bf245aa4d1d2632d4e2de428f8c4e8f8f1d6c30287c707720eb4aa047c7840a55bca89815f188a1f1c5bc499386de26a44d2820d1f3a26d461c40d18e7e11a4106958d06de02fc04b80010e9249e406886110c2a184c9e6929f1ec24bac4d1940d0e7e0eb41dc875b041a56341b789930ace26d6066853102320454a97819703a6010ca1b49938c26184430289b524ee19b44c58993133e) (q (ReplayFast.packedGroup 6 0xeea4dec9bd03fa06a404b80010e7e1d2461983850792598c0f383bb06d20e6c18f951b24ee008c06a8ea498671d6caeb89bf97f60c0454e49bd828632aa318c7d5023a18143188c330c2a26f43ad8964937b2a544de89bf193631e464683bf0d36057c0364c339956325c72f8c7c8c63047404b873f0c6230cc65283850792082c3358b9a994b2a0c18080b5153931de52b830116c930ce54a8b910602082c6198bf0988f2e5cae7820b18670e141e44631823a06a4619813f0d16054c08e80970ce218c46e893d31d0d30ce0fe8bf399361d6caeb4b55992e26663ad8c32932f557c36247d5932e04744cc809705f20c0c39f958d07720dbc1d78b5517f22e64644927903161f5463f4b55932e04744cc8b550e7e49e4ac6836f0772025c17c8bf31887498c5c54bf3827a07f439f9279075e56341b7809705f218149318c770316454415e8efd244606c25aac73f023a025c18182f91332265c1dc8b550eb256341b78625071a2d94102813d1f26144428b8bf51ace2fcc0b0951296ab1d64ac6836f165a49e43ac8b55171648e45c84b558eb230cc5a2d26318f12cb65f88c3316c9265e08e8999012e0be418187450e7e18144cb8bf92b1a49e463f815f06de32b461c8c99165a268c5cc4b2d8eaa0eb464486ed0fba327ca5a8ca527b246746a24b29a0e60ab48094b0d8b9e0a8a4cbc11d0e7e2664ac68b0d24f2025c1b782f92d76081439f958d06de1d644cb8096961b025c10282f9060618145fd85dd22a12596102866b12ca3202541cbf10cd62fea4ccd5830702025c18282f90c4a26641dc8a57040a573c39f87490b523bf4ae0885d070a1ff41e481e7075e0da45498315027a13ec15683409333025c17c8305153a1cfc302899906de310c1e4820b14ad266604b82f9060a2a741028759132f2a0c77e496782c21a641c096fc92af1a640b0949b0d8d247e7f782b91da122e60c587d5862e04f40af81fd02fa517c3cc82b90ff60d02378c6ed0ea61f72324c2bb05723a12318c1530d163c1c15d8f8488bf4bec22f95ee87cf118ca1e431182be0c441f38a5b14be532c338814510061fec1a243e786220c5c52d431183fa057c34d813d2dfa05f45548797062e5b9a0b6c525241d047608e8311012e185c5ae830315fa59540b68621168a1cfc106958d01ca187c000874d07ce553c03e8d431cae07e431884eb16aa05cc1f28125025a436c7ae83331fd518c6b2a873f2b1a187c6a1955d05062cc4b50892724aa185c5ae86210e924becb81954b053a2cf4191831709f62b9c1dc938b18a62d849ee8e970bba43e429884ec89f708040c58efd102e0e421f3d21d02d90c4639f816d041a56341b796a101ea047430b862105aa025c00087450c0a1d243ad83e712462d0c92a84fb048a59541888b2f0fe21a6c3e296ed0cca19b43388b5f169a0ebc59d94f116ae149c23192b90cc513ee30b861f15f60e3468985b5043e401427695dd09d50f9e000811d02da5a84106873f2b1a025c18183e706de18142d784fb0c620aec7fd44fb8c0a1cfcac6836f2caa13ec2d796a10c2e186c30f862116525364596921d1a865c0caa58eb921864544301820107722b6227dc5af0eb6241c34d86312ae21774100892f077223da1f3c36f0c3e18843a48af3071a344c47d92550b5e536445c8af682db047430b809702da2d741828a4e82db188430b811d0002186c30f80970e7e18143a4875b02da248c48f8a4d12422d0c48e92550602081c06e864915f61514426965510ba21644328b2f100a224c41b83bf0d364bdc21f886916a60f8c1f385c12c1a12341b7815b2a06532c36187af0b5a0c5c33684fb0de105b63ad8621023a000430d861f012e1cfc3028749060a56dcb2a85af148245c434d84eb2c1a0dbc31895710bba08044cc411d8faa185c0b6873f023a56341b789572caa33240af921d00d64d249fa96770e5e1e5c6818801075e0d5418b8cde92af1cfc3ea861702da0474106958d01ca000430d861f012e30a41c68d13043e255cae4800f008a010c0208fef0c061c941d79343054e0d6476049578faa05b490e811d8c42185c67380010c36187c04b873f0c0a1d2468b8acd2caa01d406e8cc925ee33e4b06836f023a255c5e9448d891a137a0b6c7d5132e1cfcb2a816d041a563490e836f0eba187c16a806b1a864d240af8e3c82db1f544cb96550eba025c1828621040a000430d861f0e8a1cfc3a48ab512ce2a942a2885d10964cbc561960d06de05b24cbc75d012e0c0c30b820500021cfc06889831302563492a836f0a8a311c42d83b924422c345b9497fab0a021a0b7c6590cfa13b40b747d58faa039439f820d2b1a25fc90e836f0e9a01ac13a93e51cae4c7a4bfc73f0faa5634b14921c8fab188430b809712fe1f54b2a82052d1a217c3c6964524c62a8c65a807501ba598408183b9075a0af465847d58c2e0814310968d10be1e344bf8097132e022404b87d514ee01d406e8cbd1bf125fe10280970c0a45442ea82bb2b8d259e04b83050606185c000897f12ce233c92a4c9185ce471262ed4052805316e15d82ad1e31311e102809706061d1461680b50bba4fdc60d8c2508c6582c292850a988717743ae91f32cbe217c35e955898673bc40ed8c32986f14a4b824a8390b6222c42e8893150530ce09f927c961b081409e951326f6) (ReplayFast.packedGroup 6 0x1a6c0af96fd178222e4668486b974e266465d47398eb6081439f958d06de083493c8b711816266409e818b18323e4c28885171846359c7078c1e8e0f1d6c1dc8a6303fa573c39f8749070204f47c985110a2e28b45638385079207940f383af02b240841b44347827a07f43619697113222440ed87ab0ff606c415c83468c631cfc1c286c92b5d0f9e1f3815d0faa047439f86310c2218543098739041a56341b78707161a0eec43588e112d625cc4da926313c925ce93189e692d723643389263197d238608e8b0d040a025c00087450cda23cc288851511b223844da85690d120864b3548e187b2009c2b394ab06561a244ed969913e9236604b868b09da41bc156900890d704743ea815d07ce18c430886150c261ce438383bb161a083404b82f500021cfc93c886b181e0a1446c868b183a5b8c7d48145057237440e68eb091b326144c389b490d71cfcac6836f0cd649e410682050e8a1d2433688f30a2214544358bf5136a0f64a55897690d71a2c604897512e6305c14292772716139c8374707823a1f5431886110c2a184c39c873f2b1a0dbc04b82f500021d1430283ad11b25b0c335875b040a0f0433688f311c21a6c0af89a918d21b0c02787df10d6223c035870691c325044a18ba111c215b2479c66d0eb65712470c5110a2a2e940d284630a15236639f83ad041a184c3089279126224cc4e847398eb6081404b82f700021d1439f86050e7256bc1b788d9070a238453388f111e62ac4553856d0d36057ca7896fd159630dc55f48e18eb6081417b83c1016a19b44b595c50eb608142888515138e1a6c4d4886b0dda2aa446f88e1137e2aaa4e3c8db11ba2a7c55089bfae0a15b24b5ca5b14b21bb434d896a91b3081417b82f52ce602d43368a53119e29c44688a6f0ada1bb461b887f11af145453a47398eb6081417b82f5078218141d688cb14ce294c4668a5d0ada0e0405a80df0d92297c52c869b02be26a442e886b0f42150437581850a22483c53046318eb6025c39f86050c621ce41d68b0d0002314c46c80968e7356341b7875b040a0bd41e08bd516e219b493c8ba70d36057c4d48c690d86013c3ef885d10d6223c03585410e0f1c1c4008119280e53cc05582d706660b1a318c09705ee0f0439f860514c62b3cae7838104160eb41e48aad070a1bb47cd873915450f9e04b815d05ea1f5408e80010e7e18c4ac6836f13320f9c46b416d834a05b24dec517031a475249fc0ab2aa522b6292943c87cf06a439f83bb2b1a0dbc3ad82050e8a04f4aeb8f930a22145c49f9279137a26fc93b88ad07ce331a456c8ad19e126fe10d821d2c3628a24dec3d9287a28aa49fc987130a307461383e724ed235e0d4873f077656341b7875b040a1d1409e95d71f2630ac28885e524f233fc456d351034a50f445693268c63025c17b87d506320e0404b82f70002266431846c98e7e1d241c2831f0792079c1b446318eb6081409e95d71f262afc47888f30a22145c93b903515950c663ad8205159e0e04aeb415d8c620ee43ea811d000208143ad86c9172e24fc49e86110c2615b41c0815d17161a6c0af96fd13262e420aec6310772047436487d5172e18545c78001127e184c308893d0ada1d6c04b87450e7e18143a488d724f20ebc586899316ca087c1068381127a08145c881530ce2051418c8dd102b605744de48d78772295c63b942b109a0e1442c8407079220340f281e7075e0da45c68315274a481c2878b948d930e0446b811d0faa18c4364809700020ebc4cc875b0e8a04f47c985110a2e271c4df899324ee26ec45c89b6937f1d6c1028c7918d217e49c448d7823a1f5431886c9040a585463e813d02be05f43cb8801075e532c18b8c868d930ee404b80010e7e1b24106958d24f20dbc1d78b0d11ae1d6c3a2813d1f26144428b8a831326546c4e39277004a25a40a889be92cb259477949c787b20f5c28389c695072cb40a989bf843e3bcc2fc896585623c1246bc75b040a2d54643813d077a062c7c985110a2e328c6b38e0f19391b2636483810c261844000873f0e92235c1c283c903ca079c1b493a50eb604f47c985110a2e0564b488a9691af025c4cc875b0772000446b83af161a17e42348e8b0cfa546c06a80212a85235e596830115291b26b488a988c63047431888d70e7e56341b7875b0d9225945a2820d2b1a0dbc6218bf3136a498c4db46c9823a1f5431888d7137e1cfcac6836f000249e4364873f24f208343a48a8317e626d45fac21928192fce1eb83d30a6203342184a838c26184449f893d077627462b693cd253e4aa2364ca830d16274464d86710d91274633686c8937f025c0008b9718a60eb458688d9819a3a2a46bc73f0c6256343ea811d11ae06a41b7811d00020eec0fe88d8937b4a7c1b648d98eb626645f9814313a2273c93b813d1f26144428b83e7194d235e1b789a3195518c61c087d5023a0004302863111ae23644de96bd1886498c3a289b7137249dc61b96df0a2a31ea4decb97195631f4102875b075a0efc34d8c870dda25ae4d4886a91b3235c0a196bc91af1cfc4de8c47040a025c000873f1866082c1d683c9070a26fc3a2866d12d6236446b8a9324ee1bb461b887f0a2a2a5a4b5c745060225ac4b49277186e5b7c28a8bf49867025c000873f0e9224fc49e8c7724ee0e141e481e71a0a)))) (q (q (ReplayFast.packedGroup 6 0x25c0ae82f502da1cfc0d6831f041222d44c189812b1a0ee41b78c2d016a26d460d48b5a79e000418f816d035a057439f9279116a11a2466c4b90982196434448b5841218543028749019a14c49f181150c624b740f9870709ba1f1c34484b7116a26d225bc3d907a612da45aca2114165ac44f047c78412159c2b489b48e0f372c2754469812e184408e84ed0e710c7e0d6809702ba0bd40b6811d00021cfc383846913062604ac6927706de0e344c98b73027a26044c192770c261d2461683bb063e147ca8c87c7184111a69e784688d93502c27544698c8200040b683bb041a047430893cd10d606b4383873f2b1a0dbc93c80971b5201ac03f8469109e04f40a886c890d7009c012832124ed11a630886130e8a13ac22b8115273602ac215842d109e07f409e817f0f3248840d8818508d20ea49d284be909f2f5cb4f8ba88e0f06b45e181530c220474383809688af184430986150e8a1d240f781f301c6115c1d447a187fe373a39ccff705720ab476e8d3d20c51c1e27686c9abaa3c0469e82b91d0118c6104952f03a511a6926868888c71494283445f8702050a0aec7d5023a117c0ae8ca888bf04740d6845f07722e641d78c89031604f400089cd139649dc4c996871931117e0d6816d023a32b44e589cd041a117c5cc83ad136a3224b548ce51931117e39f958d06de268a1a3c7571f2505be0f393fe82db025c000816d02de0bdc17c8a4f118e23245269277068e0ee451c83af1486062c9528993148d0d1e0b7816d012e0bdc17c8a4d0002231c464927705ea28ec5278a5108be0d1c51c445f94a21d4c1e08605075a290c31886ed050a290434d96ea868f05b404b816f05ee293c3a982f9149a000446388c924ee0bd451d834714861b24b1d8142868f147ca10845f102a0af43d592e282df04740b68b23000224044818097147e0c14590927706022bb40b783b915ae0ebc58b818b254a264c58d416f8eb6240448192770c0a2c940b78ad704160eb4a998b170c620dbc3768b150fba1a6c58e94f127162c7a0b7c2070c2a2c6406e8901120649dc3a28605016647ccb27885910b620dc910843d1ade507c2038b1f030a143c2318149163505b6000816f023a06b404b834705ee23b43ea965711de49dc5688615156a5b9430282050eae05b4532820b075a54cc557863106de1bb41428aa50fba057c18b8ac307264e2c40a8ac90326521a0b6c16f023a06b404b834705ee2b443ab800111da1f54b2b88ef24ee5b9428f816d157a04fc9398f9310b22034a108aaf0d9258ea22fd421233a51220b6c09700020bdc10288ed11de49dc8f98859101a5084557816d15921ba415e93f6868f04743ea816f035a595c54d811d0c2a1f346568097068e2e6410583ad2a6632241b7967a868f080c05986e882df1f5408e80970c0a1d241dc81ad2cae1854102816f17322a6c64780b3027a1f341a3953303ce0ebc64483bd031606c43d188370ef210fc0b0815f07c6327c63f91e12042137a1a3c0972dca0ee45cc813d0002272c4e6927706de0e1463f815f08be264c64c416f800206b404b82f711da04743ea965711de49dc30a8ab501be0ee453296e50c0a1d2409e816f2a66079c1d78b0d155e062c14287072c760dac1b48223062a0d1a0b7c3b914ca04f41b7838502de2a9222fc51d2d0505be0af8615156a081430986050e925ac4b418ac30a3a05bc2348abc862304f40fe87530cda31a20d6c75b040a04741f38311075e2c3439f958d06de083416383b902ba025c0008739071a06b43d08285109e0514ac9845f02be0c5ca7988090f3e4fd40358da8909f1e843ad8205109e117c0af92bc88bf18543a286050e9225044a18b9f24ee545c33e845f17451e869318b9c835b1d6c3a28999035a04f47c985110a2e1e84142884f132621ac1ec83d70a0e276a435d51b24ee00940a88f14909f054c2768f168f4327544e98d0b195d1ce61d78b0d0e7e56341b783b9012e0bd400092790e722da44988933050a49dc3d0814513262db23d0c99316da054c3388ef31ba20aec3928f188e731d6c17a8745133204f47c985110a2e1ce4142884f13261e841ec83d70a0e25da3d0d51b24ee00940a887a0909f054c3d0cef30bf20aec78c473992de25c46858c088e0f025c78888451d490d1e171895b07210c463ad82c707ce0ee404b815d05ee04740008381068e0ebc3838a591196233468583108e0f0e0417b8999035a236c46e8d0b153d0d1e1c086130c220ee404b82f705ea00043a2874d0e7e1d241d78b0d068e0e141e481e503ce0da41b593a50e0e233452d88b5050a196c829867108d2297a383c3810eb61d143a68749133204f47c985110a2e142c4748ab9132622d21a3c3810c26184452988cf11a226642b6899314e10b1e1f3809702ba0bdc3ea811d00021c1c3ad8205075e1cfcac6836f07720bd41e086050e7221ac470869b1352204442e85410a2206b45d78285062e53c4a798391179a20240c2884f02b2113c22e941d179106b6102875b135221742a085110fbe057c34d83c1027a0d1c0be86650f2e360440085d5280e53cc16b82d9066a1e840d682c691c31d6c3a2874913ba277c5d3813d1f26144428b8cc32572238465a81bb0cfa594a470c2050c0a1d24a8b85452a26330442c815b08ba20dc26f83e3267121ae3ad820510d6) (q (ReplayFast.packedGroup 6 0x5b410383b50eb602f455a8ae52bae0edc5af4ab5876a0bfc3158ad7208a0edc5924aab816a0ed44c382070eb6498c55582ff174e575c1db8cca9557498c103875b1716575c1db96bc952f02d40b68987152e0ed451c820106de1d6caeb83b714a12a66102875b2bae498c5534a97840a0e141b783b501565a3442e885b0f36488493189bf14b1261e0b680b5130e4cac48e4987816a034c4c348d18e9a2344949824295070a04516c2790082353a4c3c0b5265628b410280ab016a1cfc3a48a9706de0dcc1e48a8307560edc0f392131532261a54bc0b5076e081454b8d0317a61d5ca9c4a2d816a034c05a8a2d05a21902516c16d040a02ac05a83b714592a8617f8ad7162e10345924a99862a2a5c66f8d0317a61edc2b74a9785fe2e643748cac9507585453ac2ff18fd28b648e8a650dd22b42515c1292af918b6316840c93171d6c4c54a218cda1b12239c13508e5282e1c0892493eb018c26f49e58082020a4f0c757296d277610395b8937f07f409e959e924b1d6c03a934b03be469205ec75b017a081c2a2885d1126540c490cb2f05fe2c5205ec75b147202f4520491d96ba2c8c17f8a4e916b0f240f3836a8fe30ce46fd46f19cc61bc488947b79a06147c5e9464b95a2147c532462389d60c3a0d0c7450e925b020b6c16d016a17ec0d0458d862e32ca189cf01006e3a020d0c64102db02d41da873f24f222d40d085c501ea091405a82ab0c0a2494311858d137e05b45728b5d12422c8448e8b2f16860f0434d875b0402037cab885450b5a217442c8893106e21a4361843d0c9617043db87f1062526fe39f84b786de56320b6c4b7116a01f40b681a10baa02d430283b707560b344df96750b5e54c2492cd77016922d605a83b5124a06842ea80b50e7e22d4ac69279076e0eac1b78cb0916b249405a873f2b1a0edc1b788b493a3147c9cf49258e7e563405a836f076a06842ea84b700d602d439f86052a6a24924b5c6ed2d0a223a492d279076e1d74492884e90571d34096882a834302d44b5820d07560b4c0b781a0938f3dfc805833321ed26fe5738b611d062cf20d0c74d0f8e2664940419d834206721b6c36904ea0db24ccc0a50f8d264e9aa8402931f16bc7c1404f840a013a4c3c74906d205b413c4975843a04c4348497182be0d424b5c0cf0169256e346872a924b56ac4d18ccc920b3c1419b8fca91d3399c3158e6891c3196c19348dd81ce111a45ac8b516b9236619a8f3c8fab47347bc83330fa92346032816c9173118426d47dda88640123ead0f10c5643ca3e3c5cf05511ce6731917107fa452a383ce6322660ffc8b846f182ea3da2364c59b07dd18c60f3959487cf153c1f3458b83ce263a2b7c13d1965123627684eb0e92123436484df0922162c93b44dd84360b4a25bc46901690c86094832088d3033c08c44578402593a1f3c5510c450c86a1b8567064d05b63a2874d0e7e05b204dc09d013607e218fc74d05ce0ba475042d982620e74191406380c60fca163c69907ca15bc26342278b9e0a920f1c317276106b6b0782ad057641c482f83fd1c31065e05281f882db497c121411da31a0cec80340b5812e047405a819702da56cc113416d8e7e05b404b80b5023a065c93c81e32b1a0dbc30281ad07720ebc58682c716422b5c58b8b150eb2062c34d831729e24a9458f8b1b0a4e4ae40cb811d016a2c8404b81e30e7e05b4ac6836f0c0a59d4158862b209d0b1e1dc87450c0a1d2417c8b2f15ca2cec34d83170eb60a140c594f1254a0e445ab8b4d1022149c40293b129962d4c0ad845d18aa141a0f1cb5d05f22c8a0d6c73f02da025c05a811d032e49e430281ad075a078c5908b25162e2c543ac866d0bba3f220f1c3c105f22cbc5af8b3b0d360c5c3ad82850dda55ea0d6c1970e7e05b404b80b5023a56341b781ad16422c94b348ad6835b0be45af814315c9065e04b811d0c22065c0d685f92d9506b639f816d012e02d408e81ad2b1a078c0cb838d0002083430893cd0c264a7c93384e711b238043368afe832f05b404b80b5023a06b41068611279a184c94f81e30e7e56341b7838d032e4f3c1634197841a1d241d680cd0f8e14c408a819703e60ca41b642c7812e00041dd92a9058e0bd448089030ad90b1e569814315fd078e59182f515f906b69e7811d02da02d40d68925124e2c8c00092770e7e083493c958d0c22184c30a8097279a41b46d4807f2a9e09d4a98952d085646ac08a87c7286e0c841dd41ad8e7e00040b6820d24f256341b780b508d206b41d686110c2618543028749019a1f1c29893e3022a1a2431892dd03e61c1c26e84b7108626d449589090de224120d6c001023a02d439f816d24f20eec1068611279a184c30a80970e8a41b439c84eb1b52115caa78115085a10ac21296ab27422b8c8bb83f9229905760f2939c816b0c7c04b815d05ea1f540d680b5077202d418f87d502da025c39f958d24f20b1c1b783af17a6332445c8cde816b0c7c04b815d05ea1f5405a81ad835a30a205ac31f02ba0f043ea816d012e1d1439f86052b1a49e41b788d1075a02d41f38d031992337c10287570dda057c18b82850fba0e4c67c8811102a52d44028cfd06a2064c16c81e2816b1cfc0b6958d06de0c7c3ea809707ce340c05a8cf291a31cfc0b6958d06de0c7c3ea81ad116b340c4d18bd2863f) (ReplayFast.packedGroup 6 0x8fa58ecb1d0916120488e4b1da216120c8814b198902400258ad041056a42f2570d0bf09163c9a56ecadd25623e2256ec26504964062565ce2904c637ba564d26f0906122c84a4ac7a1620ad481f4ac5840247c2561ce23215e2af61ff90929573162c0ae81171232018a55bcab71c5238841fc8e1e956f428c1fe83ff21212ac67128fb504ca42ea550caa11c112a968808e4307fe445a550caa104b209947c74aa19ff6092c8164a75ad023852533c441243111ce330847294c300ec6ee4a5d8b7e0adc0489373016d296e94b9622937b3ecc15f8eb49333411c4c3c2b51f7925ae7458096925b424c84f83f9215d24a63ae92d0924b13b4490d4e309d524761bd8c68916f3bf42d792d0909f16bc31c484da14242ec1fc90969077063428b8d6a902f3adc85d8fb520821f362bb86668f6f01c40c047b3a3ce3c923bbc13f1b5919be06092d48ccf0acc71d464b894e13b230ec4ed08c213aa2e0c6ed031606d60da87108b2347cc40b935e891b161468d443f9c9603f4765440d8eb64fe21f4c74d0b9e0aa44cc80a303f10f96a6581db07290d1e293872a817b02d41da80b5076e02f20fdc80d263a0e5a0d0c4cd02e505b6041827a82c717ec26e406d87021a640b0806c817b07ec05a80bd02da058c0d087570e7e18543a286050e920d1c56e866d285621341f2885b080e0dbc1ba888b07922b641d581e503ce2b6c1b486ed20421c3c2878ae287cb19b406e87570c0a50ac42e8859112620dc6b093ad087e2b8434d83e315b20e14a64848d23c10d1e3ab873f0e8a18143a491f310b220dc336840d287e0d1c06e843d080e050c1b7837507920eac0f281e716722c9c1b490210a1d0d1e1d58b3483431d5c05a8ae7081a0eac59e416382da1cfc05a81fb0c2a1d14302874915d22d845928b470eb60f0406d942b109a058c42c840706de0dd440683c903422cca0b1c75b125224b439f87450c0a1d24a15884d10b2101c406816316660e141e481a1875607940f38b3f06d20c5481092070a1e2d6a0b1c75b2856216441b843f10ba224c426869b2a0621a436185910b82199c33787b307d20ff48d280af015a1dd43bb8163137905b605a816d1472293c528875b081a0eac52140bd868e0f9430e875b040a1cfc05a81fb0c2a02f43a286050e925a3442e885910b6224c3f288371116117c1c0866d24c64fcc32580dd109a10fc20383e303420e141e483ab03ca079c47983690a221454810850d29922f1a0d0c2052d1a216441b875b10ba224c1c0866d27e62e8c479866b0a2a2e840d08ba48c9719b49f986050e922e3c5cf8bb701b60e143b6822305c633bc6e6461d87ca1d6c1a382050e7e02d40fd86150e8a18143a4968d0c3a21645dd880d109a0e0420396c3070a0f241d581e503ce2ecc1b483152042481c2878bd08c3b0f943ad8347070204f49bd80fd124912361d5902087cb0d1c102873f016a07ec30a87450c0a1d241f2875706322e645dc8545109a123442c840706de0dcc40683c917520eac0f281e717620da418a9021240e143c5e7448d8c2a02d418c8bb90eae0814302854510b220dc99c83e312ba18545dc8959040a184c308860500ea4d2ca8b884f02b62f2c1c2861d091a477a18cc20506310f9630a87cd0e7e02d43a483e506de0dcc1e48ccd0756079c90983692042185467482050c0a4b74a64883b19f50f965eb813d0c2a33a4102860500ea05fc3cb879b106e217421f853f07ca147428b8cfb19ee34040d0c45d03410d1e05a81fb0c2a05b41a3864b08be295c52e80df0cda0e0410286050e925a34931885d10b229644498837070a1b1421f83fd0756261a325c615153a299c55b813d01be0e043ad82050c0a1d24b4692632a262164553815b02c220dc1c28369158a10fc1f183ab0adf4084a644347840a1cfc05a816d0e922994568864b027a0d1c1b7963b07920eac0f388b70add0686302843f087a0f8c20381a08dd3015c115448d8bee123218cced70dd107ee05a83b502da02d43a2873f0e9224841c283c907560edc0fd81e503ce0da418a902106321edc48e875b15422b9459d840d16bd1ede3db896b14b60bfc5ea8baf0cda1bb443f85110a2a142c5e64a5b97360e0447985110a2a142c5ca496ba64a2f4a3dbd691027a25ac66f87b71a0525ae17f875d1912103465643198632247451c8a4314a219b4376851f10fd0c6652d856f12d60c6252dca6514ce0e0447985110a2a142c530496b8ade1d641c0813d1f26144428589a30a2e2b2a2b7caaf15a2192c2b7492182da02d430283ab076e25ac53a8aa512420efc34d8ab115ca2cec5af83170dda1d4c52d4ab18eb22a82552c5a9154a2e9c22f8cca954b0bfc5c5845f190129d648e8aa514ea3322552c203154a0bfc5e98cdf1a0604f418b87b78f6e32ca552c15f06e632245cc8a99827a03ea4b5c605154a25ac5268a411472290c5288759077e1a6c18b86ed14b75064a1a496b954a58ec4b58a9914b125ae0af8aa50d3658ec5588a5714ce296c9d6831712d52ac618881fd02be5b345584aa5923a2a945328aaf15a207f409e83170c9632ca55acf0d05ae3c5a555c7eb100d2a5e03a817e8b1b04f42c64a83a22645d435e9170817b02d4995816d017a2a0a4c3c75b2d1a4dec9f28859027a077c0ed8a5b2d26299a05ec0b5152e0dbc1c28aab130e))) (q (ReplayFast.packedGroup 6 0x41a452380b1169a185c1778d0f1f5502c618b89130eaa17743058d6724ca2204443887d01621ff4402881928a20d0c1a88d970d3e1a843398b38a0d30394aae82f103f2187c74d505f87722d443198b4f0416509457a8767076a2c241e4836f242e2cac1d68b37062e222458d8dcd05064b2c5a088131106417c5a687550bba359a82fc633169e1d9c1d68b370416485c595831707920dbc40a886107722d44a128af5076a2c244448b1b259a291c80ac757285537361dc8b510c662d3c105942515ea1d9c1da8b0907920dbc90b8b2b075a2cdc18b888916361bb410f839310261f8416185d50bba37345a648898dda0bd41128285202a0e4c39b88130fd60b72437c54f0ab61a3a35dc207111118ce1dc8b510c662cac1f283ad166d18ce82f83b516120ee45a8866d0d721a2c3a9820b07920eb43b48b37169a0ef437685dd0e1a22a4445888320d22bd4b2a8b1b0c1a0be443786330d76423a834c37f0606423a82fc3b516120ee45a8866d0d721a2c1c28af5043e3ef418082f5148e221458d505986063ef280ac6ed050a40540ee81df072e506c1ab41978542028c0cb5015850a1bb416d87e90fce201440793ab06ad2aae5558352849309241258e1c84c3098480a5055870e1aac370504f86fa01cc101813d249e4a9a81ac2ff0c1a40b63ae92d11a15409e3ae93751a152cce0ff933e963b2c74599502388e6532280fd48103f140662188cfb08713d6670890d906663d6280bc5830aee441a805c57b0aea15fc8c74b358aea2cd2800d1df186e1db27f7c6ab06d13f7607e80b69f9315f4a548c429f83310c01b956d0f813eee00f800f02a13e9e30796b09f3b075ca674f9b897e139259cc21316713e661ff8db69eff1d5cb254f798c9a116a79bcf791e7e11fc79b4f79891612048764f5da97608827a6cafb027a2dc21f2c375062e1a6c37683e5111e4eb27a2c5d50c7d3d063b4863e87cb200440683e49e6330dc0788e209e53147c88a47b181b61ec2792c1e707913c66341867b0ad93c4630f874e9e1b49dc3224ed784024ba20d1c1a31dad3c1e20892049de3155c2b486869daf067c0144463882a118a76ac37b1f4d3b4622284470e9207cc26f4ec183de143a75cc1a526693ac629585069d471bec37f856c9d43039c0654e87808a4d92742c44300c528ae0e68a2a8f6b043c48c476b8136043c4f24293825600a204ac871012a0a4c0c7876a881f16f420744c79dfa4e4c2634215842a1ed2741cb0d29161f2a733c6790cfe06ea72fc6ab0e9d17b62f693309c4301a47104e3d8d521b6a71dd62705720ab47584e15a32a090a708ce15067e0cd47984df7a0aa41641fe8e10904f3b3c76a83f91dcd08a66fb8229104d343e32e8d0e9c43168c1f94df79bfa37d41fc8df69c330e8c9d74e159df60cdc7e04e0f8cba0c9250dcef5066e3eaa50cca19143619c451b4a198cea19b450c4e0b85de0bc407682409c130ae46af825f203d0c2e9d3830a8e1f1d4c376935f233a1c3a701c6ed26be467492d4dd18cae19543a74dcf83fe02cc0db414f829a053c89e4dcd8eca47f23f7c7570a3619d437687ef0a79372e06f92c89b1f363c0fc4dad8c1e08942cb4da98d4e1a942b64d678c1618da6b0c6a909c21b626adc1611fb9353e3b3958c9a2f080c9da4d1380f2409a685c75d285534163af872a99fb1d64a15885d10be224c44186bf0e6e18e25e4d6331f3129762be8a5c97872f0c5e4826304ae3e2267dc5c908351b261f786c919f3167c3a746f58aa2158437a4ce9adc633a267bc435106a10c24add3b305e6188436446f58dea256a677d44d005244f402e82f299d3306c33a8c2c99cf091c12d902299cb004c00d8084932f16bc4cb884f8eb2213a66fc603086d0b1e30587590b5e18e4440888710960b1a64ecc9d1ed90b1e40c82c699af1614a5f860295c32b8484b4ccb8abe512a664c55b00c52e7e5cf90992182122c7944cc78a9e15643014bc3a1162f0c7d64cc3983616bc60c4cc183fe02cc66b48b78eb222da65ec7450e76190a65ad36926d620643f6440b881636da659c7650c8932c6a9981e9238532962de82bb28d9328e3ae820129e9327e8c583fd22ad32767a883f91eb5323e1738ba298ff16cc31a4c7b85f24b5a596c583165931de1bd94f298ab183c99c4c478d5a4bea621c57d29591db635a876c986f168cb0c446d82d611b2619c6ff27c1309e3e8934697eb0f548dc431b87a20c6a5f9c7d120fd2f2e02f9556925324a477e4bc9a03209247dc434b8b3a0d2a5e3c4df09d52f0e12690148fef08143fb4b95802200640434b5796ae2e5477182b31ff92e767578b9c874b02941d28131034d2eee009801b010d2ee602f92dc976f49742184ba58b361104aa74ba380ba2c7a58cc7450e92137c0f6850a95932c6478347b395921ecc9374b9f973e3cb42428f20973f1224243909c973b3ecc857824d202d2e565ab906890af167411e47b58b861ed442b4b8f8eba4b4c31b4b5b8eba556c2a14b5796ae0ad49904b579d2a0adc7d04b559cda382c1268dfa96a73eec15a8ea2968f2f6c575813317d12d16845908307fe38720c0c07903012d0e1ff83fb22b52cee2da85b319e52ce602b9282966b15fc8084b339e823d3423f8f4484c309847014b2f8aee463a596c57b0aea403a593c5770afa160c8a24b1f8b3a) (q (ReplayFast.packedGroup 6 0x2cc35c81ff06a62d0406e8633020e02d4322463381622b7c0c78a4703fe1e3442f968c86a71da40c78a4701622b7c1718b09016607fc3ad968d10be1e3417a8b1b260a471c5a585d50bf2145c6608b5085eb0bdc06d810685c70edc5a882e307562cda171c0b115be0a26336826f8dda3ca20c7c0b115be063c58481d7876e2d441d5954d166d063e0eb8b4f031e0a0c155826f01ca4b341788b4d016a0a2457a821f0b623ee216ec3371f790a26137820d031e0a0c07282f10e7e0f24aae8275243909be0c78b1b050a2cdc0eb8b4f075e2d44345866d0d3e0b741448987075e2d4434f81d70d162d3c33690c1031e09bc86342dd96a22d342ee82f9218e4304137c42d1d760acc7de41d7a84e2bd40c78283041a075c5a883b71612087c16e8b4d060609bc072955d242e22c459583af00321f6c1918faa84df075c5a883b7161209bc0c742dd876e2c240c78283259a09be1d78b1b050a2cda0ebc20d03ae2c241d59217166e2cac18b80b115be062c3768395101a2284584869f031e0a0c067826f169a1d54963944884df033c2fd82d283af509c57a8767031e0a0c106821f03ae2d34ac692cd0512485c1b78b1b165608941648b411b961fa43e7826f10ae2b72164c20d2625075ea138af5043e063c141820d0bba0c0c6a7836f070e2cac16e88a90fc20b2405581d716360394aae91ff00ba22c20ebc22503ad0b76595836f15ea0c0c2ee87550d3e063c141820d28921c449b38b370e661b945a58537034a0ea418a920120d23ae458d822506a6201c3f58dcb08222d020ebc3030bba229c45088a90f9e1f943f0826f1b960b240358b410156489a0c7c20d031e485c0eb42c18ed256320ebc1d7169e1a2c0eb8b510cda0b7458482c11636083417183c90ed22d342ee82f9218e411c2e593cc85c70b7458482c11636063c1c28af505ea334a16ec1d716a21a7c0c7820d01622b7c1d59217166e380c5a742c183ae2d4434f818f041a02c456f9655242e2d3c345866d0e1e2cdc1d58af51612087c5a8869f20b22d3498d900c83af063c1068763076e49e45848af503ae485c10f83af05ba02d430d8f971b260b0216ed279041a0f2457a8b09043e485c058815301ca0bcc178836106b20b04a5e8d931c3215442b0874f0d1a34b46a38d5885832c248ff84ed27ce1f6474b41d7831e083490b818f0ec649e457a83b71612075c10f8b1b05ea0ebc5868f9684e7218477e41d7969e063c3b1927915ea0edc5848b1b05ea02c456f81d7169a18342d882730a6e2d2c28b8ca284e72d3c0eb8b4d031e1d8c93c8af50b622c6c30683b716120bd40588adf06fe0804651898b0a2e2d249868b4a83af063c3b1927915ea0edc5848b1b05ea0ebc10f863f0bd20a8c7cb418f81622b7c48889151656075c5a88763076e063c5a6958d075e0dbc59b818b062e0e444088813100a1fac9d88b490a7209cc1aa835303be088c9438b1b044a2bd4a1382c105ba1d3c35886ad251a18fa16ec605016a0b7a160c717197909ce0eb8b510ec6063c5a6958d06de2cac1d78b37062e02c456f818b0722204440293b1169214e440987eb0d261a6c5a7942715ea0b8c58d861723fa09c638b874e831f075c5a883b716122cac0588adf0c66509c57a83710606087c3ed818f0e6e16cc1388b1b075e2cdc0c583911022204c3e787e104e60b040358ab284e3089416e929104e11f6e18b86c0831f075c5a880b115be063c0c586c1875e2cda0c7c1d716a20edc5848633284e2bd41818b2b041a0dc43608b1b01ca0ebc59b8391102220141aa8353031e088c72b46c18c1a089455582dc8c672d3c2d7820d03ae2d443b18b4f07920dbc5958633166e0c5c0588adf03160e4440888930eb2540a319c1d7075e2d420ebc1d716122cac10680b115be18cc3b3942707922bd41d5836f166e4d7c18b8811102620143f582e3019e4a2458d463383ae2c245958b4f07560f9459b42c3840223ca0ebc69f0c662d343aa8b2b041a02c456f8911122a0aac2ee82c306060be457a8b1b284e03945a780b50d360dd41f2866d05e62cdc11186c10e26229c402835703ae076c0c781b7033a24fa34fc0b10a3e2b7a161cb2b0c662d3434f8af50bba02c456f875506e2087c16187df0fb61f8440287e5101a22a49af8b370a3e1c4439988a5163602c456f87550bba147c9b38b4b0a6e08340a98af5043e0aac38288852c1641a41cd8a1a910b02c456f851f27f91a7e0588705284e2d3c34f81530d1619b41f28f2d208e2cdc199839b21011a7e5a787050cda1a2c7de46338e0a02c434f8b090c662214a1383bb02a62d3c345866d1e5a411c1cd908106663ef2442c69f16122bd410f8af50d3e2c24319876916560a2c58d82251f12215e42b86448d3f1da4ac6836f165602c456f83ab166e4d7c1f283171022204c5a788050fd6509c57a82e305162c6a171c22506a20d4c0ef873705c518ce144828b8c2e4d5a144c7692b1a0dbc0588adf16360bd457a942702862d3a0c7c15b02ce53dc0fc40b184160ee45a88633169e1d9ca1283b50792485c1d68af516120dbc5958b37062e222458d80b10602221452340b187722d443198b4f0416509457a8767076a2c241e4836f242e2cac1d68b37062e222458d86ed043e3734141828905164b2c5a0905f072a35140ee81db03aa06140c78b4b0a6e) (ReplayFast.packedGroup 6 0x246c75c890a8f531ea46b75089831a04f47445081840a23ca83fc01d07a600541ea80831c99337e3ad875d145d260e2b385550ac60f4c2ae83d51336260c10f8228973f0f944834a158aaa158c1e983d7076a073466f49d587a60f5c1ec8b9f214e430485b84f1142925de28b89768623275448589ff0622280a4a7c9432992253a839c3d307aa2ada838c3d707b2535a814c567004e155400a83d5064e0544140838b0d1240a2837c1cd097d211e0a48675108d3ac61eb83d90dee3ac2834c62107aa0f5c078844ca0bf0a1482a50598c2a11123e8c19b0fa141569c8933d26d1411e07891baa06f541c810813102b140361c386ab06d2079c90b4fe78cda38ea7f2c05f26f13f8e29784be9f0f333c96e82f29d77108c3e54adf8b0a339a488c20d242d0fde781833d202109c6044805f26f24a2404482711aee09c402f8b9507ee30dca88806b07c653ac1f992dd0ab63e1c75783b707560ed419487e31d762b7a138c3f7016a017c9bc820d122209c42cf8fe2922308341fb8911016a017c9f3937900d60f8c7a08fe516ae3a5c15282a109d613442ac954f074224627f2cbe717d22bac102899292230fdc05a805f27ce4de461b806b07c612644888fe51e823f9cad982fd0eba08144bf8c3c9fcf0f8c6388b0f0eb608144bf4fe587ee30dc12780b500be4de4138859f156651f2138c20d2a223f94138854f1fc53f9610685591fc74bd4aa7427184e24d5c30142718ec609c2488c2b9055e0af44888aaa9f2f039c7cac20d02293e1e3b4958d0ed20eac1c68db10fc53d6617c8b6493271d742d789929d773aec5b98c0d1e7355346164ebb8eba16bc4c9820116d32da45ba83e516cd3a7e899917509163da2744c2010a2e49ea4bfc5b5132522b628f820119b522962cf86a928f9093e452824f115924469e88f8704a63e9224cc499048e244224cce9f04be3a221fbc05f07ee039c106897e87ef017c1fb865107e6156c3b38b95041a563490b86d5064e53b21fbd51100be1d9c106808726f24f9c022952f02de24641fb94eb07e64b7436c89870a9e156c3a787150d1e4efc24c4e118c2a2ee23efce110fbd2fce2928bf28b8f17142e3874e9d1b057c1bd93f49d072bb417f8a3a9c5719643474e039efa3c0419a8f389b9b17fc2f8856c9acf14d480c40d181a2422224cc4992031343e39e83c899cf49542b685cb05e1334eb32814915c93306355943a997b1d7c3704cb18b8a172c9794ca38aa2525a5a8ce19078a1d3a5a7c13523ad2d2e0b5898696931aa445c4b2d8e921cfc3704b27964e2cb47f285711fc519e633c867f0ad92d06afc9136966f3f3c15d91189657562c8c44b0d8ece4152584d1a105e52b7e6158c0b18520f946014add97f20bfc53c4ab38d6a0e321fbc59f0d520fda16bc2b105ae16fc8c9800505212aae555825304be3e52555d00f048e40da50dc8750a8d261e35484da927f0bcc8e189158002314a442c5cb1109244e16693d08f9f15843e7491184a63a62456c8a51f1a094c7eb48a98ec21912452c25f19cd228630b80bc91131cf43a48644910b1f6415180a305e5214e07282f2903f039c30a87ca89fb1bac0c684fc902738ac68548118b960b3c6c948079dfa217441493ec8fd7081cb4647e98fd229a403c8a3c8fd301dc03a8aea8fc71ad4b3f47e1a1020ccc79647df9eb23f9a3edd4a329990b162d782c48f9f0a6492b4711845a0bca37ad1af081d15be2b791e089fb080428b922f10a613f2360c2a101d63a0a35dd2490d111ab625796f88d3f0cbc6c746338a724db21c9c45d11590c761418392833f067c2328508852746fc0aa410b80860a4a082c10503b2042a162c75d2dd1075e1df815f0f5d063e2a1885309fd02c60c78a47058a2bd40588077063902c60eb8b09058a2bd410f818f148e02c456f86330102005c06a8e8c8c67063c52380b115be075c58482c515ea0104746431d83ae2c241628af5043e063c52382c515ea075c96d8b08858b0c745a6932b063a2d341628b4f19662c240c78a47122a24441628b4f063a2d343198b1b05ee02c456f80b30c2a591c5a093c916a219fc33c92768c6750940f5838b0ece185c8fe8cb10bea17ac1188da90ada374436d43578e660e5218ec31d06a72c240ebc0b103ae2b7a18ec18f148e02c456f8357031e291c0588adf063a4cdc5a8431d858a2d3c3b380b115be244448a83530a22145c5a585370dee0c74395867f0cf249543a786a91b521054a57431d81622b7c1a9851716961bdc29b818f148e0c1405982c5169e1d9c48889150baa17bc2fe831d1b522d04310874e86a7063c52380b126662b7a162c18f148e02c456f82e3161202cc1a98b4d060a18cc1628af50d3e01dc40f469f86a62d3431982c515ea16c40c78a4705c62c240588adf266e2d443b183050166144428b8b4b0d761bdc2ea872b0cca33f2319c18f148e0d4c5a682e3161202c456f8357a66e2d4458d8b330d810b1616285d5031e291c1a98b4d05c62c240588adf266e2d443b183050d72595459593330a22145c37a8b4b0dee4d441d78b37054e4ae418b903b056a3eaa162c18f148e0d4c5a682e3161202c456f8759060a02cc0ff831d26c62d0458d80f10c42595417992cb1656088c141869b06ea0b143ef87e3100a1e3c1ab81df020d0d4e3b4818f148e02c456f82e31612)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c429791768fa31f443a68a1f0ac615742aa85671086081401183d307ae14bc21785d50c02267c46e8a070c1635e417c883091bb0f541eb906911ba270c01388e48e9b1d3401148c9817a1112273c01d002a13ac04184e6914f149c83847ff86de1fe63b1958c8fa33574311474d87a60f5c2fc852f085d008e0118a370c4624bc275838107aa0f64a6489728e273bcc78783351e35190e75289ec83a340f47d682b52119009e1039026804707440118643004e249c0da93ad111e1d4c1e083d507ae050c47b87d112361bac43486050c1e24ca013c0230c86159c2aa868907a60f64389874d0ea619b410280270fa214c425f813912aa14542a0914310ba1e6c4498c4102fd009e3a9802707a600541ec8151129e12fc9d6851129cd1d361da895c8e27008c4d1864387ae0f643218927076a25743ab82050a3e04f42a0885b244220ec94287f88c8719b41c083b511ee3ca437686eb131d07460e880cb12060e044e641d183a2032c4e641d18196240c31184eb0986498c4b041b58ace15542b1855d07aa0f6434c869b1086532448340238ace15542b1855d03a2008c47f899b08be24ea011c1d1036a0dbc3ff802313462572011c753036a0dbc1e985670aaa1a241ec8015004e07440a884bf0a2219b401185d50e26229c44993ad0e66252a011c55503a206d42b386890046158c06582a5078a23243a68643016a2662464cb29218d1ffe0e88927028623da0dac3d30ace155434483d9002a009c0e88151097e14442b183d707763ae43ff86030e9a06d4493866d22523e1419c9012836b159c2aa8689119206d23a6c5dd0e9923261c09588836b26e44ae8a27145e07f409e86eb031a17740da47ff83a2008c00a87692b1a03541ec83d707763ae42b385550d12158c06582a513e21ffc47b891b119202cc3b847ff870219b43ff49f192ba289c47780b30eae50224f6d03d1f5a0acc75949e787a60f5cb2041d18ace155434481d107a60f5c298843083a30f4c1ec81d120dd1c46072871093bf183ca8b49d98b6648424eac30725891f4629487d093731d543a98a2e931f0f5c1ec908a92ef16bc4ef496187aa0f644dc94c91385253e1ea83d90d321a6c4a7495587aa0f64a4e8c69143a53244ed494b9e5221fc10288f6928f145c10087572d5d24ce222890e92170b4c1d582a8908f182c5ad48318196270a3ffcfdb20a60acc76547f993fe3ae451347df8fbe3ed23f9cfa3162a3ed23efc7df1d560ae482047df855a0acc75b470f807e160c96088308dd31aac1b3462387aa0f4cb6445998b0651e2299c01d002a021a273c3d507a60c3a25ec4bd0e4e12e221dc58304410fb633690be87971664374431f9ee645047be848123050c462ea8b52849f093c5e142e39d62008c1e98533019a4062144c3d507ae4162065ca1520fe032c00a831f041a00742ae8289284a485c120955d0596021c8ff4289802a009c0a88567063e0eac19490690aaa0f4c1ea83d90d120a24506895d146e27fc49383bd031607f409e831113c60c5c2c6837302be3ccc28884bf05c50c468348a0d0ace155434483d507b2532496f8a2285c7159c2aa868907ae28647b2843b0fe50a262b385550d1200540138151063e0eac1ea83d905120b8c4a588f712661ffca6484e685c728642b385550d120eac1ea83d905c6280c4f6890b0ea605241c081fd293a0c44a6489f085c7159c01383ab06520b8c1e58b9f125d0f2e0c581fd027a3cfc18b89d913ce1bb43a9884685c7062c1de8567004e0eac194906905aa0f541eb83d92992396c171838103fa04f47b283cb1422289421d87f8879704f40fe838103161bb43a98847293a284a171c3d30fbe0f5472d82ab0ace15542b183cb0aba0f5c1ec892f121e0b8c421852102923cdc56483ed0e1e3dd47b286530b060852144c31f0756188c47b892f0512242a311c5670aaa1a2400a802702a20f4c1ec84bf0a220c7c1d5801d0702188c8ff806b010e5954499813d062205fc0c58799128748849bb4933928e25841f289428c47033c18fc20d0c465094b2a89330c465954072831f05e609d48144933802a009c0a885670aaa1a24193820d2a66337c3a6898f13c62574ad589268e9b28cc517892308be2552311c01d01ca0c7c179855d048224441ea83d929920f4c00a94ef0c450c7e00e8015063e47fc043820d13aa039400a874d0776191c1cd85550ace0f4c1ea942511f71a24976431f841a0eec4ea831f05ce0f641eb8eb911f6509405a83d307aa24b247dc0ab02b61cfcac6836f003a4de4550893311f625dc95d49d5802a039400e82ed13aa22c448880b5010e41ca4eac20d0e7e56341e983d513a92856065907f1d620ebc0118563076e0a9c979874d01ca4d0c3b1958d041a009c1e9855d07aa069c0fc95d113ab509413a80b5156d15ae27294d109bd032e83f820901ca159c2aa80230ac60f4c1ec83b901961f441da9423142a15ac1d69425054e1a244ea4a15876a032c3e883b90ace1554011856307a60f644888689075a0a9c4ead2cd25e6285405a84bf14322752065c0e50196429c07280230ac6508c85b92f3075a0a9a85bc2090e921cfc3a687452b1a0d7c0e1928aa14f039401185630aba0ed4a1183ad054e4bcc39f958d1a8607448ff50a381aa2d5a691c20300e6348a84fc361048142661059424a117) (q (ReplayFast.packedGroup 6 0x68a4c1c0151e1925de00a8cee829f00540a74975802a4e124b9c015270525ae00a8da892d3005473345ed802a17b2337c0150cdd067600a819c92c300549c341bb802a06ea4aec0151369255600a94168c130054304494f802a50da4a5c0152889251e00a93da927b0054904493b802a4952499c015274524be00a9276924f005492b4923802a48b248ec015244905a600a8168923700548d14691802a1a42014c015005115b600a856c921f5804b1e4907920e0ab49ac49079f420abc74a48ff91fe466a481c70b0a8d240617382d312d523fe15c82bb1ddd0b7616e8faa91ef087410c833f2bbd23be9eb82451775202e40584329123142c80c470f8402224227cc20109f10b8e23c870e85931a6c17142498ed20b22123c24704910d1e37b834691cb0bec6d6443b807e10ea46ec4e1169123562c18b3491a3370c1584555813e1552455c01505aa0ac489e431b842e0c6a453c20124f522463ab89d090870dd44d4483b840259e2190c21d064120c6165962e8b3b1674468480b887214b420d47ff958e3eca3e8c21b0bf22d5a3d5c0e70f9505b600d8219002605b23d3c6e50dd61bb4a5a89f2851f0e541478396869f087410c834e8dd326b41f28990869f0e1c374428f851e0d3a3d1c21915411c06176873f0b1b07a41e445198556008410d801321450f4e782832f1f950ad640581e285630d9c15882b50432086cb50944d05da233c3a4873f03d2235446d83c9284a0dbc463926311d90ad61b382b1043a086410d944d23a20bb43a4874503de23541d483d312f625bc4b6831720f20ad41da83b7126255344c243d3843203d4380827a86cf08645ce43579f8a3f3c1978efe868b01dc03c88c6856b0c1404b42b1868a262415883b7139d0ac61a2898905620ed449e42b1920207f415889b7056a26ec28f858c868b0ac44db890106ce272c1bd8357056a26ec18b83e518ee273c40183b90ff624f409e834486cf0d9c4b4821907a90d9e15889b7056a26ec28c8367048a0f4a1b3c245056226dc15a89bb071a1462158c357056a26ec2b4821d0aae086410d87e313820d9c1b78387070a272c4b486990f46273c34486ed0ea64eb4448888b0e1a1e9c4c4821f1f520ac47de47a786ce0e1c4e587a3139e1d4c1ab82b513761bb41b7821d04321f8c4e0869912024eb4448888b0e1a17540b083b509ba24f40558fc28f471e8c1db89888f47240410e82190fc627041b3838512d20dbc0b082b51376009410d8013043e0ee449e8151027a3bcc77a82af2bd10d9e10e821906cb0d9c1b2873d1e491d363aa85dd0e19146618b851886db080c039817886af0d5c49e836d139e19b44e5874d07160f4c1da89888e9b0db44e7866d13960d5c49e820b056a26ec10e85570aca086437489b7076a0c5c4c495331392180c2ee90cd06763f2a28cc21d06e2087c7df43d392d2087c15a89bb043a006c10c8013070e26dc18b8f8b1f5609440438df086db0d5c1dc893c86af24041ab89cb07a6273c0d48665056a26ec10e80250436004c1c0813d02a21c4c1b685191dee0edc18b89891dea26dc1588385120a25a42fc83031391146610d821d0cca1c4c19a83b713120ab478e436d843a3cbc19a8ef886af0db433283d3139e0ad44dd818b03520874012821b002608041db898906ae05440d88713055e0acc77a43578f4620343d38805056a26ec0c581a9004a004c48081510a320dbc1c389b702be0c5c1ab835487a706a4012801307a624040a882b51376087410c8519070e0e2c4db8969062e04f477b8f0b048e3c7228cc21d04321ba44db8373062e04f479743d38cda272a1b6c13d12010ad610e821b075a24f40d289c5031a009400983af0756273c4c48519120205449bb813d0f5622ac1b686650e261d5c9b382b1056a3bd21b6c1a5138a0eb44a3893c834b06941e9409d802a039c0b886b506da24644ba809d02291c06009801b010518de1c580888c4713249d945e184b209947c845678d961b443a745638e921cfc36c4085808a02121e9c21d04361c041d44015802a0f4a2aec75d2a290f561c5827887a70f4c1ea8e4c8aab0b2c70c4533a1fe441c1fe8e3e804739041fc8e48803b0fec1ff910e802b008c00e80150a66509c04141b58d4606d227cc51d0bc1139e04b892c88a3037498842618492098221ec3ff20b90f66102891c87af1d642d78ed4877f057c1bd86e727010a2626986b6836b1144b3840cb860a18da011c02309da188a011c3d3036a008c29783d709f2337c2fc843701560efc4778289141a1cc406589cd01b60f044938203114e289c1ea83d909ce532403a89e30206057c3c3878d0ef220dc42f843d09ee14fa144c4f90512337a27cc1b5077e23bca15885f0f1a06d406589cd124e0efc4778203004613e44d8802705ea02cc51780ab12ba17e44f344f9876e008a1dfc1b50046159c2aa85630aba0efc1db899a877f0aac0118763036a249c4538a27077e257428b84f924f2278c3ff96b489f306d400e8015010e260a1dfc3b900450de609e883a85c716d41bc89dc836b1d341ea83d90fa2532401183d71da241fc3ad88a7036a37ac29e891b0a2e0b8c47b41b58eb6229c1e983d507ae0f6442e88590f36393403588311236241c0da8923121e0efc2d7860b22d2457c27c88689063229c1eb83d91d1a276c4bb916922be) (ReplayFast.packedGroup 6 0x155c2b2897b130a037c301896318f614641d6896e81bf26141da83ab027624c2057c37505890256103810680a737bc1a68e1a804300840578813004202540578193040e0ac417f860d25ca365c06f81a51af20ac406d82ff00a627041fe8d7080a70ac40dc820705fe145c27a84f700a64e443c6885f1df9014e1e782070562036c17f875d0c1a0f0481a8efd08a215c442c9361005a014c3f2880d10d21f6c14782e08373102410380db05fe1d74306923720aa1fb43f288610f1e21f442a8109269a18e40168571238106960578021004e0ac206fc0af004202540c992e505620bfc3ae860d01be1fb44439237269a18e42b88027298646bc04c41938562283c1db83b9075e26544a48b3313d102be04a80210562238c47883b9076e0ebc46588d311be080417c828526d209cc3f640958042025415880af119647cc42f8883113a234c1d5954d11bd025610380210562025417f81478c1a35e204ac0950bba1754158851f1b4202ac06d82ff138201ac103875d23e64d8410c84dd13b504eeaa6896e812b177415882ff0c1a036c3ae813b028e4c0415882ff01b6183410381470fda0b8491b85d70bb617743ae8219032620fc3c88109020e01ac12c8051012a09ec45f41939b2e0ff415882ff040e1d742284095902a0ac41e0820f005a09643ed94690dda1dfc4368095051d051e2eb85dd040e21843c78819285e0424083802d25ca024c8e9413b92920ed44ca40df90c2342a057c2b1076a0eb44e888d2815b3cb478e83351de9015618b813d1e3900860c9805501be008415582b101b6081c09d83b7075627a4500860f0a3e47cc4f0885910b61f9441b922126d6061c0d2896f05f64f246e580ad015e051a0d2c21907aa27ec484838111e5051e46182b1041e086402b87750f921f5c925936905f625bc1e583d513f616a4484413b87562512036d2211b9d008601081930026035415880df00aa23ac10d820700da24dc4a282f7034a0ebc4a8895f06224fda036c2070ed20ac4012806d027602cc17a87870f121e3441b922110be47cc0a389e9140227cc9b586f7080e06e4288851d0a0e27ac22e85f9068e1df421b41b98dee35940dc81850292143429389ea828f06941d78a28827726440d289a080db081c15880db0782063428b813b1322265446083af0c1e26cc8f9875727ee1bac4f0943f10b2063c74485bd10d219cc036413b840e0ac405987a905e9037e02a819305620f0446588e31176237c10080df0c1e0694473818d0a2e0eac46983af11e247cc3ab93f70dd62784a1f8859031e3a242ef85d910d201b633488f70812051c09d8595167101560c982db05be01b416d819311d60ac41e0820f01b6081c1db85fb09ba02ac08387870f121e343f288372442217c18d818b23e635bc3bc81b1141e23140a3813b26d631549b48055051a1dba18dc3b7040e257c112c7570a8901b616d819305620c6c17d822505620f0410e820f0432252445e89310c1e0edc1ea895f12b223d41f2806d12821f8c4a6422585620c6c17d82db04320edcaa6898507aa28d4112892a86370b6c0c982df91960edcaa688f085b70b6c0b688d085b70b6c0c982b11196238c469820103160a149b487ed0fce218440793530e5a151216dc19311d60e3c1dd802100260354012801b0fa224dc16d896302a223f4040813d00e6375a16dc93704320f544d688fd044b1d6c09e83812871064e15888c7076a0eb41dc819311e226cc5008a0f050a081c9b487ed0f1e482c03a892a83270eb41da88c700420ac416a801b01e6236c1dc83ad076a082c158821d0432064c4f4899105be27bc3f189d306360b6c34d89fb07aa25bc112821f1f110c6e10c821d0fc6274c29c86eb0f4e27cc4f5819b03f224240ad837318710b7e1d683b50772064c4f487570562081c4ef42db8562183c3ab83c110d22164a1541938eae081c15880db0dda1ba44ca828511ca28142a287ef10ba216442f884b0fca20343c682df05b60e5cb52810702121cdc0ed8193032200b4028831b098923963ab821d04321f8c4eb887712191ba6376875705620f0410e82190c1e23b43f6886d26d20a144a9899d0fc6263437488e507aa258a4a9c5690aae15942af86990d46266c1a7898c91db1d5c4f348db8562238c46988df0eae1bb414293690fda1f9c430880f26a607542a248c791d60ac410c820b076a0eb41dc876911a20f241ea836f070a1ba417b88c711da498c46d46e993661ba44c648eb856223ac4f1895313da0bdc1da89a493db0ac450483b914621d5c1da83ad134a27dc14293690fda279e430942a93c723ac50489e713c628c415883b7075e26944fb80b320bd278e9e480b3134a0eac4f149e791d60ac417b89a5076e0eac51889e3aa9a27da3b7c76f105e02624edc27b12c5274663d88de939314b40cd89c8939f019c91549cd8eba4be2298c209019a14c44b981d29397029c2e982a49393082495749c581de00a24e1cc37089238820c7c18d0402063a4e0c2072569116e08f845a937715bc710876c93731d2439f86da909f080c03a92cf109d26de025812b093e05523bec659093a1df24dac5d10ad926c62cd8cf888cf119c32d8136802b005467349a9802a2b7a33cc0150cf1267e00a8dcc9333005466247cf802a1f3a085c0150215263e00a8f189313005475141a3802a))) (q (ReplayFast.packedGroup 6 0x1d6c103807712fd106620c86ff1d8211323a7c94310b51d2e93585cb0865118e22e84628e8f161c00a474185ca07e2396c39b20410196032806103f11ba60de81f88dc7010c1a246dd843e3ee2364cc37290a0e248f043cba42e1d9c9f38e1907951a7e1b0835f0bb21a7605281f88ce71aacb1a46698b620e0c362465d81ba182c4ea46539f7a43141328e2c8c8f0b34b4a460f85ce1f1a12cc10f021a09640fc45e5a01a12bc22989b4800f001c4e745df800e26c22b3c0070acd176e0038e0e8b8f001c2e345d9800e2d422ebc007203d0a4e0038292832f001c0cb4595800e3c4229dc0070ed514e60038db08137001c04d4537800e374227ac0070d9113160038e14895f001c72f4475800e44aa237c0070dc5114e003865c88a3001c5fa440f800e4f52205c007127904be003812e8813001c49943d5800e4a621e6c00724bd0f2e00388ae86cf001c491434f800e22ca1a2c0070c8d0c4600391be85c7001c3a741f9800e07e2136c36f04da099c56542df84122572143c96b0db9096600381bd0c8d095e00389cf07e507de229869d098907d68fb91e883d700dca37418d831a3a220e7cb0f001716a46254007800e36d46d9888d1aa236cc0038db50a72002c25184e48017073c6db83f91b6607dc00595111b6e07ac0fa83ff039d07d60038db50a7214ec0fa41f79b66001c6da85390a763534a888db71a120ffc6a581f59aa6128c2a78d148017002c69b833f1b5507ae0058d21067e341a0e7c00b1b3e0cfc69a405789622252005c00b000e36d4a638db703d6073c0038db50e4e002ca638057095e1624347865b1b0507ae00580071b6a531c0f580071b6a366c0f8c4af28a907ae6db800b000e36d4a6383db081106ce2c2840e81430e6c1dd405781420ccc02b8d49036602820e7cd1d07fe366a0d9c139062a001c6da82df298e0c42050c31500ae001c6da80a11a660b7ca638d3a8243003499440a1800e36d40e7882101420cd49558dc48143001c68c8db480af0dbc005c74103d60f22003c1f50e960d9c1ea80070bb211ba003c00709ea176a003c00700160dcc1b38db30952002c6db840b04ae001c69c817508ee183c228881d0f8a0f2c19c8d4d2a223422005c3d50016361c6db83ff1a220fe41a2400b87aa0d9c3a085390e9617942ca400787aa0d9c0fb81f503d607c41a785d7000e12a46c7400787aa175c1b384771aa236dc1a7840b049a001c1998d7d0aee14dc29c84751b1a047c3a581f504460dac32d8325073635a41e8803b04b234441088d8729ba544440e88251b121f143e1805703660884143800a800f175c1ea874b03ea0d3c205822306d636dc6a88577042204841b384770a7234e400384b5292a46646928d871b1a35f41e694dd05c6194c40e80a11b15175e1ea874b03ea0d3c205822306d635441b386731a7212b42eb434f9aa20d3c19c834f1aa234e4003833b065a34ac5158d84869f35441ea8d91069e34942ef8d3914560cd46be45df86ce0f5433485110272177c25f94ff1af90d3e6db8d510aee0d9c23b83d50cd2361ca6e88250f2a0d3c00346699aa20f543348d390d3e0cfc6c8469f8cd234e4339c3391aa119a66a883670956165419d8dbc8bcb12a4a7c434f87aa0d9c23b85390a6e06bc01a814b0bbe047c1a78d7c8bbf0f5419783371b210d16a888d8884b3096469c83450a7213ac12c8d390bbe0f540fb81f503d607c46c78d55067637122efc3d506ce07d43a585d9881612b4111836b0bb10d161ea83670e821d2ca4c86da84b30f541b387410e9604e412c83450bbe529c36d45df827209641a294ff03d607d41ea81f70a7207c4275869f1b050d161b385db1f3236642548dbe84b301ac1ea81391b6e0d9c3a0874b089e176c20582590bbe13c41a285e50dc20ffc2548d870c1f0ce46a545e59b6e14e427594fd07fa369a1a2c3671f32365425483448bbf0f5420582230a6e09fc57c45db87aa0d9c28887410a721d2c36d84eb0975163e8d988410b1d17661ea81f703ea07ac0f88d8f1aaa175e8cc832d1b0516561ea81f103ee07d40f58d8e8a33010c0a843d59b6e11bc1b383d5095236ca1eac3d508de14e428c86d509d5146609c83670a2212e4a7f831087ab11bc1b38d39095a12d46868d9b07fe0f5468e440f8b961c9416686028013103c0048f7889ef16fc8f644f5a9fe0b7a237cdb71b7a11bc6db85110e8e1d0429b8d4109ea10ac3958d751aa236e415d862b0e1631cc67f80d30bc913d66948d51067e001a26ec5af0b662dca228c575007a0f72204cd0d07ab54446d34367aa0a36ca065c60b0eba4b948da80ca869f11d46c6434d98ca145462f43478a36144c63743459b5e13c46df431b82c25452188cd830666355216fc2df1a7e34b419a8d3085bf351c6c283331ab10b6e297868124e10b163ab934a851f1a8cb38428d920a0cfc46c420f8bd617d42b641b98bde17f44b541a586de0b020b6c2cb0392022a029c0b3278d00860b68ce500420d14467807511f100860b68021043a00940098de900a605441da88d083270cfc797413b8dee5882083c21d01bf41e485983351f65014e10e8052804305b406f8769004218542b48107248218fa083c0df06ce233c3b480210c2a0d3c4b688f90c7e1c94b45898481bf05b406f8725076e0ee428c836712c5037e0b683670562) (q (ReplayFast.packedGroup 6 0x7c074824106521a7c80680d10cda0e044ca49e7904e0aac89f8001017e0eec0cc83a313ce1d9c25782e30d5204f428f89eb060a307c4f48c0293d729b453989e986e654624f3c8270556117c068482794760c1457d466f8556039449f82e726ae0aac072893f12be08340fc806705aa0ac490e8cc7227e09c49308587122219bc0b884eb104d278e1e6824093c30d8417149db9d260abc7cf45b78b6e0ab44c8961f1b912426006890893af18cc358856c93ab435c1998f568f2b380c3ca8fed2011132e26584be93a713b474b40678516019a4e8c7572a2927062758e9692eb3bac979495985aa0ac405a861b0e4319e44dc45d98bbe487a281c5032a15149e39082e2885f542c21744178bbe0fca14fc29f1eaa37941fd8f5e853f0a7c1ff83f91bbd0a7e6ee83fd1e9d0a2635986af0ad9019e20b829f00ce09e4140822f0511019e14f841705560e2c05a89fd00ce0a264f28a5a81ab4aac21c4067882e0a2474b827b04620e2c15580b513fa0f0cb2a841705aa0ac4a5e8067075a25044e085d913a2364c48385610092247435b4067882e0a7c1c582890556211429380b5297a09ec4e082f101aa012403383af0a5e49742174067882e0a7c1c582ab016a52f413d89c105e2176406a804907860eec1d081f900ce241a293c95912e90a2620b8a5b04f608c4155838b016a595420b94bd0a4e07041d682891281149e155838b016a52f414f827b01aa004402489d313620f0c1c5855505ca176427584cb09a6149a4e9c38b09d9149e0fc83a10776069c92e85270a0d27461d681c107860b942ec8d9303f215848de41a39312068c286428987860b942ec8d9303f21584144496598b625924e7c2d50562187c30d898f0ac52706172906c937b20f41ea89e492eb3dec15d8f008fef1fdc4d3429fa43a01f403f841705565954a13820d016a214c1188d432b1a1d8c94482ab016a4bcc07282d5056252f44da897512ba0a7c1dd49b589d657d4b0a912105763f4a4cdc333219925069658e210359241e11482bb128119263248e75057a3c12369c6cd0da60b8a38dccf317821dc4676441785aa0ac415584172caa26f44e0827911da08c411789e5120e172c172871b0556279448391dd01061f6402180450736266c3b38e3d1369266eb22899a938326f420b82ab04ea0e2c66780b513fa020c17789a1008601141d7839b198e44fcaa7858525d926f6b2a841705aa0ac415580e5196201fc03e9427041a02d442992f30462350c38d83c90e3e44fc2c3923325e632c407294bd081620444ae839b136b4ecc976499b9d8a0ae47e748f59da63b341fc8ee0904f209c15c8ff6882f0aac13d8281046208b4117838b078a0f0c05a84170b0e10ac37e82d50562172c89f856d0e2e0ebc319899a882f0aac140838b016a0f0c1e2827b045e08b411889b105ca23d420b83af0f4349744984417855626c44af82e503f2172c05a86030aa6105c17186b709a61e8220bc95f0746386491d83bb1336003c00f852d03a6105c22e815493634b2c71089b08f431e8415c89b39bf640141ff8fe0936308a4156843c93432214177499d8b9615b24cdc2e512be1f640fc801f02e5265676582b91fb526467d282af1d31263619a8ebe930b04dc455497f95465194526497395a2268c532495d85aa0ac4153891b12b9257e1d080a50fb125761d081f892b3231c1828953acca334c05849518e2e1c7c17146d78d9e1b5c17144d5a3c213aa033c06709a903ce05180f2929b1db4275494983da06740cb4945a9c204da4a1d05b20cd25068ac958f1caa0fe472e443d9bee250421e8e1292830fe41fd8e1691e310ac21287ab11e124f630e8bc6926725ac36d47a19dce1e8476749318f9623c2476c61f11d924ae2d0909e924707e40b484c4921b09044b9816903f1242600c8976920b2a8413d95c71e9923f627093b291ef1d0c39d86da91eb109422488f19c423932476c7490e7e000405a85c518a619e436d48eb80be38847c3471b8b0a26a4301871b0a6d239e1558d3d0ab2027c1508a6b04f60e14121800d2c55239613a931891c70d64a4248dfa3ba4f4246dc3cd0485236602f89e491a7537c36f858512d5234691e84308fc304a401442dd8fc20b72467c0592b31232e2c4849d1c55231e4638145029228e2463ca47027a297a462d259291d230e19c833d1f7923062b08324917f2c0c5808b071f4e2c2a45ecfbd1d8e431a45dca5b137a42c2459c91b09bd22be0d1850a913b031421a80a705a521f64c485068efb016c3be808290db0ce419e900890cf0ce47d9483f834e07e2417c339067a3ffa412d0bf1f6a0cd483d47e1867e1f8240ecc5d103920860d7857d01712076a02908c902b030434847a985562d5c3d4925c90270f5404147ffa3ee240a3edc0371c1a1f6a3f3c33b1ee11f6e01b94d28faf04a416f81508fa33bd419d8f2c8f933fdc8ba833521c51f0e83687fe8dfb1bf405589071f660acc81f47a9a87a542a3d3c453064d1dce4c4850c8b7b3ed4793833320f515363268d56801315e42de83cf09e21934433854d105e1dcc00447959c060cfc19990f48f231e4419c832d1e691e467a183332191105e20b85088f1f0454a978137129d1df6067816e805b00b47ee44d589aa4e623bcc92d17722b0a3bac425103d044e4a781128edf081403c88068ed7) (ReplayFast.packedGroup 6 0x260c2ad867b055a10ac8d5800f099b244c37e42ad81d200043b486450c2a39340c183f3055a005c4898a74851729b41b98a3a82e7000418282ab082606b40748769004217d42f5896b0db61b641e181730dfa10ac145818282e7257c9e886472da60a8c00b801f03f20b8c0b984cd12a9104e15580b526ae03a215cce3b05721af432142a387460a8a15cc991055a0ae475643cb88261f2a182c119019a03a4320811901d217e4074800127a60aac064c3bb041a5bbc06080c902ba4f7c9ab8117075221ac071821d00510bde1828aad05ee321a182c30505f22a4a1c8c2ad07210abeaf683ca84af58c418282f9153903a6000825714d60da4000825714d6149c1d680e900020aac13d948529060aba293c00104ae29ac1b485268b17581418282f9147d149e00082570b1629ac1d780e90a4e19ba153c2a70b7519be00082ab04f6520c745452784ae00840008a6b0b161d8c39285fd0bde187c487827b0446149a30fc38b1265162e000825714d60da42c545bbac0a04f473845b787160a022c5c00104ae29ac140825700020aac1dd8a6b07860f142c580e9000209ec74583a1074608e22c5c2ab07760aac66383c3000229ac074827b290a13141d082ae87972a8c17b8c7c854f0c1417c962484af0464074c0e900020a9c1b48a6a835b1d9c33940e980020a9c1b480cd0182244410680ab0556095c08b8421085210ac07181ad1542162c07441ad80020aaca6a8f3103590da61c28280854f0da40008a6b054e0a04473842b0f8503a615583bb25fa0f2c0744369854e10ac00082ab01820da42c5c3af05421f0a1b4c15d041a0334055800105560eec1b494271a9e11541b78aa10932118417c8c2b2cb62dc2230cbfb13462d921b4c2a7041a045c0ae858b019a10ac0248001055616dc13d838d2b1a26d41b4873d043634f44a785590aa22ae48d5846109bd16de00082ab290a019c0d645278a4e25fc17b8c7d28ca2c82293c30505f228fca328a90887b0c7c38d82f9172232643b88c94854f000421e82a714d51266ad98afa88ab019411d443d841a095a1e5c2f917f22d94b348bfa84af095c00082ab03062ae415685591a7a29d21b4caa1071a563439d83a91ac625944828f4d06724f0215dc4eb0fe50a9e13d948504ad0a2e1568a7484af00041148907055a4f4c21e42418ab2248a11cc3cd098905d638c852680cf07a4b69855909890006033817500020aac04492f32aba08344ba80b50c3e485c6a1417580024b2c1b480670556000411c876325961c5c0ba808b0c3e09041e1828b1cae095c97882ae84730a9c00091d104720aea157c5b705720abc4c889db07fa37b2153c00125960a9c1b4c2bb05de0bb430f806303590aee0008940854f0004155891505de0a2e0008239936210ac37e41758ec6000415587170e4a19cc05a82ef05e20b8c0f48361079102fe3a1839f06d1022e17782f100c2278a040ccc7122a382a000c067011609c400082ab047205d405a828b01020394179937902d23a5c27591e1073615ba040c2ab016a3d040688081001e0104021864905760eb41dc82a7017e328c181c66d11fd0aee15d82ab027a066215dc82706020c0c52642398116019c1558239075a02249f380e5054e508c2ac92608517005c48442398556019c0458271000208e40448b95041a0a2c28c864905760f2c72b83d527d6115415ec499057a2aaa22ad0c31e9a18ac48f42bb8116019c1558089172a146410680e527ce09c405a871f05e625dc1dd9261008a0e6c2a7855b11f508e604580670556027c41e804126f253bc72b83d4846f48a47ed41758ece403433992170b760e6c10587150775022e045800114b505b600383f0818f01d453b408b8aaa0aec2dd8067018e0aac00080b51e82034411b809f08aa02ac0b68ccf1542209c0ba8049011620c41dc8c33017e0814505838111ae23ca0b6c2bb055615542dd80b5046e00047a0809f018e115403382d505620b9411c816904ce209c3378049011605b4486466f855616ec05a82e502d2000411b8175120e4df49d9839b23c116ee3b39217070e3244257416987861a7a063c2bb013e019c16a82b1055603941068911016a0bcc11b869f0472563439e8763018e0eec1cd91e106d213ac4ad816900920c3a063c0c712190aee2dd81f30cde0aac90e809f08aa395c15d8049011620c445583ad077215841928137119653b215dc067243a19bc1558aa1000216ec1748f41104e03b404f8455199e15540bac0011c9a060c20b82bb078a3e047348175166d1c7e3b1838d079116ee33782ab243a333c04f82f32846022c00680490b7519be000806705560b948d0921d0cde0124483466f811605b41d681c11b2607e42ac8e9a8cc73f644cd8f4a85131d7c25742418c3e25620d0c04b235903a66118b710ee230a2000c0010e4a1c5c38f82ab12be172c03382d5056217e42fe83af0fb2005c00f80e904821d2405a88ed1276158cb1c83c3064607e40d0866284830b5415882e305e60a242d0824080030a2c155913f0002331c3378067132a279c10583ad0fb22214007801701d20204120869f04cd279e1808303149a0df4155913f000202fc1dd8199074604f44f380d10ece0b8c3548ac10a3e54624f3c45f14992656155913f0b0a00042a980bf198e209c4f3820b075a1f644088885002e)))) (q (q (ReplayFast.packedGroup 6 0xb8a064c0c90ed20834151827506d24a8c0ae859d26ad0a8e106876901924a8c94f93df0799045609c82dc81934f3c08a827b0b160dbc15180c915d619265f589a316c5162e9eb8115841a19042fc8115070e0e141b782a301922bac5f48beb01920a8c4b1845f0cd62d8c16f8be08aab20ac191426187ca2c1208ac0c90c82045421582610b164d5a130c7750c81045694382611112190415180c901ea05bc08a80e127a25bbc9ab80971c22205c27584df2a1e24b2130d427071a1d94064864104c219142aa842b0b17025c3bc4261a7be0324a9792f507aa0e343b28645010e105c04b80451259091e1238fad1be609447c6424784c2091c12e825b1c0d139e1cf832489a7019411f42a3a79e0a8c064858b26ad0a8e12284d326ae1d2410684e726f20a8c6ff81c1073a0eea273c20d048a2eec5ca8115129e01149ab8e110192139a323c26b04be37ea321c4eb09da1254a6445e1873e14e22c5c0970c8204642158ac289a7162c12284d28b1709142c58b9c8b770cfc78f458b8eca4a8c42b4555a5ea48c47f293228a0f1bdc171424b96aa1784819824b20090ea627586b512490e467e9911f04ca3912118d3fb046109263f18c37299108c661b943107dd06961fe8df88193190411882ab034a083490b80c9043608742fc93df04920eec1d48bbb02b90926158821d043608c400083ad11de25b44b78317050a40ea064c6410bf206943b2820d0c820aac2f592a30492045c08c96d301910926320820d04622e54124842b008a253c08a4249a6ae09241c840e988ea03a20d2c641055606942fc9357243a0464b1680c884db09b4a0840c9819a0322269c769071a56321a7c03d1ce90c1622e9018844f1ac42d241a58c820694212881f0856000418241a5aa5e19042fc96ef04620aac9f38bbb034a4d5c30b8ba3125e089c9548f95041a0eec02c8947069d069611893e7055606949ab8617044e0e3432144cd8a262f42265c4a90d1512e62a7855b0d0d12660008ac6887b193c7ff441395fe0e04616439180021de2118d42704620004320842b084a207c182c77926ad074600081d0846304649ef816f00fa08c4000820d0ed24d5c97a8305083e1de21a7c4ed00021f7a118cb570c820d3c9e99287046210ac0008ac284634f4c11880e5013e172c155800100fe043c215895d28fa24b21a7c1190556190416085cb04ea4a1cb698f94868300f477a43058c8a105c3a48173215505e60878178860756b417cc82f0fcd0bde2e487ca814b0294ade42bd80ea294a15cc07514f10a9e6f5885d11262882152c20b2a650a8e1ea937884831d643634179821a0c44348412395c645ba074c0e1128d02d6091851f0a2a2f32033cb4f23c1000605a80e900ce00049bc8305069e1f0a000c06701d202d4215800127a609c4b6740b581d2019c04480b500ce03a400082ab172a4f9c5dd8e8b054a0a842ac83a126320af40bc8499041a0eb4204841282f3190405ac06701d200049f384cc80cf0aac05a80e900ce01041204067816a019c0748001055605e47458f4123ba089a0bcc0b501d2000415588df0df902d61559427016a4d5c033417389da2484b1f843080cf019c074800102e618dc3b38179161a494413c819780ba236a0bcc067055600040b990990ece03a431b817904f201740cb80830d96010c15386490e4a16142e3860284af368caa74197a51e1b6c355824282f30ae40b9d42700cf0004033890f0b1605e40b9825702f205cc0cb89c084af0e0462e41978556000403380e923ba243c0bc8173016a0f1474582a3054a0a843198551075e1a24181825680cf05e40b989c10556065ca72800101d205cc0bc820d1d16252413c8c5d05ee0e6c1d691e12c2a019c17c419782e605e40cb8e9685f3430c17c80e900021b8c32485af164604f45cc419782e603a4155817913a6000474582a3043601fc05a84eb041a0f1417184d3032e0e6c1d68341095603521a0c20d02de3e543c7861d129d0bde00082ab1d1609e4a418171032d0a8e2e882a282f305e415cc0e900820aac120d5db23ba26f20bcc0e902e60004155817929ca09e412087c2855f030448d4241821a043c02089491a7a027c120417981d205cc1558001016a0f141c287c3021a043c020821b0aaa252469e809f05c607e42ac856112361ada0b9c001055605cc48782af05ee1c941dc83af26ba162c1c082b9070a05e217bc2ab000205cc07491dd12260bdc157890f0a4e0ae217bc00102e6095c15782ab121e02d41e282ad1fcd0abe155817301d20104aed8a2d0786204a0b9c173041a000408a80e1099905ce074807f00fa0aac05a80010156043c086842b02e65394ac6873b0ec6331c2168425019a03043d580292a9e0c440978507055e335c25c827909d6532412142af800212fc276843c82e710ac074810d021e0aac05a83c5070a05cc39487250e2e0ee41d782e30dc6176c157879482e701f4215810d021e01fc6638173055a109406680c10f560eec37180292a9e06740fc812d25d90abe27584cb09d905e6074806b0002162c48782a7055e057c17b831718ee2024401879f0ff6203c0bc834103aa0e422b2c0bf095d149e2c28ca30c05104e324813d1eb23d32182c0010556518c3e142ad8a6e4ef20b9c5650aae180a074c0e90c820c1400081730b0a104c07487690042) (q (ReplayFast.packedGroup 6 0x133240fc81f1ea51c4e389883f06660cfc828481f9fc20ccc86944fda1de3ddc1999002887b158440f439da1ce0ccc7fd4377a00e3dec19990f286b71d5c0b2425982be32da0e5c43d1f89070e89d833521a107061ad839d03f1069e0e581c303f100ae015937900b602240208259034e00ac044810f06ee4de421583d500b604340e080cf00560224064804129de395c4878eaf1229069e015808926f2069c087837707aa0104a77881305b242aca2c80ac86ef00ac04480cf034e00ac044937900be0104a778b950ece204c6a7891f2d921b5444841a7834e00ac04480cf00564de402d805f0112043c27e892506ee343a27ec02b08560224064804129de42ac000886a86ef00ac9bc805b00be0ea41c641a78112248448f800101120324015937900be0104a778b9527ce01ac04b8977121e5b2427581a7221a1db41bb8b46834f00ac9bc805f123e5b242758927156600ac9bc80890192017c02096c909da13ac000810f00b653bc0d384df0726113c1d78b9d17ce2fac5b184fd17c9249e01580cd0111247e015937900be24b20e4c001123d07060e481c103f1248e2a792949243033c015491f8562258c17e89a4922b00045b195f317cd0ddeada83771899243e00095b3161d169630985a4920f1aac36c4891812e1e9c976486786464bb241fcbc91f51202e4058ad290733d247eb83332195202e578954d15fd1f464708131826204b40fc46b39e4e42fc19f8fb48b870dc4598447586fa0dcc602410b87860eac41f402b811254bc2e180891f2a0384944810b122a09c4000802b0fa211d48868d4f04b6155e5f4838115d511d601580892512042c7ca80e10fa22c9c7cb80f5122a09c400084070d6601ac1b7847515d62f7c5f38bd926d6571c41c879b2c2605cc31580b91dc111d60858089251224547ca80e11f2e3abca29931912220d642a785590ab6202c20d81530d1a53b221dc8c7060e254a085c91504e200ac35985c908760dbc044952f041a3e547cb958d07aa038439d84231122042c43391e28217241c0858557121d10ee48a8271011244340158f9501c23e5c67d816f2a5e245413896c9172a11d448f838d0ece1b5421d94ec923f2444a9b4915922a02247ca80e1251203d4849802b215e42c42bd8eb500723ecc45d87d1123e272c3c2903f10f252e42d98666923f3ad445d87d1291e272c81f491581123e5c10692892a5e03d4849802b080e3ecc2118583125a42b47d98eb52a4e30dc79181d3173a06bc3338b6b196a2d9236dc75f0db5241619f8f228b87011448245bb8b8616ea489ce8315f5243e1dc83b50c05231632d868e91873eb478f833320e91f4616985d31215141e3b185068e3f3d8429b443b8f4e0c8c1d5809688131be43b182e282ff11ac4c34173827a05fa043c21f1de900ae043802b04e202240b78173177602245ca8885008a4f9c106952f0812021c01582710fa23abc21891e3193a0004a63871f2a4a476421d41739a9e563439e81728fa30224a97820d07aa4a240b78087005609c44959453122205ca37ed23f0861170e46187d0805702245dd93e7172a03d4a979289041a2214204802b008a429479185c3122610ca2e1ceb51f661bf481f85c3118a0ccc19f838f20f2541c85948678672327212dc26904b63fea23acb9508ea0222328c8671e4516ee7d685bb211d11d632884750a3123fe19c8f22810f022447f820d008a54bc043477782a61dda486c05d191e242625789e2920f04ac28c4905841a021e1ea80868ce719cc7e748ffa15609c4b6443e9888e111422581e903e60fa2409c7670d56204a47dc687065123ce7d988ef9e4623b619f90b291cf1a1ca8348df86fa02c246ec6ab0b8d02b608a80ac917b00fc45e48db8b5e303238cc5590aa21c6246bc54b0dfd0d3e01c834e917b00dc01d8e7c916b1d0c39d86d8809f1a6c0af804e910b253c7ca486b9c0257d45f345038866140c21c4857a0ae199c766483d8b0e0f82418c5770171207e2a9860289bb13745e985b516e1205e40f8816905f0bfc5f6482b90560bf41838a9c90572b3c17d8caa904f2dcc61685911819207e40f82fd060e2a6a40fcca905f62b3240bcadd18511ace06480888d5f3cac7dc833320f917b635786b30bda5102409c3871169203e04b93568e8f17cc3a3480391fe22f20c7c517031d1fee10295a6802b17cc00a47e78be626a23efc3812da11f66a2689988f9f15443e747d38002367237fc00128d9197e2f9894a8c3317cc493430980020c22186c0010619139e32f84e688c71bfc23144198c321062107c163041d1f0e0b588dc82c7058c01045f3ad4200822f4c5f30bd20324010856c8eeb1d64a0743018602413a29dc0170a750c2e000830a82030004080477186fa58da1e7c2bf1f9108561e782148e97124ca3840978002025a38fcf51067e44ea38dcf211f5e0ccc83b47198ac21d2a371d09d1f5e0cfc79046bda17a425c82087d31d6d0c0e1819446883710cc20d852508711ade0c5937681934cac06446b1ae1639b234fc2d305521a1e1cd82d28ce7097c88b466f89d61874a6444bd8766408425e464f87660aa22ced4d326e247a20d3d3e7172a021c27583d517963b0c0d3458b8646311c19244678d16119c9de42dda90a09ea0b1c0c9019e058a160c7610c8a190439289b88193032416042a393ae) (ReplayFast.packedGroup 6 0x1b0461b8aa1076e0ed420c41c5859a3934230870715860b440e28817076e0f14415866d0bf2490491f82ad0e3e110421841c5859a071220cc38706de10621fcc3f91c6520ae4158bfb18560bfc53d42318fc608c2230d2cb08c118664ad80ed01e20fc20e2c619038923e607e8de090db3d447b683ff1bc118669658e4d08c31864710854f1fe11066489846108321ec417f815f058a30aa0e2c2dd1c99001e0e280068eef1ddc43643e9a9160fa2455caa106b222aa2aacb6916e50baea4885db05d61552262c385098a09ea455cea7015921b65328ad12a9a2aba435cb6117ae56ac666482f95d216a45d547778eee16a452c845f154d1ffe0a1840d0d362e9a20cc41914751fc645582ec8c130b9c30447eb92e6293a3b8c3070ee11f4e616851f16e50b761c282dc8f6320bc60147779482293c52183e514a11dc65cb82fb16e11d965518acd0b522932361c75b0d851d366eb83331c351c3e135825f1be911b6236899e806700cc01e8dd48d8309ec1c494848d7f1c7c346469da766475ca4240ef888e11140778b1e8c334b2c710861919920bb231fc3ff1c4508ee17681ef03e62612032c065047518f6a508fb3215e0994711406580ca374a30bc75b0eae1d7468140eb81d627122fcd53f22fd17b60079466815302a448d45e9a26e45a423f917e8ba3164c7ae45c39dd230aa26cc73d09b114e62d892108a670f043d8452b864a3d842ed44d98e861d2415144d789ae0dcc1c08c4c832b06545a1913107fa451a24dc9890a1d014e1038052882f1d6cab283918eb61afa051c0a30d390a2e008957684ff10e41c88432804704a429c401d8a6600740114247a656091a13bc4e5082e137a123cac304ee1d9413f88130792082c24d827f000203241238bdb15d629a45b1815f027a268c07d828b17d50e9e38a856685670e9c159449b80020dc220cca7b1346294a13bc41904fe09dc06480212a66079c0b385ed06d509de13b849a89af2c0c1ba8b108963394407e8ece8937106403384eb0eda059a20cc64104fe091c24d85fb0192019c4a68418893700045a2447594a629ec3878a6e88e728f45468d2f14fd1196667950a88331fa45a3414f83d2053c0e94007829a06f4003802888271194a554409840e080451c41678b86059a1f7ce4b067e376a1f6c57d0ffe08821c8c4110a690d2e2d98c708567174438142899c420a220a3c14721910a2e1d78bdc85131db41f793fb0b3e0daa12acdfb07fa3faa0dad2fd08e505de2928f0682cf059c57e837515dd059e1c08474828f446c19a8fce823b082c90b4065837e0192033c0670696019c8898b0d06e1019e0b381b500ce0004144851104aa24bc08e80c912662bf451d875b2856217c3c683ed08260ee456980b3158a077404a411d82ce09540da806702ee09540b381b500ce0a240a3811d08260ee4295892084ab059c49581b5836a019e033816782ce1b7a0dac86b0512087c436892f1e02095444a849b09623e4414792d882cf21ac13682890a220a2c3b38b0d0dc22bbc3548af702ce2bec0648a3b040e06d429f416791f2059c6a78a3a8517353c393828a851f0a3c9d9428985120acc1a5c5571c8a0e4448f42b38bf20a24033c86b04da019c20c834b15fa0dd4577900115ee0acc20444198ed2185c31f872505590ace0648a3b0fd6217c3c682070eb62bb417a89df056602cc5798ad3075a1b04831440980023ed21a5c0c9000224cc71240678002199420c84d70cca0e043b884750d6a1db48ef806723c208141a595071dfa216c42f888b11061d3420484128833000420c84d795fa2bec263c5af217510661c08771184208143ae81611dfa216c42f888b11061d34209876307722dcc09e87f72b1a24ca147d1d72342135c26c85a11d350a26889826d1a9e00842fc8b2d24a2243c3bb8a3b02ce2bec3b294df0a6e12bc35386a915de2bdc1448aff0bd218f2144ca3b040e1d5c2a281b590ba212c99683e30e71059e1039251165a1994685885d10b6217c425888b11061d3457f8cbd0cfe1a0414486930d5225ac57a8aef15ee4cbc1478167098e06d4579844f07c6106457c474d8e9a1f4a3bbd251165a1ddc145c767161a1b8414586a900ea1fc448a49478002177431a477786e60a243408bff07721ddc5b3474d8e6a1d324a0c0010bba1d3491a86348bf31b7c2fc839112573914435891f8fd22fa4064959d223d17e636f891f028e155c4958940828f051c2ab892f12662bf40bb83ed0bf2104a0bbcafd15f616bc0bb41478aae000449781770192175490e8147124f2bf42d78afa82ef462c19d9004828f0e040bb8771028e2fe248fc6df0aae249c48f894186fa0dfc4978077149d247e36f8557124e24bc4998a3b15fa1fac42d9221123e0fb420991f907721bdc5698af9016635ba1f6c00107d9247e36f891f0aad24ce1c082b8925f39bc19d8dfa8aaf155c1be837f1621249e36f892712570df400080c906fe2d742d990ba924f1b7c064891f923e104c6c0927107721d8c17186f712422bf457d8ad315f216bc28b918492430e043b88b73184a1d74844491f823a2bf457d85dd165504763b885dd023924561b98075180e30043ab81610fed243e3b384af06e3243c1be83711605243e575837317b5224607296d290d70004843483f82620ca22e1c37d06fe170a266c51d0a36))) (q (ReplayFast.packedGroup 6 0x8c40b68b4b071926660648aeb17ce2f6c0af855c932f033c4cac02b023126164c28991876a054a4c4c02b0e0d2616b7d802502720dbc064898515d62f9c5f08beb0eaa146c18d96b917c62f6ca2d91d6930b000485540258086011c08c4013802600940aa434f917a0d3a4bfc37d27e922ce27286a9116525ee84185991f591afe7ea859922090f9e1f386be92ef0b8c1ae85da92eb00dc110463f8c7e424a4b6d07d1c3609947d5436195aa2de45c38075026508f61b0823c92b713442754631999e18844f04231986e08c22d0d427047113163ad896c81d318c4aa9820901d2551211cc1190472011c066820d068a05440f781f301ca083413d82dd098a16844ad49738c1a265a4b7cc610b5e318a4b6c75d18e1259639b95b892c73db44afd17f067e3fea11cd4ed04f60d64106921d047125762c3811a8b37166c53343d59cd645fc1fe915286430c841ea495b927a1ce220cc2290832065211cc3c504712566315830c8567114c15982e28457164c11549558bbe0fd24a6d4b30235252610c894892972cec6614949849e258a499d02323c10a3614690fd20260ccc7c2492f8dee52ba26fc4d909bd247e24781368f23402c8a443578f220d5a1a5d5492b3a0d2a00ec01d04520cec0ca46b18b3226ca323cab10c8e1ac2156c2ad201e15e480842ad8aee15cc2b8901284ab0ab412a891f2009095612a83351c6a0ff486d492ba07239ca490d18b123f0cd48784455aaa647fc22a48c18d0e230434f49159ce6379419f8dfc921f147c5f548e598162fbc17f8a6e91ab0f0c0fc48d197ca14545f548b990d62a32424c849160521ae000958118e1219e74a8ee5067e39fa0dfc1bf02a117662ec82f2905f2a2428a8a8e8ce71e4477f832f1f89098e292935084b7098c12d867284c742bc7d9826321091ffe7358ee501fa42ca3f5c5fb02351f8633c896b0b291f3e1018102897312e4a38849a896312c484b44bf82aa516c25f40f385ca03ca029c00100a50b5e1c0908084a7094c16b46378e7618da294c75d13b1104e2948412896712ccb7c417f82d605fa3d9c5f30f9d129e2e784a68f1f08743f0477d843626723b2c0210192285a38fc0210192269237ec021019225ea371c5f3184d17963b385e48c3f1d9c30f400988f6002231bc7450bc113362668bbe8b17162c58945698ad22f5c28a8bce8c13102444f41ed800230fc54782ff18e502a60f681f301510a46048946924a60a422cfccc7087a00522c5cc750b52313a2b4c51f0a2e3402287c00116ee0bfc5c244bf824a137a235c46b203510261028408894f0ba4b6944898072347a241c131064506d60da902086430c84244847b1ecd11b6213811a810b0174042423989ce0b6411c40ef889230dc077446b9e120cfc7c4446788ce00d401d8e9488cf3bfc01b8e7e87ab0c848b384831ed50c867b8916d08fa45ea156cc9f1cdd0716117860882ef3884224869c823707140158601038a09d40bb838b277a046c6bb82cd078a557438f411b82ee18041c593bd0cb219540e283b50b0a4cec08d89e5085a2f2c27586ba8237071413a860102ee0e2c8ee93bd0cb2046c1e282ad2d9224b491e84eb017a10c458c8ccf0b9905de08d832107160e1449680bd02ee0f141d585db29d905de08d83d507160c8449680bd2d92071403f8275076a0544275802502ed0f5619081c5023618dc1c28227078a0ed499d892d017a1df20e3c1c7037e0f52190c1c504ea046c166955d05da016493683850756219c113c01123b505de113846c82370714235811b174a0c840bb86d5019e1bf20bbc1c5023611ac5dc83211d42166ca3f890f174a1d140158275048a180415580cf086254bc287853509c2129c0bb4321823607142358ba500be18044f283210daa2342190c1c508d6046c155863700be020c021859b28fe00ac13a824502ef1b042cf411b88d618040bb811b038a1b5427584d1005601fc27684ad019e54bc9de84670ad2221208dc1c500560e2c23581c502ee13ac26884c9098600ac03f8245055613b423b80cf070a35cc7cb80e119961a4408d858b097e0c8437181c383863f7a371c8d50b32072c7fa8e952a0211622c5cf97041a192c3c783ab0b1505de0e2863702ed167e3d986e282ef1d9433285ff038a017c2358083008600ac1f1860100d617541b784ed09d648fc9de89231a36195c1f98385076a05dc31987510b3d1d960e2805f01060044021802b070a1d923bec7a729d91d96a7683c50f4d167e2cf87650fd621ac43b883b17511d963b282030efa264c3ff477d914620ba3b2c20513261d922cfcae3138e167c5b08ae7287e2d622cfc5af16be411457244db8b32426a235c46b038a136c6bb8bb889b711ac2cd81c51772188447286370d8242aa14bc2970fe111ae48a81c50c02033ca97802b00fe1df4235820d1ae63e5c0b680e12a9e332c348859f117111ae067952f005601fc3be820d1ae63e5c0b680e12a9e332c348859f09b611ac1da8d66879700a407583ca922b0714015838b038a017c30089150b0a4ef449186550cb2020c1f983f50086136c35d81f31d7524560e2802b00be020c0088043070a1e541d583228dc71b8c2cc8fb2921f166ca3e46c184e22ee466780bc82db24640b641c588d2071203dc03100f51106230948488330cfc14f41c5859a2b0c7268461038a) (q (ReplayFast.packedGroup 6 0x8f22bfc73d06ba1e9a2bdc767120d1526111876c8a275b24aa787068a1f12a4ab34501809612ac9ca44d38e4a149a167c2cf08c1127e8aa8a3c874309d401542a398860f3c3dd8549293d09562df86fe82bb0004a8640ed85462552040c02b29420574ae7809701da0bc4040802b00022fac0f4921701a2149c33687e91cd50856103915081db00ac0ae95cf012e08544d08aa101d9085621e8cc70efa161c0ae95cf012e0b94a5080ed0f41057604b802b02321094215815d27a60394498885282bb00ac08c815d198e0954550821484ab025c979820d09a503b600080ed0ed20eb406c8beb012e09545f4849f07920e840f3856506e1127e1b783a193462baa12ac3ad000203645f5845f15d503b60008beb012e10f4076825514d2573c178808103d2485c5f493bd0cda00ac3ff842b0bf109560158119042b0004575802b012e2f9c2ea80cd084a10ac21680d90f56243c0fe8bdf108e44d41ff8e6481db03b4106802b243a172c9e996a281db0004ae78beb198e10f43be85870b0a0e84667893f01da07a42ea83ad07460e6c06c8255079208543b38be884ab025c000806325da49b412a81950dae19b45f443a1ab9e175417283ad07420e8c1cd849f2ba2235224fc00101b241145f48767201a24348d0801c8913117c5f4444f9df23f342408fd0880b24ec3e343f1aac637aa1f5c27900550e6647b872a86fb0a24a644361806e51cc4ba435b8daa4f2a19bd46926e2530a127c1ff01664b0a10ac24f04f241145f5420f8502019a0fbd201287a4ae206cc0d915a906663b084af0e2a06b20a6c665082d03660a68b85022e2e243ab89a710ba1e6c44980d903322d8c8fa8b7912222e1c3368668837b1aac9dd419981b2045c5c48757029a2e144d3885d1126509c5c385af0702288206cc0d9040a29540a6811717121d5c4d3885f0f1a01d4289850e81b3295403a811717121d5c0a68b85134e217c441878d10ba20a45b181990b66127c6918635261e101492380d9091102fe05f83ba83031d5c16281df27850596039897e829b05345c38165196505360648a55022e2e240a68b8107021d5c102854506b621720a6c1650ed2032452a818116c605346978b7923c21db42298235041e3d020c0c11717121d5c102854510b2214403983832cba59dc5bc81db0d72045c5c4876b07c653248ef844f1d862e0ca0092be822f08140b281bd16c601e40fb80c914aa06045c383610eb60e0c3b585b5022e56e46f5934926f60f8c5c086930e661a5c34a885d10b2217c0ef81db2992141c237882911262034428878d0212113c5c18b7b2d3a1b1417d8501066e15fc10a8398830307dc3b083f10d0206046b08b80830306f45b183f10d0206b45bc837d040a06043cb8801075e078c5bd437d837a0df45b141f7837a2d8c03c83f10e0a08140b28939126a2e143b785b31dfa217442f879b1052212c44191f5080a2de42eb8b87070e1aac6608d4f0a0e13840cc8b83170231fc494816107d615ec30381f723d9175e10281bd16c61d7477e885d0b6601e442c880d11260e0cadc929d1a264dec39981db066e0ebc1ca8b7a822f06f45b183830eb608144c595510b6201cc08b41bd8bae06f45c345d787e2509c34082c114aa06b45c28b790eba21da0dec16511522e140a686b90ec656340de8a548a27595443b8b7889ff057c1b987fa87e313fc5b183f114aa081403a8513170a342c42e885f0f361e34287965516f20dcc9c0450f96ee143c95641bd970e0d840de965516ed144e27f8b632ade054c1608b8709da05341c08f4685830e2c16044ff87e22dfc0b288a9093f29540398245040a2e140cc875d1a16201c9b0865d0b66216442f83e316ee2df449488510f1a411c39a8d23080e10440ee8b830a2613fa1f8cb7f01922e143ae89a710ba224c3b1849f170e13b42d783f1225e2e045bc927923be2d8c1f1876e893f03245c2875d284e2d8cab7807906fa4dea1f8c0c9170a1d74102896686b71e6c124c1611a2d08c60158066837b036c30682ff109d06060b0818082cb059456a416d82a63c9a0b2c097037a29540b28075170a18540b68b7d06b62e220dec1bd16c603245c2875d012e18144d385b325a106f60de9427170d06f639f814d2b1905963ae80970c0a342c42c885f106e1e344418639037a2ddc3108b7d02ca0ff46cb41bd840a036c9a7416d840a025c49b80c90c2a18443098a5516fa03740b68b870cf2591c5b1807302121e3442f916b0a7d05b60648a550eb601d40b2414d870a2b542d48b78822f2e140648a5481c71d6c3ab8c7480cb001c0e6802b00ca038c0a6811709d2191a08bc02b041a0e1c089c4551541038e015820d039a0444003802502250196015820d039a044407180e123fe001c012806502271e8c4a740658f1e00ac095814d04920194550401b805647fa00bc02b022d004e3ae95f6800f00ac0b6921d000e13ac27684ab1c9a256c61b8025041a0e343f1821d0252358c4a786e90225001e015816d004a08343b383870daa004c2558d611c9a06f400d80190242044c00b8006837b08341f880e7244e0d140de85d6802705b436783870056009409c820d06de524c27285ed0026054c48e84bf076a039c4cc80630002153ca2b8ac282db00ac9eb802502a248744c28989093e08341888125024e04a40738739041a) (ReplayFast.packedGroup 6 0x4ce16d86810db504be23184d8825b28f4102815f06f604b442e812f151e0ee406c813d02fa1e5c40083af2c2231da097d1f301b20eb41f28a80825b1d6c1028842822b1ae4239411384be1662049c00104ba0882048c075108e4d040bd40558122024c830401780aa000461a8017152a2c6c1da8b91076e0c6464d405580aa044c58d805507722e4409e8017152a0ebc641818b00ea093a02ac0550ece04541b78c9b025a4a845c88c9b192e2c6c00b8a95266e147c8f98c3510b648841d586b7190504b608a812f025a2e42097c36f054904b658d80170fc62a5208ac017152a2c6c02a80750302326c0438d0b192e0b040448e25002e015454a8b1b00ea060464d80871a16325c1608089134e1cbc10194d1022a31e40af93810f2e1e74400878d06aa482c646861508de0c5c6414115870e3872043c0750406217442f879b0f1a4ea2032c8a10c89015664c8b1b002e2a5403a820300ca323427680550eb615140998bf110ba31e4425912d19261dbc8ef4065a71a325c64c8017152a081c58d84ed00ea264c1f1806507ae324c8ef8c7880cb005c54a85af040e0e044c540559932005c54a876b07c60b2463c85b500ee081c3ad8b1b09da0e0c8e791df1925005e0328017041a02c408a80870ff21d8c1db83b9075e0e1461a8b91190604b463c800100a9021e08a80650192005c64b808719321d6405883810d16326c3368f710b5e449c8088385066604bc63c411580ca005c058808719320e0409c815307721a2c303806b2c85019600b8bf104b604540328152822b005c5f88b9d010e096c1c683591932032464b85b11f061abc345800102270edc61a4087a84e00ac00b942717e21d9c1068087076a30d4000821f242e0eb463c812d19060c5c7d54087802e509c5f8820d010e02ac90b8112810f005c0588b91027a054ca138bf1041a485c04384551cf2371c1288e76810f005c0588b91027a054c5f880cf186a00040434017841a03941208115041a509c00b42418526010c0238110822b0ac405889070482243490e9289005601fc34580e5041a03343d097070262000408a490d876e0ee4b8387f9075e0edc106921b01ca0e8427682ed2cda027c74b4241920e09041b787f9123509060648241121e3182120c0e50192246c3fc83b9121a000404b896f022e318c9798853048205a4622491b8d163dc4abc890f800224362768f26920f03946b948f1840a20da475c0010bba2e3a3d4c2ab16ae06fc3d44237ac2e09e20c9c23703263dc419990ea83270cd40c948d581fa226a1cac18b072922a6743827a8147028c70c46f58dea151a266c4cd0a2e147428f8cf08037033400d42c797c62f9c5ef82c717d11216243848491232c442d78b0e90e30cb419c8f3a909f12a49ad484d83e627d2423c203269d090634d884723960902423c1fd278920de45b85af12c9205605989be852f003c14b45d18aee174214bc01f052d20462708932900f138435493be8fc701d441d47c78b5e0fc21dfc203077d1eee95b870c837f112c4e581be84a721c43e28252890b12147b846e782c21b9c12447b5870256fa3d8cf051dea18ac78147af8162052456947798d361b0a271c4c909c50386070802b29ca1a423b8c8a11e811196232948a893b1274b7f46798daa132a2fbd5470295179e05880730bad14ae0648afa84b3058412c42d9873e12ba096c0c906460b64295812d123117960158dd68b97005c94f4405843610122bfd4e512910e263a4857e869f0e2401540f387b60d3a030c06101e510b62fb895c813f032404f4277a9a209da085c3b502150b7616e828085c3086c2f241b3848a1dc2075c1e9268a03aa0d2c6791a09067642c87e510ca0f043d782e102b64dfa0b5c6811a0904967fd81a51fd1029604b884c813f027c0d9816b059a172c05285cb1122086c10681f9005601fc3d08125025a1e520b5c2cd0b962244906412f8bce31da04fc12f013e04643dd80e502d6180404b88f105e504be0d9816b013e0b343038080813f0b343dd819d036644fc2c380e52512086c408809f025d06760b587bb01ca180404b819c85cf03940cec2f307421fe20b5c7b50bfa1eec3da87c708561094224816b0ef2214a0b5c21b0b961ec43dd82e712a104be015810f033a1a440bc842d03f205ac0978f9a8f8f4a243dd47b5859a1eec89f85870f6a0394856842d0846046422488eb12591ed689f85870a221ed44088bb68f6b44fc2c38cc70f76086c0728ac3125a00ac0ce88eb2c061ed47cb47bb859a172cb6993d31f291ec626c896b09d51e8e58180af16090abe157816e8f432054442477d883613b23b7c38505111d867dd878e8dd310ac08d45758dd23fec2ba8fde8dd315dc2c191368c9f193c169469783d25092334c2d50d3918ce122802a87eb0cb487543f383de07a40e940698b0a01a42d183f5099e0fcc10c86d10b8e15b432b865b0c661884364465d9236137a18dc757063518e61ff8e6088f3425c23c90b48c6b1ec453640c5818a1e3a309d5cd0b3112fea4682a8894f12ac0a94257894e12ac1f0854f29a213940218257097d129e11394fa807300e4693444793ca01741f54445891e13b200bc0e5002d06fe22284a7088d049e09381be84fb09f403346119c960cd471746078b420a022f6c5bf23de52e22ebc13d2d7d08f63a1873d079a))))) (q (q (q (ReplayFast.packedGroup 6 0x13cc373414d80ce42aa096c1ef029d047601a81af02d502fe19f8fd881471c7429b40818d1633a4419406781460d743b380bf0c4a025c000806717b6244490b900d095e573c0f4820b062a0e7c17880d917ba0a0c27d40678002028c1ae8aeb0ece025c1a4837101022f8c35482e300ce0eb437c864880cf00041a4835d15d60dc40338be5040a02fc3ae8bdd01a20ee406c813d0a2e3e4a068cbe511a24c5c6a24081800202fc1ae8aeb040a09cc404834906e20472033c00101460d745758205005602fc0408be301a2019c1b7838717b609cc404811d83c62f741d683af0c91034605f875d0002028c1ae8aeb0ece034435586cf17b64a84ad580d881a30004051835d15d602045f182050ece02fc04b82e32406141c3728bdd17d6034428f80d904164a8490b836f1dfa0ad45ed40d1877a0004051835d15d6081405f875d0a82336c42c862710d2553435180d9023a2f6a040c00101460d743b380970d52480c2838bdd17d6020427087ef17c1020605f800101460d7457582051dfa2174402879b10b2025c354850717d61894040876724062f7417186fb0dca00ac033817f06de0e1c1958bdb02be0c5cb4f8fc70f6e43ccb42835512e201bc2be86a11eb9028e0968001029a2f7405183af17d5028e000812d029a2f7405f80a30c4a03442ab814302bb0eb406c414d817e028c000812d14d2189410380d102d2066439a86ed0dde2fac5f28763042a17540ae814d027506660b483bd017e028c000812d14d2342c42c880d0c4a081c06887592b9e21a431386290c16105c3ba8bdf06620c749654169817e028c000812d14d2342c42c880d10ba224c312820701a2573c04b87330c7605a40c580d907722fac336832902ba155c3624169825a000405f86250146034434d8bdb0e661a4c5348d0b10b6222c42e889310b2081c3ac809702d20ee45f5866d0e1a27e40ae836f0d8905a642d922101b255345f5850715d60de45f2412d8146000405f8307147a02fc31280a301a20dfc00083070b621d6404b8205025a29fc0b48a8f07721d8c06c813d12ae2a1c35a82e30a0e1be45448d7f150105a605180bf0c4a066406840a3817e000405187f9076656cc0b482fd187a30fc0ccc5b107060a9a0b4c0a30ff200045f58be9017e0eccad9802b0c4a07242ab89a30cd6036405b8be081470d0404b8169014608f411180bf2b6608340008be9000e51945ed83590b9653b41608922814702fc04b81692b660f141b7820d0c4a00045ce8be917b208141a595b913161a4c34d8be305c62f6c0b880a32a6105a642992f301ca05a41c640bf80020d745f38aeb017e2f6c0af80c914d206645f583e706de0b121f3c35d000206645f58be715d6032453482a507af0c6406c419980020ee406c835d17ce2bac09e80bf06e22f6c0af80c914d20ebc07d8bdc817f00041ae8be715d6032453482030ed2025c05f80d90772082c1d68beb242e2f745f486ed0cda3d1419440bf80020d745f38aeb017e2fac09e80c914d2025c0cc8be90aae5a6a05fc705035200041ae8be70ed2025c1eb9217095e0e1c0f380be87af00041ae848915d50ece015921c87330914015863c86f70dec17c83ee86f737cca3a8dd486bb09141a0c02b29410ca611287570f750c9613c94a505010c4e0fe83812ca101360a9804c8593027c97942c78002235215dc8ff210903a648080bc816f0334074405581ea015405b427d8bae1eba125c0590899000e00186f4847f007c68d4233951a08760968a7e83eb12142cc41c7806229820ddc8410a9905b60fa85e282d7163c3bf947a82b3114c47d4135838e0542073c4530f29026e023823302e2478404d878e814b2f2c4f2401f8e2a1c9438e8727059202940b5867f073212bc00f83d70fe60ee40a980f50e0a039c09a97071e023dec78b8e810626297209ac0e70e2a1c94052871d0cfe0e64257801f05a5039e38a87250e3a1c9c16480a502d619fc1cc84af003e0f5c3f983b9019e039a00fc65b0736548400f840481cf025cb83816c814b0e6405282c106c60d74164827c814b04d4164871d0e4a1c5432d821d01ce0c940ac868d037608fc27a80a482b31c94192837b0592196c9f487270d0a11c40ac824b0cb60ca400f8341086d092e1d9839b012e0e3c23890b908f21af211fc2c90766548c25e40e7826a0b2438e80c90cb61c9438a845508e6039c34283af043a06ec194801f00322e54202823f04960edc15d8097058d039e239871d0192196c1f380e708dd11ce32d80e508df08341d7883e88ab1c7493c41358592475c32d81352b450b2638a871d07320b2438e872707ae03241cc87250e2a196c10e8455037624ec237816b0daa1394144856f0eda20441e6921925f911be27584ed122e177caa78ab907860a22164c4af05910f5e39283d688ab1a1433f84ec87af0c941bd872708710e661d7946a864b196c1d783290022213c32d83af064a0e64160871d0e2a25dc1b1827d876e09f21ccc65b075e0ca400f8727206e16241bd821d0376173421a437b875e0dea11fc3cd047d0dee1dc865b06520edc14543418cb6087421c85cd0b1206ea158c2d5056224ea16dc34b215d065e13c819705010b2627586b505831c7438a82e284fb0fac13e429385260d047d74293807e00ec79042518ebe0e62120d2690bb1087e05683590b75) (q (ReplayFast.packedGroup 6 0x2c1db80c90c2e04f4067937b00d604620aec36f000e0edc00580af02ba062c0678201019255345b08b5f0b5e3bf4ad8877510b21ccc2ea81fa82bb0dbc06783b70756057459e8143167d05761d5820103520edc0648617041a04f44d18f9319c6338428e8cdd0b5e255c77e855d19aa1dd466c937b02b61754231806b10c647fc48540af800e0edc064800b0c2e0dbc05783ab076a2ecc5d78adb1762034493a89a681a319b494e40af800e033c1c7800b000e0edc064836f076a02bc5738ae915ca0f9433685af15b21b141c288970056202c44191ff0a522b5a057c00b000e0ed41db80c90c2e08140688bd717aa02bc77e8bab10be0e14441802b16ea14e48ff8b9a81a308140058007076a0edc064861706de03445e98efd10be220c0ae866504720e142d08ba900d65a7a11cc0c917a600ac26e8b7323fe48445cc415d840a3bf442c880d0dda0dbc43f83290baa0b4c14196a5072e0c5c0ed8ba91a260e143e940d1876a03241b783e50cda0fc42d784dd070a2e9a005c007284e265a003c2730192002ca13838707322bac5f3800717b61d7410295ab01b20ee41d68bdd13920342005c27306de002c035802b070a057411c858b0cda2c44b4f8c4c84730ee41d780d9019208f40648238822f0ee408b415d82ba0ebc064804f047b2c3c3d18b1082bb032411e8b0f16222c0c58980af02860574582423d8192013e027902f18e1013e02787c7189508e626288a2801709cc064836f05760a8c1c2823d047209ec33282230496002c1498b1116061b1434d888f1f3a105a149c3f102fb313426289a702be56ac42e80d9100a0d4418b83ad18b1002e11180c911220814149800b1dfa16bc42e8c4d0f3620140af914f02f90a4e064889105264734005c00b18e10a4e27684a90305092e1b7827305760a8c11c82c105260b0c125429384e60aec1b782a304720b041498e2507fa4284161d21d05b90a4e11c838504e613ac2769245092612a42618477052620b43dc88410b32083470f909507fa5174848907705ba03943e842c19f7242ec27684a908ee136a151c06705450aee06482451542191c033834b071a3ee41ac896d0d5e0cd49228652856b5554abc42a381922bac5f488f117cd09ce000813484af0ccc6eb424b9bde0ff47d8423d8b420e2c06484d2843f087c2354237846e022205ac0b50b5e15a2115c57d054505e602f824a826b037c85541078b12127206fc10701be04d485984ad095211dc7d982bb0daa18f411e413581be3ecc09a84ab1209037e0bc8fb311de42bc0838e23157a05e428080de82f305e47919397026905e608390af0c7e162409c8fb30ca20ccc842835b20f104d65618107820e04d43198179045623cc36a823da1263ecc791833320f2196c00f92411946166415588bb2bc21262115c179212604d40838f2308ee122c85986d509d2041c79181792126120485484c9125905e60838f231f6651644764135826a516485981071e460cf484241078456010c00c8179020e1f5c06f422b808605e49ca80de82f34914427813582f2424a00cc04301060064021813482f33ecc2c183db04b608ac11e802b07d6539402e892d24da168c710960301ea05e475a952f0cce55fc81f809f1176184a0bcc53b02f108f61ed8ac28457194484241ebae0e054c7a141d18056509c015807d00fe074488994e509da13ac11e864b2b1a1cec24a88af0baa07ac1158477048a1afc16f9400847b14c47a180d9077604f41c98b1116265004161422b819212ac7a1853101b24f04acb41eb83a2444c2768477005609144bd84ab099616ea0e8c20d0baa000401594e500fa074440e80c1021a102c0f588c2842b08344b083ad123226ea0f5c691021a04c20f1c8cf291100f601e843f01fa3af419a8e8e807b18446f94033807e00ca017c03d007600ba0eac2530f71072603382da835708143ad854510ba212c6ad879b0d324c2c1fe95b8820707540ed81dd00ea040c0d5817a83832c3c51e9035160106665ae8075159905ae0f58c4282d323ccaf895c70c560cfc8c0414f838220fa0a5c2cb00cd02fe2f082e281770ff47b640b99e9602fc894408f86760fd203dc347069900b622583e8800b50547728037100645fc416918128c21ae4002843922ea192c0a54005a82a3b9401b880322fe20b48c087bd10ea32948b194610f821e0c3dc87c51b7610748bd802d0172011403d8f71035e226c05d80f501f200140478083077e0174115903080f745d403d80ff84ae054a05cd18122fe50547728037100620b43de8875194a458c20e917522f61f043c18e6b01720b1c0d484a71ee102e68c0857d10063b9473587ff04ba02e2016d1811dca45ec401803722fe5054416862b0f820f3c2df906b005a3dc40a783210e5a437a016c80323023b948bd9415006e45fc41687c10ef61e0c016862b0f7a21d42a394610c8210e407f852122ea095c57240ffa82a01ec8c0917f0c5605a203dd17f095603fc541402d9dca39ac3ff802d000a01ea0b4c641169903fe85991811dca310c1b7803701fe45d20a7c7830f2606bc2fb40ff8f7a21d43e087830f261ee442084ab0946124446b80fe82973b948c08c43216600047b8913b0b3211dc240917522da45fca3091a70d72138a07fcf7122da047c0008dbb22f60c840d7889b08b611640a580f901fe) (ReplayFast.packedGroup 6 0xaf20a1c00b028608d40e842478016091a0eacf4d09ba04f40ea42478112389485d8235818e07542d782b883a3074403390ba83a3002c0a180c707560edc1da90bb10160ae403a82350c4e11d20a1c00b011239b40a1800b011207440338e2483a3075400583b70b8616bc0e88a7883ab16bc57e41d18eaa55ca0a1c00b01120dbc614897912fa2bec53b8a970f2e1e643ce879f1cda389440692210f1a22642d385ad0002019c05783ab076a170c9f78e05275a1a542f6410180160dbc00885af14ee031c54b87990f3a1e6c910878d10ba02bc80a85c2815f0ee41db84dd02020d2a040c00b011202046eb888d1c4d0206008806707560edc1da85c309ba020409e81fd0c5618bc2e088da810330a457d8f4d181607f40574011805600447148067076e0ed404081d508ee38a40008dfd03a2050c48a81cf824200743b041438cf2166472940118022073c008800b0fd2019c36e4011848e002c06381430021091e00582b90016031c3ac836f048e1cdc363889910c237aa123c00b018e08d6005820506de01d41f889290cda019c1db8a7a80230e341e183c5001628ec57e8aed002240b4033820987560edc1da880a80231d641b787370e6a182c3638af3111e4b2c6678631101a0a0c1d1801126de2bc20a1c00b0412031c0a190351475050e005820906de01d453c8235076e0ed453d814314a508d6005820900ea29e406382d500ce1fa411a866d14f60ebc1dc8a6f14a60a1409e90431e563eec150423594f20dbc4b940c7818e2bea104c00b046a0bf41044235973a0e341ac800b046a1b743f44235a0fa0ed47dc86af066a4724862420985f601e452641d5871a2e741ac802b03a338e46fe892b0666490c6f241cf876a0edc03c807700160dbc5288a4f028628e2040c02b076a0edc0e881cf0016020446385e70292051403b8ad28103054c3458081071907460a9868b071a252c26e8149010322ac04041cf82a61a2c0058e291ce6379421d8ce882cf080428f85dd11d61cd445640d58016563205dc0bb1eb5010e79a90e7203a43a4826803b03aa206a01ec33d06763c1200ec04b0086003c561401186be1d02007c04b046a00440e880430096011c007803d003a0b4c21c83ab0c1e08243838aa5030648fc19d8004803b00f40e881cf002200741448c37059a4b2a01ec04303a20edc008804b06ca204c06a848d154a060c19d85f8803b07441da804300960074187402589c2054a00ed1c9003900460e8801102ce009401e804b0fd61dc211ec2d50615009601e81d10096011c08d8025111a10e2012c047009607440b383b502a611dc021801107560edc012824500021ddc35884b084731ecc667841a82cf00441c5803d839e00460e88043008e004409c823d076a099c1db824705a60eac14183230496059c3b38d4f0792079c40582610526294c11c803d09c212844c3429385060a4c0af89a3181e03ec53d4293980e16445fe426190160dcc6038bfd0b222d9a0b3c3b7076a059c40588270aaa16a44d18c06849726440e84247801a074411e81390096010c133824702ce2a92123c3b71a9e504c16681e91162091c176882b0c6a244c0af837313a108f6025823583a21fac06ac1d10096011c1da80d5046908e65b7831b16e908d6021804b0e0d087633f87e0842b0fe471c41d180ce010c0e8828084131d9c80684af073e008a0e8c09726ae019c1c2838b004a06e61b78116831306ac0008189022106ae00088b88313000410e82ff1602061e2d48c2e822f000408b417d9eee461c19f9002811f023c0a341718ebe06e417140e3871600aa01ac8bd1d2200d477d4087809e04d2038c0c9284e31c2037c0872855013e000806f0cda0e043e3820500e21d4c0e8806701c6087403a942b009e103442d87710e66222c2ea870c81c7117c06c8381070a05f488992a109d613b439d94b505ae1454635407180de0004038845f01b101c6064806f070207440008067041201c438f81ab0222319c0b8800b075a1db410a856f046a2ae2038c06f070219b43e3406f83a2000403389ab135e038c6388755134e216c9108239189a59544358a8d00de03641d6823d18b21fbc631406f840a04f422b851f107635ac0c3807100de06243c0423d800226b416f42398002269c42e879b135a0d2427f95ab0262318c16f80d883a3019c84c81d100020f5a0e8c1d10002036404b87051346127c806876705b20eea0e7c0430501038e0648001151a0f5c00080c9151a019c38280e310ee31340bec385054905761b780e500ce00041c58385022f044409887590b5e000410e800113ba1a6c58182a72872313c09e811682632a346268b11098a21da088c1cf18e1039600581fb01ca025c17340e582ba025c429822300ce1c4406481d101ca002c000806709ae34bc0be40e583a2025c4298067019217cc0008239243a0e84348889100ce025c429822f25e6039438885f300020834088813109ae20e211cc00103a22c44589815d012e4bcc14e826083f70a0403341118622102c348811083a3509c033415d812e019c388800102ba509c626415d812e019c3888853045e4bcc07282c9041a05748ff840b00161ae400084d716063d0c09e80cd01b1057635c800109ae0e840ae87f903a1057600080c918960e842d79124815f1bb43d69284801702bc0ae836f000e))) (q (ReplayFast.packedGroup 6 0x7940a140d7818e1ca42118cc7087a035c3b383c9254207a492881350002025c06c84af0f960b8c74f8f690d521f9c09f88be81af1ca423b8cd71d3d031e39480d7087a031c9208e9e81af203c85540c78716053205ec11700cd02de10a83fb07fe4372052c0670269022604480a5076a2dc2052c089014a30acaa683ab1815022605b81dd011102de05b808980ce0294615808914ee081c05e81090f1a217c11240bd8112031a05bc0a5011229dc61580d701b603745fb8c110c4202dc28a80bc816f022453b80dd1822036c5fb862101ae02dc05ed19f184502de0528c2b0eae022453b82070a86216442880dd1822036c5fb9309080e1122029c51f00a502961db83b9075e302c5b8818b0136022453b8f4d018e05ca044c08916e2037c615852b01aa1d9c22f80128113037c615852b0dfa0eb4605802b2db602dc60c4043814a393405e8043221a0ce48f14043814a3934044838b008502f600c8c9c8087010c49640a59c9a00ac052810f284a24b405280cf01823934015807d00fe0004b648043221a5394014866f09ad0296726802b048a03d4052809f017902960b7952f1c9a00ac03e807f2d9210e4219819704361c640538029014a06fc2258da30c9e1a7c13f92ab123d029621980a7125a1c6421c816f1c9a00ac03e96c92a16140c052841b0a0a09dc021873f0dad065e726802b048a03d405e40a59c9a00aca72843300fe5b2438c80a70a06106c45980a4817b478c2ba89430cce23d2052d6c909d63934015816f014a01fca7280bd127a221205ec73d0e861d2435a82c9032d0296b64816f221a10e4b1f873d096d010eb648e4d0742010c22580bd014a039408d87b3052e033c3be40a5817a010c2258e4d2d920e841178749012e046c8ee822709da13ac11c8041014a1fc42478266845f5b2472691dd044e010c22585f300560e8411782ef00821c643be8043017a046c0ae40bd8086112c2f98e4d2d9200ac1d080c9114222242d291c3044e477411784ed09d607cc42680412c7e0c12021ce4d005602f49ab804284cf11742174043878a393401580bd070a002c11387a723c60a0c1da851929da099c8ee83a1076e0eac65182a900860ccc64e4283822e00aa133c02b0236045a131c44b11910816a2c828083af1d9c71e41bd9ffe001409a41b79d0e24920c9d17f026a40c4125906a82b718ac0a3c00100e104be2be8b2e822308142a092230d6d03e60ef92b2813704d4038cb0f01f201c406c83b918e6026c033871f2132082c9508c71075a1cf439d82d718ae14541f28c6b1896582c131841324264d1401440f980e203640339099022101c607c8a8b001603e45458b0f00ce01c43fc845f18e503e658780f90a2e31ac28f8c730dee026c03380970e3e04bc1c58171026504be07c851718d61c7c28f8c73012e141c04d86f70ec64bbc0978c6702c204f4638838101f6396207cc09b00ce025c07c815b02be05846258c67028e0e2c7f787c309c215ec3b385652a0d051e07c81db01ea06a4638874f0c1103e607a81a901f231c4304885d0f360c4a07cc20100ce025c1c580750a7e217442d885f10ca1e6c910878d020605ec0db80f9285a075c1e08c4b037a30ea04dc06718c2026c35c807121322a2c587952b01b1026e630806718e2131404d8385161e312c338814507b1026e6388c61028e2c3c04d8a8b0ff20b5c639409b98e22c3c033809b1a5e312a04dcc6118e2051c5878205113e2174449879b098a019c1c086710ff605144b387df03d6444c361815b1e86319c035820b111a1a4c1b5809b1c8d051e28e851b2de903be09a82d300cd023e0a3808f2bcd006e0c9801b067603ba130c96b0dc1094e0ee9432849f2fac0438aea849b0dbc037424b8b7e1bfc1298872848f0f0c1a2422f805208bc3ec414f829e0c9a10ec66d038f013c588411786de002c1c2811682230e1408840f38ebe087201ac0f30069024e0188092807f00fc0e34235915609b20eac2b7066d05ce000824e82873bc425c412d849a1742082c36f0ce50406255883c817f1e9c1b180be81df0cc419e8ef6815f1044077406d9e863f5c19f912680373dc4875832f0325004e0578be90036004c3e98c2d16e6040461480c914f2014e02991f303ba01b442d4101802630b400d8b73015e059c5f440af80362dcc1d58c0d1e72004e1db80df17d2006c5b98a790166019c0578013261e2bf206fc00b0ff102be1db80c914f2006c5b98be90166019c9738c1327221e249108201075e30340c582350361006e00d8c2901be0a9200dc0af02022fe400d8a790eba0ed40338afd020a02ac987410595fa04045fc801b14f21d7410583b513020414288851b0a2a0eb460d8c25025a066c0fc81d3268a056c09c86e325420dbca8a4105876a1e945f44101876a2fa463d83ad1819037e1da8afd01920ae41b78a7900ce037c57e80c914f22fa45b980b30572019c082878b0f121e6c910881481bf0604057c3b918590206059930e8023002c1b781430022249c0408c2914ee04040ea83b50772019c2e1875300dd020606f81d50286004426e892700160dbc1238a79057205cc04087990f3a48843c680af0fa5091e0a185af0021037e0a183b500ce037a0eac14303aa00420a1c00b0112050c123806707560edc1da81d51cda0744405423595fa04f45b941d1827a) (q (ReplayFast.packedGroup 6 0xe6008875d02a602c40328bad00de0eec5e282ab00ea50ac43b885d10b2217c5d08829101a1e341c3856f23c20f8c18a8403080250cc2d581dd032200e43e7406f876e0364000875d016250ac43b806f26ea2e8446f80172caa2db2032c0110d5202c43b387e300ca0e1c2b791e105120c54685885d10b2217c3cd880d0f1a02040c583950dca1cd41718621002e0bfc06d819c810333541db813d00ea040c0b98c5080cb02c43f1806519aa32bc1db813d06e6057c6288f430602032a032c0110eba1aa4058818b027a229c0c6851100ca32fc65c83b70a0e311404b808080cb02c409e837302be0c5c7a180fb0716019478e81f7182d039e000808081bf32bc09e837302be0db47a180cb87163022039c0b10166004452f875d00e62afc28f80cb0756044455440cb802202cc52f8073157e059c54240738166054c1db8a85000201cc409900d0446007c10f407381622a7c1b98109071601ca059c0b3019600441dc875d0162082c1da9425040630745f0806701ce1774037807b067a35e439a8328819700441ae80b10eba237c03740b3a13201ce1cc8a7080cb0d740324053a5fa4bfc20380cb1769004608d80530112004455d835d169a254c0a9806580e61792029c05301f20e2c08d817100c9014e091805319ea2d340a680f90716046c5e080111576026c059800103fe005c0b180db05ea1e1c3c687e510be024406f815f0b2e152465d4171969a59541b98cba82c7048c5a68ceb02c2046c5e080111576026c059800103fe005c299818b075e33420a6cb4d02365992029c11b1782004455d812300a6026a07cccf302362d340a98953070216a407c8f428247046c5e083b719ea0eacaa68cd08237046c00083b500e1046e5a683b919ea1d5c0088abb134e01d40c0885910be01ec197880d0f1a0eb4423825319a1045e03a8381030103e61c28cba81bf1d7c0088abb040e1d9439886050a8621542888ced0dee0b8c0b886a70d4a1aa40d28415125d01ee10389a701f21fda032c15312a63d0a008cb4d0016353c67984ed00f5001e008800707161da403281348153084410b8fc4810b3b944c68e9480230214166801100160214374842d0236001c1c584ed07be107c24885f1070a13ac06f80210152137c220827a8023001c1c5801081bf0374005800723ba0e2c01084eb09da0214216811b07be3a1ca8785f10cb9031e77f8e7f1eda1f3478a4085800e0e2c0634007822e029408d80df0a1e058c0038117014a046c374808501be10b40d0846d083e270c300863d026a36941da8123029a0f520b1c02b022e2a8400380dd026a019c21686e90236180423681a1076a143c6d281230ffe05363848867067e23e2091ca530a3e29ea08bc5fb0149001e064800700562532084c153118e3d0a073c0e700f201dc52340e794e201d457a40dd802a03741c580df81be1fac0a640df802a03741c5802b0c7a161c00a800b004203741c580a50be225ac3b3842b01be3da49cb86d881bf0ed401591eb1cc6074451d40dd8022035e2fd80dc8107020c033401180220ed406b4011802a037c015863d0021037e09a801501ae1fac213841f0dd20aac00580df01ce388445440e7848a002c8b88ff722ba3b748b787390aee0d840d7933b1ed1037e00a87eb083e002c224826303c60b72063c273018d035e06b8014818f002c0e4813501070e140dc4015802a18042fe85ef0e4a1fe43b18717004208c4140827900320f342dd856d012e039a00ac163002a4e3406f828102c60054084811718a6180c2e481790f56031c4f28083008a10c206fc23102c600546bb80210be217fc2fd80df0246096c0cb41638a9e15642af80df02fa058c11885fb0056063c13681978112131c009418f8bf635dc091c02b02460b3412d92cb00f6244a0bec109198e1da42af854f0ab6260a0b1c0150abe15642a780df0056048c4918a8280f70e04889401580f600544c4407b802a107c2158587084e265401082310be20ed44cf80df005601ec541812384da004a03dc659272e21f43788122802b09cc00a841f0a25005600a8281018e042403d8143826a203c29340c7884e031a03dc10902860a0408b94e500f64bf4b04877280f709e402e808324da0114260807b02f9050ea728117002a042414085d501921fe403f807d198e180c2e48143084e04d454181a3000231d463696071621050e0648cc718a6180c2e487ab0a25045e00a81090a9e161c2c285f50bfa045cac6873f0a2604fe7cb84250f55045e8558513000201c454181ab18ea1124982937d0eaa101c63683ad0dd6063c06c4015802a161436f4015a84a07a46a780210ece042414080df0ab215842e485c50bde17ac46e85c7002a2294354844d026a00040f6804f117d04262f885ff0212043e6a7802101bd04261408109018e09e416883b50bfe1804218810f082235dc00c88cd0d7613340be410f9c42010a084c28104f2017416883b50c0217ec20f8427008a020cac6952f0e7614348b880b522dd031e063802b048a04d400091330b323fda06fc76704c10376407813481af02f485540c788ee225423b84230e52031c2f885ff0fd60ed41d5853501ae504c6a7876703ca0084143872310de126a06bc72908ee1a2c18f90210035031e39484770846031c06b85eb02c6234c2fa82a50ed2203c29a83c915c2) (ReplayFast.packedGroup 6 0x27c063841f000e109c23382ab0f721f048d9878300aa3b7c76c8ec51d5202642788edb29c20cf47724005818a00c41cc800901ea0aac0028ee31ffa45f47b788310aee06bc3ed805722f100160628031073203d41558005083a01047708ffb1f82457a020c0c50062001420e800908ce03d4155857100823a547f9809d0b3901060628031000a1074004846707320aac41687bd10ea01040258ed880830aac0628399001200c4233882d0f7a21d43fa87c10f0615c4002841d019203d43ed883100aa05ac7b181a90436023409a802b2a5e05bc31589590dfe1a4416a85b90d3e04dc24b8952800b03141cc800901ea0aac21a80df000a3b7c7fc8f6b0f9a310c0b590650f7a02342e987f5026a256416a869f06664392002c2ab018a00240188005013a3a5407a8eff11361e1443c89031ffe51647fb40058556031400483990062037c21a846701ea20b43de87f50082031c10d85d3014e04d4015952f02de18ac4ac869107da0b54002869f1289010615580c500120e6401880df08ce20b43e0878301ea226c02083ed1dca516476e40df81ea3b847fd917710423db2062c469001603141f58d771c4103161ed80428127048400d407b8b5e16cc009406180ea01ea02bc41d22c1012e6528134805b57d4044400980620e640049397009645d401680c48097012c255802d272e015c0e68157011d015e01684ab272e012c41a81bd01fe04d4320828101124f0419d95c6805b012c0039529136e024c255888d02a60684a7d81cd0a9e103c67b8e850f52015c08c80df005a018206fc3b9000e0b4c07790990569024e9cb9175000e45cc2bc95291cc63fdc4db9171026a1904afa809302b61ce43de869d08c21fd416a82cb23d60c3206dc281002502a609a864104f618ac044409dab8e04d2042c5711ff900260188009013a12ac04293971ada460409a81bd04f2052c0c94085810a02769cb9174810b12ac0a981cd00af001c92281bc801300c41cc809d136e001c332804b00ae02a406d84ab111a054c0aa81a9039a103c0428fc503963fec7c78ff51ffa0ab47fc859307a211ec38580091fe6037c27780e516ae13dc7d040e5805a542a06fc523298900b622181bf076200b2042c4ab02a607340038085066a43a2042c9b7010a0cd48704085810a0cd487240858cca021423d864d006e310c15f87bf07da0cd443d90e70b5e19da06dc0570cca1f2202bc9b7000e012c09485010c6e45c48158ff722ca45cc2b982130b26049c02b815123f6142c8b781a91dba1c2c004803722ba0754831839b08c90276018809d0a020316889833b1fed0276332808e808318ac09a403181b64cac02180db026a01040188b4100a30b342304031808244dc0188ecd05aa04d47048fde8063010c04e88d901b63f7c0209137026a010c1678b4100a2091489c857105aa393c018830a80a3010c09a82710e1e0222020cfdf01be010c06d8041087210cc169859b29161a1c1d190d106660cb40e18f5122021b4c25940419fbe037c89c805100860104062827511c643440e18707066649147a840c581b60b2c82b9137026a092c812404181b63f7c028804322020a0402f804106720cb47a880c521a1037e003910100a2010c04e8fdf0502017c93680e680a344dc021809d01b604d40008271186e393c8128b9d00a2022431583b7076a3f7c018812d05fe0eac23a409d81b6265c06d820d1fbe03d409a8245284e002c1d580df0aea02745a082d1059a215a04ed1010192585489984eb013a26ea06fc46901b704d407e80e501f603e407b80df00ce036c89c80070502017404b87f9198e44cc121813f0512190a07ec0f7026a019c06d9139000e0c9207dc13501ee019c06d9139000e0a04064801881f303dc09a806701b644e4003828101be010c007805d0432025c2d193b32a9e0f2c09486c901ca49b207bc0db2272001c8808f5106723f7a073c3391ea1037e09a806701b644e4003827881b7175409a91370c82056a065c38b070a162a059c7f90002071c63a40b187a63f6204ac339065a3cf2041c0070106040406580b10106032c19f8101012a02cc06581011ee2161ca87800701b60ce488e40db82023dc4213800701b60ce489140db82023dc42c383e108ee001c029800105f2423a065cfff02023bfc003833d1f9d02ce215800701663a3c73a833d1d3902ce215800701660be476540b3800e0cfc058c2f91e850256080841f000e3fcc04a833f1ec5025617c91108107001c1bd858703410206033838b010501ce04d81ab022a0bfc5808d2f185d01be38082ee80cb25a41b3402f805e3bea029c11f023900e603980b10166004401c8053177a0584685885d0f3605945b68d0b10b21f943ae80b100ca21dc5d04053816602c420480730072054c09e805280cb595440980170446183417f859680a7004402980b11a16217442d885f0f3648843c6806f1a4630540b0817b010203f40324081812a596c03383b7183901be0ee81df02f603dc0d840538162014c00b965504b2342c42e885b0f3648840bd8065000203f422b81b10316037c1d583af18c901962728f2680a702c417f80db00a60964048405389ca2c3201cc073016202cc2048039075e0eac029808718c9014e00880b300e602c42048039075e0eac029875d01cd014e5e280d90f4a177428880530999)))) (q (q (ReplayFast.packedGroup 6 0x1c40ce85af000a45fa028c07300960054003805104f238840058019000e01fc2c2830280ff035c3018c5305ed01ce003828100a10056039804b0016035c09a800100ce010c1ed842b0b0e109c00483f3271e167c84c80dd07520052039c2730096001c09a806704f2012c06c80d7026a019c039800b087a331c03f80430d2e1d1a03fc04b0016035c00385d5012e0614100851f0ece3dfc332808c80e7012c06b80d90016001c2ea8073026a019c13c822d033a41140c24073826a012c06b800b198e010c1ed841f0b0e109c004807f002a167c0f7816b2802369200ac04b00ce035c00380728017001c0288281009604d4003805104f217bc2fe808b0086002c00a408b80ba025c379876301d901be04b813480a30294025c13501ba01bc2c2800700960edc24684d50d121954491874b00a2004c140827909d62f2c121405181ba01bc02583b709960144021406f876a001c04781cf0605012e025804d801a04d2025c5ff0be203740b3800704f208140348042805b57c409a4013813a004a012c7530d32547c3da40138026019c1da83b702f60094016810305fa037a016c00d02de00b417e845f025d00b622f80f6804b00340b7830705f606cc22f8b208027019c009809d004a0222009c09d00ce0edc1d5817b001a004c336826f03150036033809d001a0d74044817d005a04f40fe83b702f60eac3aa818b0a3e18b42e0402d813a00341ae808900ce00961da8b6505fe049a006c00d070e1d9c03383ab076a00ac012802d061e46843d98ccf00961b34037808b05c614dc17982ef076e1c0c0f982cb02fe4efc02687d8811700340128067013a0d7404483b5000e273c13e81532be101be012802b005a1864187404b8db222d42b186a90481009603383b5001a1b54016802b004a012c27086190831012e006806707560274016802b06ba009401780890daa06b4003879106de0b54000803904fa3dc43d8867504421ef43fa83b706122bfc6038c0f00962dd2012c6d5039e009430c8229032a0cd4059402d801a001c04e8067076a0d74044802d0daa129c029c0532be100b604e835d001a001c016400d815e024c033800d0cf61a0c15885670ece2c34045400d801a02bc049809d00ce0ed41db876706ba0f2413e815310de02240f4806f165a2c34584406f8ace1884ae5806f059a57c2006c043015e024c08786d101e6055c4f1800d109d055e0578093021e1b2c36885950ace186c0af81710b122314806408b965a1b84045829902ad043e015873881e700ac04980670f6603cc0878589061d03ce04980af00ce1ecc07986d10356010c46583c903ce15aa057c73b0e8a02bc2c682f2835712a42708619008502be9288093015e12a447e8042815f02bc0d5809300ce38841da865704b61a3c2c4802b02a609f414f40af8356024c32b806725960a6414a80af0e0506ae1db8066812726e447b8067076a0eac3b381ad0792176c0f482f301262422063c48305d2176a01fc18111c100ceae1811c805f00cc01f802e800b0014063409f800a20ba010c021013d0696002823683470014119406580420192039c00500e5020600280808073001401c4019800a00620d0c005036d067600281aa831300140c44199800a0af2098c0050261065e00281c0832700140cc4191800a0c92075c02101d5063e0029488831b001422340ed804203b20c5c00511c903ce01080f2830b00140f64181800a089a0bec005122505ee002882a82f300141454173800a10220b8c0210e4105be002881682d700843b941678042187a0b2c0052675058e010887c82bf00844c74157804225aa0aac00513c9053600291dc82970014422413f8042114209bc005148d04be0028a4c825b00145494129800a29a2093c00514a5048e0028a8482430014547411d800a28f208dc005151904660028aac822b0014540410d800a29ba084c0051485040e0028a568203001453e40ff800a2a7207ec005148903ee0028a5081f3001451d40f7800a28fa07ac005153503be0028a8681cf001452440e5800a293a070c00514f5037e0028a6281ab001451c40cf800a2b32066c005154503260028ace816300145254021800a008203fc58900fd025633180950161031e0d5866d03d903169d982788183017c05fc00524d902ee04e8088816f1624254868c816702dc86a90cf07fa38c2055c1bb10e5029e2c4823e810b15dc0424005800a04d204fc19b100e2fcc0f39344813b035c32040999b82002405d8de0811b0c0c0478129017d002e035800a80ff08fc03f408387b6002203fc3db000e00241ab407d89ce1caa02bc581025d01561ce8f6c80532304169829b2961002ea2c8082800b001401481190192000404d800b1a9e3e547cb80e1016616bc88b917109d618741be84d680a705a44af4029819e014c066800b000215fc086806700fa01fc6a780d50ea208343fc80c9013602ac060802900aa0abc27580152be9015606c81f91af60614a008ed680a7002c06781fa8097057c54c40418bf2122c4364005819e04640628399001200c407a82ab008a00142138007013e161c41a841f018e11dc02580410672445a020c2ab018a00c40048005084e161c20f839901ea027c0638045106a11dc0258467008220b2025ce951ff23fcc0298ff52a1e3fda020c0c50732002407a8031000a) (q (ReplayFast.packedGroup 6 0x50ac03a83b5284a216c5cd81e724420de409e952b194e1fdc00b880702c23282031c0a9016202e2000c27300c6082c009804f284a0002031c00b00c61d5437681730126040c00096db002e342c42e885910be1e6c406878d013213845c98075049205843fb832f067a0504b529433065216fc0ee82910f9d0266009804f00020e2c8898373161a2e2a049d54d0015018e139809b076a5534049400b801602a4644400b8016018c645400b800a1d7c055800b07722e32005c12d00160edc618406380c62e341da82731861018e09680990a3e273442d9221162e4ddc09e81dd03b60c6403140b9800232b2058c0a9076e02c2054c00101722c94054800101721d6c1038013009e37ac42e80c3070a210c64040c38186000405c83b51736031e09e83810109030e05c8001017f09cc61f40b9876e004c02780b907020ee405f813d010a0e141398186817f09cc06c400b8132002c64240b9876e02e2054c00101fe09cc1db8100800300040548273020102a600080f500420ed422f8102800302a41da8001016309cc61e4001800202a410380b1017e0e0441b40bf876a02e61398b008163045c05e4001815200041da80ea8003342c42e88930b5e02a4000866d0d8a0e041da80da815302a45cc80930b5e19b456b838107e102a605493372a9a02c461e83ab191102c699b845f01720eac58040a9816202a2009c245002502e6aa68b168163117c05e4013802604d2042d11300123d0a027c27317b20edc5fd804f16ca55341d58bee809f09cc1da8bd88067026c064804f0065002609a800900ce06441c2838b01be04d4004806703220e2c1c28073029603c404b827313fa02fc2c5804f043a00840678eec8013001400483b5111a129c21c4009801204d2036c08500d901e603b8079004102be1998e34810b0be41fb40538d72014a025c3ff103d00f601e80b88093019c0244021815e008406a83b701f655341d5810880430464063802101ee03942d78947023d0086063888111260084072866d0b5e0e443998941023d0086443881910c203e40ec820b018e1d74002853d0a22146c28a81370162066c01080e725c203f402584110186021207cc127018e089442e885f1126220c07b80e50cda16bc45b8737072103de3828127018e0ed408e80f718fe426407c41278002047e1da811c82330ee407d40af84e60472013c67108ee1ae4013868b09da45d2013c11f0ce20ee406a80af1a162174449811915b202bc06a83b701b200040138cfd15ae16c4b2a8ad2823f1ae423b81490352054c2768f6882330dd43bc411385fe18343f681e10b2d043e342867d0cbd034e0328250819b0edc1dc80d880974c1c3a2852d03364c542089345033e012a042c08503a5012e025813f089902ae032813a810b14244db843680a716d404e404984e60332007c27301350026069800e800704d41cc8421085210ac0008009095212ac2488963010a05a40248da50732108421580531ec63bfc7b78f670e160fb4278800280a7108419f91b11fe63fd405589028093458c7ff918102da3dc2004c049235610ac1ed85890012014c1ed8009084210a40088321036a53b207bc0fb0bba031a079d1131e8603c61dc91c90046054a04ec07b0175004604e801081db02740ad40eb813a051a04dc09d0135037e04e8188816b027405a40dd813a04c206dc09d032d035e04e8192819f027444840cd813a0b6a064c09d0309031e04e812e8183027408c40bd813a2c82059c09d16b902be04e8ae48153027465440a5813a033a051c09d0199028604e80c8813302746434093813a2e5a047c09d17a5020604e8caa80e701cc0a98073248a12d40b2870680e749141da8073215501f613680da80e70274033815d21320e140c44047813a0202011c09d00e6008c002852f008e1d7c1c3808100fa02b2023c073008e04d2039c023011e16ec03381a50501008e04783b90956008c11881650501008e04e808f095614bc0028d81075e1d8c0118072811f0014297808f1fc6052c21c408f812604ac8fd808e81270ee4048808f02f2006c33095a2812302740408134811f0014297843880e702044124047813a02f200ac0e90145003e0078151029600140c08015011e060a00ac135055604e404c8091002a491414080732782004c23082952a460cb4873401580120f6c09a94a1008e07348d480150b31024600483db0272026409a94a107fe39a447480a900e6188c92280150111023e06984a6807b0be401e9012811b038c0d0408b8056390a044c001022501fe03f8e432106441c7e6825f000a4424315809d011209e400090170086444c0608623018a3d0c26185e30f7a21d43dc88411e86440c08f91090c563f3400086ff0a8e51842a587050d72116423b868b163901fe0d28e4280e70a0413680ba80cb01cc032807f076e083a03fc38b009901ce1d380730269019603f83a70e8a01fca2c8065008501fe071867f0d02494403283e1008501963af85df2a9e22940324073876e025a01cc09d007101c62c484a90d1d01a600283768043138401040658cfe0192031c20301210146050801a809707bc075402985a6031c0144015806217e42f4847f0c71002e28b9332800b012c0038015000a04d403382792766075c03480dc800b0054028804b01ae002c663806301e2050c09a80d70002) (ReplayFast.packedGroup 6 0x400980090e0e1ce44db828f173a02ec04e806900cd004e001800b002e000401a80128023005c00080670c660272005c0170002002c0048a83005601f2005c0170002000c136809d00d9000e01580018006000400480190e71000e00180010032002400e82810e0e26dc334807900c601d420782468007000400c827a800300a4000800300650006014801b000a04d4034801705a6007c356802d008609ec040807f005e4ecc2d1801502ee19a400891d71d0a0104000800a80875164019401f8036007ca7640298036001409a8017008601ac02f827503020554360802929da0f140ac401b8502063414081a5000a09e409a801701d20b4c0218033086610e406285a31c423a14208923f09a2133c00d81a702ea0e9415983c703f100a613a8017009d007e0028028802f01341c5805d000a016c0258017050201940d2862b0032444c88693b3099223f400f801080bb017403783ab0502060400c8323020901761d58005002e0a040a6805d031a01c416985590aa2173c1708082806b08d41c64029878a0f0c1d58029070a00d200bc279002d0006087800081070b5425f401f803e113a040c01f024901fe00f870880f311840004075838a0002038c2d5121501beb2a800080d7007c0c14069803e571a033c01f1f71019600f8fd680c70b940004061803e3ed202dc01f1fb1016600f8ef480af007c7db4055803e37ba025c01f1f59011600f8dfc80830a54000403f85e2000201ec01f068500ce00f8ff68063007c06b8dd5016604f4047402f803e3bfc7fa847d1ff1007e0178033007e00f400f803100e6010412e825f125501060188073007a00244124031807e00c412e825f008900c601e801f006225b41328256807f00bc009403b80f2004a017c01f005e0a02018c03d0d5d00be0178031001201cc01e8920806300bc01e8054802b001c36a8679002a00ea017c01f008200bc0048706805f010400f85b7048a012c01f8273003e00bc41687bd10ea1f044118031000e00f4031923f00b203b44ea83ff00ad016600383b70596530402d847706660224030404b848a007c020802f0b6e15dc003803d009642ac18782dd05aa1f54185404b8062001c91f84388083020c02c83c5003e16dc01e8065005a162435680410842012c02383b5076e248c0b180b509f901062c4801f0b6e09ec003804b008e03a41db8040809700f42de403f807e00f40254065807a1e52031c009003e00f438d83ff0e99018601e871b13aa0954789405b803e00bc2bb803d00c20ffc02d4061807a1c6c4ea82552091016e6ec8e37090e0f7202cc009000e0914001850f04e6007c8c8882d0f7a21d401e90fb051a02b47b8862b066a39ec115866d0a8d015e01e801f1bcd011601e801f1d91010629b8688807f00f400f80af1bc500f601b801f05020da413d83c507860bac1d58090807701c403280b6806f0e64009403586b2005a019c01f04da004a018c01f026a00c412e825f122900c600f8273006201042cc400d801a027200fc019003d00b608380651195007e00f8033006a00f4a2c87dd0c66007c01a9459006600f401b85bd29c201140028273007600b405d809b04ea0b2c11d8ab5000100ee2bb8633003e00d4a2c8033007a00dc2de842104e60ccc2f180690f7a03b43158875059647a4a5c904a806f007c01a8033007a51643ee801f006a5164019803d007e00ec0348e81006e015c6af403b8076007c01a8033007a5164139863300d215f42f1805500af1ef443a857d003e00d4019803d007e07c400280ed0c561bfc44e85b90c6608f4485403fa8b216f201ec0a7069e00fa01ac033000a18cc02b80351f0602b414680ed0c5602ec13a90fb1ee20cd4785803d1cf60b2c1258712807b09cc319897504561ef43368a1a806b007c01e86b3006606040a6818f00b6016401a85530cc20f8425d85250216011a01ec01f006606040c7805b0712023201ac3c3029d00ce0d2801f803e055402f8042803f00d407183a10066007c00c803d008e013e0a68005076e248c651890b199e553c021403d84e618cc38d85bd2ad2166201ac01f0032001404a803d006a03b40274035831a006400f83b7007a001404a857d006605343198273006a08840308ca3009e242c315823c80c31ae4a30804e807b230c19683391e3900ce00f801929d9007e0c08633002600f44708385031a18cc0098181007a2384a9093b92a0e0e7c00f8019000a09cc47380630d1611dc2cc803300c1018e3b3806f095d0186035807f06723c8201ec019030218cc009803d078a0e143d38323075601ba01ec2f9000a18cc139806b1e8601fc19f81f52246444c2cc803d163a1ae4222403d8f2209cc31982f91e86178c19f803d0b765184893404f90e220e200bcb9d0027013c0158017002604d403383ab00c201d40cc80e12a9a0432030c00511d202ea027c273002e0ed41274017877209cc05d875d00260edc033812901b204f4030401384e60824575400f9a162184089400b814a028c05083e50181000600083af075602fc005800107560eb45808ad7017a4cdc010400b80020eac043400180160004139800f16022c941da954d15ad003e1db8b00800300040098081076e003a009c013009e018c1c580050002002c3ae8273002e034c06685110221005e03182730eba004c02780ff187e))) (q (ReplayFast.packedGroup 4 0x224c0078013004e00641a9800d0ef1003e0208001008e1d74126400d8cca008a000c04104e6001c0048d0b001e217403787fd005600a41dc83af0002013c0178023027a1994019803c800f0104139838b213200bc0048005001e342c037885b244200540038133075e00e427c800c802b0104139875d0ece0014ad58379002e02ac00a40098082002400295f500c2002600483850716081c112885d112609cc00f8040801309cc020805300de081c112885d1126002400fc02901a200d2004c27300121c1484c9425005e01440f4851f005a007c01f80310746159a016c273001216ec02c8057094a00b2029c00f008309cc0204001800207aa028c001077501260008048808f0004023404f800203ca011c0010045012e00081a2808b000404f40438002032a020c001013500ee0008086806b000406e403380022122018c00100a100be00080d8805b0004b83402b8002162a014c00109ad007e0008096803b0004091401b8002048200cc0011605005e0008c4e802b0004624401380022c42008c001023500360008b048017000408a400780022c4a001c0ef0003000c000802b00760112001c0170002001c006826b04d2022c00180730056014c03d83b50061001e00b800100ce027403d8053014a01dc00880548007000c0058007002e) (q (ReplayFast.packedGroup 2 0x104139800100420014008804b070a01bc1e0860d0702031c042802f028a0ee495083ad003a006c39d800b05ae1bb40228025296a000a002c04d000e01041399099005e0e2c00080210eba001406983af0a220444005400784e60004010803b0035000601b804104e6001c004800106de0e14685804310ba) (ReplayFast.packedGroup 0 0x50092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40300 : (runProg 6 (evenMask 217) (s40300,get4 s40300 0) p40300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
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
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4505 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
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
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h36 h40 h44 h48 h76 h82 h88 h90 h94 h96 h100 h102 h104 h112 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s40300 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R Z7282 u82 82),(R u1 Z3 1)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4510,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),Z5241,(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R u102 Z2799 102),(R Z6763 u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z188 u76 76),Z3828,(R Z7500 u88 88),(R Z188 u76 76)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z4787,(R (R (R Z1022 u82 82) u88 88) u116 116),(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨Z2145,Z5442,Z2145,Z2145⟩,⟨Z3003,(R Z6896 u44 44),Z3003,Z3003⟩⟩,⟨⟨Z374,(R Z4062 u76 76),(R (R Z7645 u40 40) u104 104),Z374⟩,⟨Z1194,(R Z4937 u76 76),Z1194,Z1194⟩,⟨(R Z2321 u47 47),Z5868,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u127 Z3166 127),(R (R Z7048 u44 44) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4246,(R (R Z7832 u40 40) u104 104),(R Z590 u44 44)⟩,⟨(R u26 Z1410 26),Z5082,(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u49 Z2550 49),Z6416,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3375,(R Z7170 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,(R (R Z7336 u40 40) u104 104),(R u65 Z29 65)⟩,⟨Z887,Z4686,Z887,Z887⟩,⟨(R u102 Z1957 102),Z5301,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2852 127),(R Z6797 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3873,(R (R Z7534 u44 44) u88 88),(R u65 Z227 65)⟩,⟨Z1070,Z4833,Z1070,Z1070⟩,⟨Z2172,Z5498,Z2172,Z2172⟩,⟨(R u63 Z3036 63),Z6930,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4111 u76 76),(R Z7680 u44 44),(R u1 Z424 1)⟩,⟨Z1280,(R Z4963 u76 76),Z1280,Z1280⟩,⟨Z2367,Z6028,Z2367,Z2367⟩,⟨(R u94 Z3219 94),(R Z7085 u88 88),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u79 Z658 79),Z4294,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u94 Z1481 94),Z5120,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2635 113),Z6572,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3445,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,(R (R Z7406 u44 44) u88 88),(R u65 Z62 65)⟩,⟨Z967,(R Z4738 u76 76),Z967,Z967⟩,⟨Z2015,Z5340,Z2015,Z2015⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6820,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u102 Z277 102),Z3911,(R Z7563 u88 88),(R u102 Z277 102)⟩,⟨(R Z1097 u30 30),Z4891,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2188,Z5640,Z2188,Z2188⟩,⟨Z3093,(R Z6968 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u26 Z473 26),Z4138,(R Z7762 u44 44),(R u26 Z473 26)⟩,⟨(R (R u26 Z1309 26) u30 30),(R Z5029 u76 76),(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R Z6172 u82 82),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u127 Z3251 127),Z7108,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4346,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5175,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2717 49),(R Z6676 u44 44),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3495,(R Z7217 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R (R Z7461 u40 40) u104 104),(R u65 Z126 65)⟩,⟨Z984,Z4763,Z984,Z984⟩,⟨Z2113,Z5400,Z2113,Z2113⟩,⟨(R u113 Z2958 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4004,(R (R Z7612 u40 40) u104 104),(R u79 Z328 79)⟩,⟨Z1154,(R Z4915 u76 76),Z1154,Z1154⟩,⟨Z2271,Z5706,Z2271,Z2271⟩,⟨(R Z3122 u116 116),(R (R (R Z7019 u40 40) u104 104) u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z519 15),Z4188,(R (R Z7801 u40 40) u104 104),(R u15 Z519 15)⟩,⟨Z1376,(R Z5056 u76 76),Z1376,Z1376⟩,⟨(R u113 Z2534 113),Z6260,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),Z7144,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4462,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1762 u100 100),Z5201,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2776 u38 38),(R (R Z6741 u40 40) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3531,(R (R Z7252 u44 44) u82 82),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3578,(R (R Z7286 u44 44) u82 82),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),Z4638,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1886,Z5251,Z1886,Z1886⟩,⟨(R u63 Z2811 63),(R (R Z6772 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3832,(R Z7508 u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z1031,Z4794,Z1031,Z1031⟩,⟨Z2155,Z5452,Z2155,Z2155⟩,⟨(R Z3013 u90 90),(R Z6901 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4074 u76 76),Z7650,(R Z378 u40 40)⟩,⟨(R Z1203 u32 32),(R Z4945 u76 76),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2343,(R Z5964 u82 82),Z2343,Z2343⟩,⟨Z3189,(R Z7054 u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z620 15),Z4254,(R (R Z7846 u44 44) u116 116),(R u15 Z620 15)⟩,⟨Z1429,Z5087,Z1429,Z1429⟩,⟨(R u113 Z2575 113),Z6460,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3393,(R (R Z7174 u82 82) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3654,(R (R Z7363 u40 40) u104 104),(R u65 Z34 65)⟩,⟨Z940,Z4706,Z940,Z940⟩,⟨(R u102 Z1968 102),Z5310,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2866,(R (R Z6803 u88 88) u116 116),Z2866,Z2866⟩⟩,⟨⟨Z244,Z3877,(R (R (R Z7546 u40 40) u88 88) u104 104),Z244⟩,⟨Z1075,Z4842,Z1075,Z1075⟩,⟨Z2176,Z5506,Z2176,Z2176⟩,⟨(R u127 Z3050 127),(R (R Z6939 u40 40) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4117 u76 76),Z7687,(R u65 Z440 65)⟩,⟨(R Z1286 u90 90),(R Z4983 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2381,(R (R Z6076 u40 40) u104 104),Z2381,Z2381⟩,⟨(R u94 Z3223 94),(R Z7091 u88 88),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z671,Z4304,Z671,Z671⟩,⟨(R Z1499 u95 95),Z5125,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u36 Z2657 36),Z6596,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3455,(R Z7201 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,Z7413,(R u65 Z68 65)⟩,⟨Z972,(R Z4745 u76 76),Z972,Z972⟩,⟨(R Z2027 u104 104),Z5347,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2912,(R Z6826 u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u102 Z286 102),(R Z3976 u76 76),(R (R Z7571 u40 40) u104 104),(R u102 Z286 102)⟩,⟨(R Z1102 u30 30),Z4896,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2217,Z5650,Z2217,Z2217⟩,⟨(R Z3097 u44 44),Z6980,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u26 Z478 26),Z4158,Z7768,(R u26 Z478 26)⟩,⟨Z1341,(R Z5036 u76 76),Z1341,Z1341⟩,⟨(R u49 Z2514 49),(R Z6188 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),(R Z7115 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u94 Z711 94),Z4358,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z5180,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2732 113),(R Z6714 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3505,(R (R Z7224 u82 82) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3769,(R (R Z7472 u40 40) u104 104),(R u65 Z130 65)⟩,⟨Z988,Z4768,Z988,Z988⟩,⟨Z2121,Z5406,Z2121,Z2121⟩,⟨(R u26 Z2972 26),(R (R Z6867 u40 40) u104 104),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u79 Z340 79),Z4032,(R (R Z7616 u40 40) u104 104),(R u79 Z340 79)⟩,⟨Z1171,(R Z4920 u76 76),Z1171,Z1171⟩,⟨(R (R Z2292 u76 76) u100 100),Z5837,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u63 Z3126 63),(R Z7029 u44 44),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4194,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u79 Z550 79)⟩,⟨(R Z1390 u95 95),Z5061,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u113 Z2538 113),Z6304,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R (R Z7153 u40 40) u44 44) u104 104),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4482,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1772 36),Z5206,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2781,Z6747,Z2781,Z2781⟩,⟨Z3539,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R (R Z7291 u82 82) u116 116),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4648,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1899 102),Z5289,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2834 127),Z6783,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3859,(R Z7522 u88 88),(R u1 Z200 1)⟩,⟨Z1046,Z4800,Z1046,Z1046⟩,⟨Z2164,Z5487,Z2164,Z2164⟩,⟨(R Z3017 u90 90),(R Z6907 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4094 u76 76),Z7666,(R Z400 u88 88)⟩,⟨(R Z1207 u32 32),(R Z4950 u76 76),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2348,Z5984,Z2348,Z2348⟩,⟨(R Z3201 u30 30),Z7070,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z632 15),Z4266,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1468 u30 30),Z5095,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2597 49),Z6492,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3399,(R (R Z7183 u44 44) u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3666,(R (R Z7382 u40 40) u104 104),(R u1 Z38 1)⟩,⟨Z950,Z4726,Z950,Z950⟩,⟨(R (R u102 Z1972 102) u104 104),Z5315,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R Z2880 u40 40),Z6808,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z259,Z3881,(R (R (R Z7550 u40 40) u88 88) u104 104),Z259⟩,⟨Z1080,Z4848,Z1080,Z1080⟩,⟨Z2180,Z5595,Z2180,Z2180⟩,⟨(R u127 Z3061 127),Z6945,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4122,Z7740,(R u65 Z449 65)⟩,⟨(R u26 Z1292 26),(R Z4989 u76 76),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R u102 Z2392 102),Z6120,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3234 63),Z7097,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4308,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u94 Z1534 94),Z5136,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2665,Z6628,Z2665,Z2665⟩,⟨Z3463,(R (R Z7206 u82 82) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,Z7422,(R u1 Z91 1)⟩,⟨Z976,(R Z4750 u76 76),Z976,Z976⟩,⟨Z2084,Z5356,Z2084,Z2084⟩,⟨(R u49 Z2927 49),(R Z6843 u44 44),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3984,(R (R Z7590 u40 40) u104 104),(R u102 Z291 102)⟩,⟨(R u94 Z1122 94),Z4903,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2224,Z5690,Z2224,Z2224⟩,⟨Z3109,Z6999,Z3109,Z3109⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4170,(R (R Z7780 u40 40) u104 104),(R (R Z506 u76 76) u90 90)⟩,⟨Z1362,(R Z5041 u76 76),Z1362,Z1362⟩,⟨(R u113 Z2526 113),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3264,(R (R Z7130 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u94 Z717 94),Z4368,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5186,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6728 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3514,(R Z7232 u82 82),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3794,(R Z7486 u116 116),(R u36 Z156 36)⟩,⟨Z992,Z4777,Z992,Z992⟩,⟨Z2133,Z5415,Z2133,Z2133⟩,⟨(R u26 Z2981 26),(R Z6881 u116 116),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u79 Z346 79),Z4046,(R (R Z7624 u44 44) u116 116),(R u79 Z346 79)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4925 u76 76),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2300,Z5846,Z2300,Z2300⟩,⟨Z3149,(R Z7037 u82 82),Z3149,Z3149⟩⟩,⟨⟨(R u79 Z557 79),Z4208,(R (R (R (R Z7824 u40 40) u44 44) u104 104) u116 116),(R u79 Z557 79)⟩,⟨(R u26 Z1396 26),Z5070,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2542 49),Z6348,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3323,(R (R Z7157 u40 40) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z750 79),Z4492,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1813 u100 100),Z5215,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2789 102),(R Z6751 u82 82),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3545,(R Z7264 u82 82),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R (R Z7317 u88 88) u116 116),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4668,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,Z5295,Z1911,Z1911⟩,⟨(R u127 Z2846 127),Z6791,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3863,(R Z7527 u88 88),(R u1 Z213 1)⟩,⟨Z1053,Z4810,Z1053,Z1053⟩,⟨Z2168,Z5492,Z2168,Z2168⟩,⟨(R u63 Z3024 63),(R (R Z6914 u82 82) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4100 u76 76),(R (R Z7671 u40 40) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1239 26),(R Z4958 u76 76),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2358,(R (R Z6004 u40 40) u104 104),Z2358,Z2358⟩,⟨(R u94 Z3213 94),Z7080,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z646 79),Z4286,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1473,Z5100,Z1473,Z1473⟩,⟨(R u49 Z2610 49),Z6548,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3433,(R Z7189 u82 82),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3683,Z7397,(R u1 Z42 1)⟩,⟨Z961,(R Z4733 u76 76),Z961,Z961⟩,⟨(R (R u102 Z1976 102) u104 104),Z5322,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z2884 u40 40),(R Z6815 u116 116),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R Z271 u38 38),Z3886,(R (R Z7557 u44 44) u88 88),(R Z271 u38 38)⟩,⟨Z1088,Z4884,Z1088,Z1088⟩,⟨Z2184,Z5633,Z2184,Z2184⟩,⟨Z3071,(R (R Z6956 u88 88) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z459,Z4127,(R (R Z7752 u40 40) u104 104),Z459⟩,⟨(R u26 Z1302 26),(R Z4997 u76 76),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6144 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7102 u44 44),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R Z696 u30 30),Z4320,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z5170,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨Z2700,(R (R Z6648 u40 40) u104 104),Z2700,Z2700⟩,⟨Z3488,(R (R (R Z7212 u82 82) u88 88) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R Z7450 u116 116),(R u65 Z115 65)⟩,⟨Z980,Z4755,Z980,Z980⟩,⟨Z2107,Z5361,Z2107,Z2107⟩,⟨(R u113 Z2946 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3992,Z7596,(R u15 Z302 15)⟩,⟨Z1135,(R Z4908 u76 76),Z1135,Z1135⟩,⟨Z2237,Z5697,Z2237,Z2237⟩,⟨(R Z3118 u116 116),(R (R Z7009 u40 40) u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4182,(R Z7794 u116 116),(R (R Z511 u76 76) u90 90)⟩,⟨Z1369,(R Z5049 u76 76),Z1369,Z1369⟩,⟨(R u113 Z2530 113),(R Z6232 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3269 63),Z7136,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4444,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5193,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2762,Z6735,Z2762,Z2762⟩,⟨Z3525,(R Z7236 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3817,(R (R (R Z7494 u40 40) u88 88) u104 104),(R u36 Z161 36)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z4782,(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2141,Z5436,Z2141,Z2141⟩,⟨Z2992,(R Z6887 u88 88),Z2992,Z2992⟩⟩,⟨⟨Z356,(R Z4054 u76 76),Z7628,Z356⟩,⟨Z1186,(R Z4932 u76 76),Z1186,Z1186⟩,⟨Z2312,Z5860,Z2312,Z2312⟩,⟨(R u127 Z3154 127),(R Z7041 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z586,Z4241,(R (R Z7828 u40 40) u104 104),Z586⟩,⟨Z1403,Z5075,Z1403,Z1403⟩,⟨(R u49 Z2546 49),(R (R Z6384 u44 44) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,(R (R Z7164 u44 44) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4505,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u36 Z1821 36),Z5220,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u102 Z2793 102),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3551,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,(R (R Z7283 u44 44) u82 82),(R u1 Z4 1)⟩,⟨(R u15 Z763 15),Z4512,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),Z5244,(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨Z2801,(R Z6765 u88 88),Z2801,Z2801⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3829,(R Z7502 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨Z1023,Z4791,Z1023,Z1023⟩,⟨Z2146,Z5447,Z2146,Z2146⟩,⟨Z3005,(R Z6898 u116 116),Z3005,Z3005⟩⟩,⟨⟨(R Z375 u40 40),(R Z4064 u76 76),Z7646,(R Z375 u40 40)⟩,⟨Z1195,(R Z4939 u76 76),Z1195,Z1195⟩,⟨Z2326,Z5872,Z2326,Z2326⟩,⟨Z3175,(R (R Z7050 u82 82) u116 116),Z3175,Z3175⟩⟩,⟨⟨(R Z591 u44 44),Z4248,(R Z7836 u44 44),(R Z591 u44 44)⟩,⟨Z1414,Z5083,Z1414,Z1414⟩,⟨(R u49 Z2551 49),(R Z6432 u44 44),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3378,(R Z7171 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3639,(R Z7340 u116 116),(R u65 Z30 65)⟩,⟨Z917,Z4688,Z917,Z917⟩,⟨(R u102 Z1958 102),Z5304,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2855,(R (R (R Z6799 u40 40) u88 88) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z232 65),Z3874,(R (R Z7536 u88 88) u116 116),(R u65 Z232 65)⟩,⟨Z1071,Z4835,Z1071,Z1071⟩,⟨Z2173,Z5500,Z2173,Z2173⟩,⟨(R u63 Z3037 63),(R Z6932 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4112 u76 76),Z7684,(R u1 Z426 1)⟩,⟨(R Z1282 u90 90),(R Z4964 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2373 u38 38),Z6040,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3220,(R (R (R Z7088 u40 40) u88 88) u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z659 79),Z4296,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 Z1482 94),Z5121,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2636 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,(R (R Z7197 u44 44) u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3701,(R (R Z7408 u88 88) u116 116),(R u65 Z63 65)⟩,⟨Z969,(R Z4739 u76 76),Z969,Z969⟩,⟨Z2016,Z5344,Z2016,Z2016⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6822 u40 40) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z282 102),Z3927,(R (R Z7564 u88 88) u116 116),(R u102 Z282 102)⟩,⟨(R Z1098 u30 30),Z4892,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2189,Z5644,Z2189,Z2189⟩,⟨(R Z3094 u44 44),Z6969,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z474,Z4140,Z7765,Z474⟩,⟨(R (R u26 Z1310 26) u30 30),(R Z5033 u76 76),(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z6176 u82 82),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3253 127),(R (R Z7111 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4348,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u96 (R u94 Z1644 94) 96),Z5176,(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u49 Z2719 49),(R Z6684 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3496,(R Z7218 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R (R (R Z7469 u40 40) u44 44) u104 104),(R u65 Z127 65)⟩,⟨Z985,Z4765,Z985,Z985⟩,⟨Z2115,Z5401,Z2115,Z2115⟩,⟨Z2961,(R (R (R Z6864 u40 40) u44 44) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z331 79),Z4018,(R (R (R Z7613 u40 40) u44 44) u104 104),(R u79 Z331 79)⟩,⟨Z1155,(R Z4916 u76 76),Z1155,Z1155⟩,⟨(R (R Z2289 u100 100) u112 112),Z5707,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R Z3123 u116 116),(R (R Z7020 u40 40) u104 104),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u15 Z524 15),Z4190,(R (R Z7802 u40 40) u104 104),(R u15 Z524 15)⟩,⟨Z1382,Z5057,Z1382,Z1382⟩,⟨(R u113 Z2535 113),Z6264,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R (R Z7145 u40 40) u104 104),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4464,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1765,Z5202,Z1765,Z1765⟩,⟨(R Z2777 u38 38),(R Z6743 u44 44),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3533,(R (R Z7254 u82 82) u116 116),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R (R Z7287 u82 82) u116 116),(R u1 Z18 1)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4642,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1893 u38 38),Z5255,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2814 63),(R Z6774 u44 44),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3847,(R (R Z7509 u88 88) u116 116),(R (R Z193 u76 76) u100 100)⟩,⟨Z1032,Z4796,Z1032,Z1032⟩,⟨Z2156,Z5453,Z2156,Z2156⟩,⟨(R Z3014 u90 90),(R Z6902 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4076 u76 76),Z7651,(R Z379 u40 40)⟩,⟨(R Z1204 u32 32),(R Z4946 u76 76),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2344,Z5968,Z2344,Z2344⟩,⟨Z3194,Z7055,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z621 15),Z4256,(R (R Z7847 u44 44) u116 116),(R u15 Z621 15)⟩,⟨(R u96 Z1438 96),Z5089,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6464,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3394,(R Z7175 u82 82),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z35,Z3656,(R (R (R Z7378 u40 40) u44 44) u104 104),Z35⟩,⟨Z941,Z4708,Z941,Z941⟩,⟨(R u102 Z1969 102),Z5311,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2872,(R Z6804 u88 88),Z2872,Z2872⟩⟩,⟨⟨Z247,Z3878,(R (R (R (R Z7547 u40 40) u44 44) u88 88) u104 104),Z247⟩,⟨Z1076,Z4844,Z1076,Z1076⟩,⟨Z2177,Z5507,Z2177,Z2177⟩,⟨(R u127 Z3051 127),(R Z6941 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4118 u76 76),(R (R Z7734 u40 40) u104 104),(R u65 Z441 65)⟩,⟨Z1287,(R Z4984 u76 76),Z1287,Z1287⟩,⟨(R u102 Z2382 102),Z6100,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3224,(R (R Z7092 u88 88) u116 116),Z3224,Z3224⟩⟩,⟨⟨Z676,Z4305,Z676,Z676⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5126,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u36 Z2659 36),Z6600,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3456,(R (R Z7202 u82 82) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,Z7415,(R u65 Z70 65)⟩,⟨Z973,(R Z4746 u76 76),Z973,Z973⟩,⟨(R Z2028 u104 104),Z5349,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2917 49),Z6828,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z287,Z3978,(R Z7575 u116 116),Z287⟩,⟨(R u94 Z1110 94),Z4897,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2218,Z5651,Z2218,Z2218⟩,⟨Z3100,Z6981,Z3100,Z3100⟩⟩,⟨⟨Z481,Z4164,(R (R (R Z7777 u40 40) u44 44) u104 104),Z481⟩,⟨Z1343,(R Z5037 u76 76),Z1343,Z1343⟩,⟨(R u49 Z2518 49),(R Z6196 u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3258 127),Z7116,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4362,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1659,Z5181,Z1659,Z1659⟩,⟨(R u113 Z2733 113),Z6716,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3506,(R Z7225 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3771,(R (R Z7473 u40 40) u104 104),Z141⟩,⟨Z989,Z4769,Z989,Z989⟩,⟨Z2122,Z5409,Z2122,Z2122⟩,⟨Z2977,(R (R Z6868 u40 40) u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z341 79),Z4038,(R (R Z7617 u40 40) u104 104),(R u79 Z341 79)⟩,⟨Z1174,(R Z4921 u76 76),Z1174,Z1174⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),Z5840,(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3127 63),(R Z7034 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4196,(R (R Z7821 u40 40) u104 104),(R u79 Z551 79)⟩,⟨(R Z1392 u95 95),Z5065,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u113 Z2539 113),Z6312,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3317,(R (R Z7154 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z746 79),Z4486,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1773 36),Z5207,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u102 Z2782 102),(R Z6748 u82 82),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3540,(R (R Z7260 u44 44) u82 82),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R Z7292 u82 82),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4652,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1901 102),Z5290,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2837 127),Z6784,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3860,(R (R (R Z7524 u40 40) u88 88) u104 104),(R u1 Z201 1)⟩,⟨Z1048,Z4801,Z1048,Z1048⟩,⟨Z2165,Z5488,Z2165,Z2165⟩,⟨Z3018,(R Z6908 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z401 u104 104),(R Z4095 u76 76),(R (R (R Z7668 u40 40) u44 44) u104 104),(R Z401 u104 104)⟩,⟨(R Z1208 u32 32),(R Z4951 u76 76),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u48 Z2349 48),Z5992,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3203 u30 30),Z7072,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z634 15),Z4268,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1469 u30 30),Z5096,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2598 49),Z6536,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,(R (R Z7185 u82 82) u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,(R (R Z7389 u44 44) u116 116),(R u1 Z39 1)⟩,⟨Z951,Z4728,Z951,Z951⟩,⟨(R (R u102 Z1973 102) u104 104),Z5319,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2881,Z6809,Z2881,Z2881⟩⟩,⟨⟨Z261,Z3882,(R (R (R Z7551 u40 40) u88 88) u104 104),Z261⟩,⟨Z1082,Z4880,Z1082,Z1082⟩,⟨Z2181,Z5596,Z2181,Z2181⟩,⟨(R u127 Z3062 127),(R Z6947 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4124,(R (R (R Z7749 u40 40) u44 44) u104 104),(R u65 Z450 65)⟩,⟨(R u26 Z1296 26),(R Z4990 u76 76),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u102 Z2394 102),Z6124,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3237 63),Z7098,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z693,Z4310,Z693,Z693⟩,⟨(R u94 Z1535 94),Z5137,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u36 Z2666 36),(R (R (R Z6636 u40 40) u44 44) u104 104),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3464,(R (R (R (R Z7208 u40 40) u82 82) u88 88) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,Z7433,(R u1 Z92 1)⟩,⟨Z977,Z4751,Z977,Z977⟩,⟨Z2095,Z5357,Z2095,Z2095⟩,⟨(R u49 Z2932 49),(R Z6845 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3986,(R Z7592 u44 44),(R u102 Z293 102)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4904 u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2225,Z5691,Z2225,Z2225⟩,⟨Z3110,(R (R Z7002 u40 40) u104 104),Z3110,Z3110⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4178,(R (R Z7781 u40 40) u104 104),(R (R Z508 u76 76) u90 90)⟩,⟨Z1363,(R Z5044 u76 76),Z1363,Z1363⟩,⟨(R u113 Z2527 113),(R Z6212 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3265 63),(R Z7132 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z719,Z4422,Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5190,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2745 113),Z6729,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3517,(R (R Z7233 u44 44) u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z158,Z3810,Z7488,Z158⟩,⟨Z996,Z4778,Z996,Z996⟩,⟨Z2134,Z5416,Z2134,Z2134⟩,⟨(R u26 Z2983 26),(R Z6882 u116 116),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z349,Z4048,(R Z7625 u44 44),Z349⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4929 u76 76),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2302,Z5850,Z2302,Z2302⟩,⟨(R u127 Z3151 127),(R Z7038 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4226,(R (R (R Z7825 u40 40) u44 44) u104 104),(R Z562 u76 76)⟩,⟨(R u26 Z1397 26),Z5071,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u49 Z2543 49),(R Z6372 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R Z7158 u44 44),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z751 79),Z4494,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1814 u100 100),Z5216,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2790,(R Z6752 u82 82),Z2790,Z2790⟩,⟨Z3546,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R Z7319 u88 88),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4672,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,Z5296,Z1923,Z1923⟩,⟨(R u127 Z2847 127),(R Z6793 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,(R (R Z7528 u88 88) u116 116),(R u65 Z221 65)⟩,⟨Z1057,Z4811,Z1057,Z1057⟩,⟨Z2169,Z5493,Z2169,Z2169⟩,⟨(R u63 Z3025 63),(R Z6915 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,(R Z4104 u76 76),(R (R Z7672 u40 40) u104 104),Z406⟩,⟨(R u26 Z1241 26),(R Z4959 u76 76),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u48 Z2360 48),Z6008,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3214,Z7081,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z648 79),Z4288,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 Z1478 94),Z5101,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2632 113),(R Z6552 u44 44),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,(R Z7190 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3684,(R Z7398 u88 88),(R u1 Z43 1)⟩,⟨Z964,(R Z4734 u76 76),Z964,Z964⟩,⟨Z1990,Z5324,Z1990,Z1990⟩,⟨(R Z2885 u40 40),Z6816,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R Z272 u38 38),Z3895,(R (R (R Z7558 u44 44) u88 88) u116 116),(R Z272 u38 38)⟩,⟨Z1089,Z4886,Z1089,Z1089⟩,⟨Z2185,Z5635,Z2185,Z2185⟩,⟨Z3080,(R Z6958 u88 88),Z3080,Z3080⟩⟩,⟨⟨(R u26 Z465 26),Z4128,(R (R Z7753 u40 40) u104 104),(R u26 Z465 26)⟩,⟨(R u26 Z1303 26),(R Z4999 u76 76),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6152 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7104 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4322,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u94 (R Z1551 u90 90) 94),Z5171,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u49 Z2705 49),(R (R Z6649 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3489,(R (R Z7213 u82 82) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R (R Z7454 u40 40) u104 104),(R u65 Z116 65)⟩,⟨Z981,Z4756,Z981,Z981⟩,⟨Z2108,Z5394,Z2108,Z2108⟩,⟨(R u113 Z2947 113),(R Z6851 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3998,(R Z7600 u44 44),(R u15 Z308 15)⟩,⟨Z1150,(R Z4909 u76 76),Z1150,Z1150⟩,⟨Z2238,Z5700,Z2238,Z2238⟩,⟨(R Z3119 u116 116),(R (R Z7016 u40 40) u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z512,Z4183,(R Z7795 u116 116),Z512⟩,⟨Z1370,(R Z5050 u76 76),Z1370,Z1370⟩,⟨(R u113 Z2531 113),Z6244,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7138 u40 40) u104 104),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4452,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1712,Z5195,Z1712,Z1712⟩,⟨Z2764,Z6736,Z2764,Z2764⟩,⟨Z3527,(R Z7237 u82 82),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z162,Z3823,(R (R Z7496 u44 44) u88 88),Z162⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z4783,(R (R (R Z1019 u82 82) u88 88) u116 116),(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨Z2142,Z5438,Z2142,Z2142⟩,⟨Z2994,Z6888,Z2994,Z2994⟩⟩,⟨⟨Z359,(R Z4056 u76 76),(R Z7631 u116 116),Z359⟩,⟨Z1188,(R Z4934 u76 76),Z1188,Z1188⟩,⟨Z2315,Z5862,Z2315,Z2315⟩,⟨(R u127 Z3162 127),(R Z7043 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4242,(R (R Z7829 u40 40) u104 104),(R Z587 u44 44)⟩,⟨Z1404,Z5076,Z1404,Z1404⟩,⟨(R u49 Z2547 49),(R Z6396 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,(R Z7165 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z758,Z4506,Z758,Z758⟩,⟨(R u36 Z1822 36),Z5221,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u102 Z2795 102),(R (R Z6759 u44 44) u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3564,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R (R (R Z7284 u44 44) u82 82) u116 116),(R u1 Z8 1)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4626,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),Z5245,(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨Z2806,Z6766,Z2806,Z2806⟩⟩,⟨⟨(R Z190 u100 100),Z3830,(R (R (R Z7505 u40 40) u88 88) u104 104),(R Z190 u100 100)⟩,⟨Z1025,Z4792,Z1025,Z1025⟩,⟨Z2153,Z5449,Z2153,Z2153⟩,⟨Z3008,Z6899,Z3008,Z3008⟩⟩,⟨⟨(R Z376 u40 40),(R Z4070 u76 76),Z7648,(R Z376 u40 40)⟩,⟨Z1198,(R Z4940 u76 76),Z1198,Z1198⟩,⟨Z2329,(R Z5886 u82 82),Z2329,Z2329⟩,⟨Z3177,(R Z7051 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z618,Z4250,(R (R Z7843 u44 44) u116 116),Z618⟩,⟨(R u96 Z1425 96),Z5085,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u113 Z2572 113),Z6448,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3380,Z7172,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R (R Z7355 u40 40) u104 104),(R u65 Z31 65)⟩,⟨Z922,Z4692,Z922,Z922⟩,⟨(R u102 Z1960 102),Z5305,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2859,(R (R Z6801 u44 44) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R (R (R Z7539 u40 40) u88 88) u104 104),(R u65 Z237 65)⟩,⟨Z1072,Z4836,Z1072,Z1072⟩,⟨Z2174,Z5501,Z2174,Z2174⟩,⟨(R u127 Z3045 127),Z6934,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4114 u76 76),(R Z7685 u116 116),(R u65 Z434 65)⟩,⟨(R Z1283 u90 90),(R Z4965 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u102 Z2379 102),Z6056,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u94 Z3221 94),(R Z7089 u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4302,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1490,Z5122,Z1490,Z1490⟩,⟨(R Z2645 u116 116),Z6580,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3452,(R (R Z7199 u82 82) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3703,(R Z7409 u88 88),(R u65 Z65 65)⟩,⟨Z970,(R Z4743 u76 76),Z970,Z970⟩,⟨(R Z2024 u104 104),Z5345,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6824 u44 44),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u102 Z283 102),Z3971,(R (R Z7565 u88 88) u116 116),(R u102 Z283 102)⟩,⟨(R Z1100 u30 30),Z4893,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2212 u44 44) u47 47),Z5645,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R Z3095 u44 44),(R (R Z6975 u40 40) u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u26 Z475 26),Z4142,(R Z7766 u116 116),(R u26 Z475 26)⟩,⟨(R (R u26 Z1311 26) u30 30),(R Z5034 u76 76),(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R (R Z6180 u82 82) u88 88),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3254 127),Z7112,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z708,Z4350,Z708,Z708⟩,⟨(R u96 (R u94 Z1645 94) 96),Z5177,(R u96 (R u94 Z1645 94) 96),(R u96 (R u94 Z1645 94) 96)⟩,⟨(R u113 Z2727 113),(R Z6688 u44 44),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R (R Z7470 u40 40) u104 104),(R u65 Z128 65)⟩,⟨Z986,Z4766,Z986,Z986⟩,⟨Z2116,Z5402,Z2116,Z2116⟩,⟨Z2965,(R (R Z6865 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z334 79),Z4028,(R (R Z7614 u40 40) u104 104),(R u79 Z334 79)⟩,⟨Z1167,(R Z4918 u76 76),Z1167,Z1167⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),Z5821,(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3124,(R (R Z7021 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z525 15),Z4191,(R (R (R Z7818 u40 40) u44 44) u104 104),(R u15 Z525 15)⟩,⟨(R Z1388 u95 95),Z5058,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u113 Z2536 113),(R Z6276 u44 44),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3295 127),Z7151,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4466,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1770 36),Z5203,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R Z2778 u38 38),(R Z6745 u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3536,(R Z7255 u82 82),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R Z7289 u82 82),(R u65 Z19 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4644,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R Z1894 u38 38),Z5256,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2815 63),(R Z6776 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z194,Z3854,(R Z7510 u88 88),Z194⟩,⟨Z1037,Z4797,Z1037,Z1037⟩,⟨(R Z2159 u44 44),Z5481,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3015 u90 90),(R (R Z6903 u82 82) u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z380,(R Z4090 u76 76),(R (R Z7653 u40 40) u104 104),Z380⟩,⟨Z1205,(R Z4947 u76 76),Z1205,Z1205⟩,⟨Z2345,Z5972,Z2345,Z2345⟩,⟨(R Z3199 u30 30),(R Z7063 u44 44),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z622 15),Z4262,(R Z7848 u44 44),(R u15 Z622 15)⟩,⟨(R (R Z1444 u76 76) u90 90),Z5090,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2594,Z6472,Z2594,Z2594⟩,⟨Z3395,(R Z7176 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3661,(R (R (R Z7380 u40 40) u104 104) u116 116),(R u1 Z36 1)⟩,⟨Z948,Z4722,Z948,Z948⟩,⟨(R u102 Z1970 102),Z5312,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2874,(R Z6805 u88 88),Z2874,Z2874⟩⟩,⟨⟨Z249,Z3879,(R (R (R Z7548 u40 40) u88 88) u104 104),Z249⟩,⟨Z1077,Z4846,Z1077,Z1077⟩,⟨Z2178,Z5508,Z2178,Z2178⟩,⟨(R u127 Z3056 127),(R Z6943 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4119 u76 76),(R Z7736 u44 44),(R u65 Z446 65)⟩,⟨(R u26 Z1290 26),(R Z4985 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u102 Z2383 102),(R Z6104 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3232 63),(R Z7094 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z680,Z4306,Z680,Z680⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5131,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u36 Z2661 36),Z6608,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3458,(R (R Z7203 u82 82) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3721,(R (R Z7416 u40 40) u104 104),(R Z87 u82 82)⟩,⟨Z974,(R Z4748 u76 76),Z974,Z974⟩,⟨Z2029,Z5350,Z2029,Z2029⟩,⟨(R u49 Z2920 49),Z6839,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3980,Z7576,(R u102 Z288 102)⟩,⟨(R u94 Z1111 94),Z4901,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2219,Z5652,Z2219,Z2219⟩,⟨Z3101,(R (R Z6994 u40 40) u104 104),Z3101,Z3101⟩⟩,⟨⟨Z492,Z4166,(R (R Z7778 u40 40) u104 104),Z492⟩,⟨Z1350,(R Z5039 u76 76),Z1350,Z1350⟩,⟨(R u49 Z2524 49),(R Z6200 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),Z7117,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4364,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5184,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2738 113),(R (R Z6724 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3508,(R Z7228 u82 82),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z146,Z3773,(R Z7481 u44 44),Z146⟩,⟨Z990,Z4771,Z990,Z990⟩,⟨Z2125,Z5410,Z2125,Z2125⟩,⟨(R u26 Z2978 26),(R (R Z6875 u44 44) u116 116),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z343 79),Z4042,Z7622,(R u79 Z343 79)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4922 u76 76),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z5844,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨(R u63 Z3128 63),(R Z7035 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4202,(R (R Z7822 u40 40) u104 104),(R u79 Z555 79)⟩,⟨(R Z1393 u95 95),Z5066,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u113 Z2540 113),(R Z6332 u44 44),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z747 79),Z4488,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1782,Z5209,Z1782,Z1782⟩,⟨Z2783,(R Z6749 u82 82),Z2783,Z2783⟩,⟨Z3542,(R (R Z7262 u82 82) u116 116),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R Z7308 u88 88),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4656,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1905 102),Z5292,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2840 127),(R (R Z6786 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3861,(R Z7525 u88 88),(R u1 Z211 1)⟩,⟨Z1051,Z4806,Z1051,Z1051⟩,⟨Z2166,Z5489,Z2166,Z2166⟩,⟨(R u63 Z3019 63),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4096 u76 76),(R (R Z7669 u40 40) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1235,(R Z4953 u76 76),Z1235,Z1235⟩,⟨(R u48 Z2351 48),Z5996,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u94 Z3210 94),(R (R Z7075 u40 40) u104 104),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z643,Z4282,Z643,Z643⟩,⟨(R Z1470 u30 30),Z5097,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2608 49),Z6540,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3420,(R Z7186 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,(R Z7391 u44 44),(R u1 Z40 1)⟩,⟨Z952,Z4730,Z952,Z952⟩,⟨(R (R u102 Z1974 102) u104 104),Z5320,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z2882 u40 40),(R Z6813 u44 44),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R Z269 u38 38),Z3883,(R (R Z7552 u44 44) u88 88),(R Z269 u38 38)⟩,⟨Z1083,Z4881,Z1083,Z1083⟩,⟨Z2182,Z5629,Z2182,Z2182⟩,⟨(R u127 Z3063 127),(R (R (R Z6952 u40 40) u88 88) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4125,(R (R Z7750 u40 40) u104 104),(R u65 Z452 65)⟩,⟨(R u26 Z1297 26),(R Z4994 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R Z2397 u112 112),Z6132,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3238 63),(R (R Z7100 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4312,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u96 (R u94 Z1540 94) 96),Z5165,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u36 Z2667 36),(R (R Z6640 u40 40) u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3465,(R (R (R Z7210 u44 44) u82 82) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3745,Z7444,(R u1 Z103 1)⟩,⟨Z978,Z4752,Z978,Z978⟩,⟨Z2104,Z5358,Z2104,Z2104⟩,⟨(R u113 Z2940 113),Z6846,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z294,Z3988,(R Z7594 u116 116),Z294⟩,⟨Z1129,(R Z4905 u76 76),Z1129,Z1129⟩,⟨Z2235,Z5692,Z2235,Z2235⟩,⟨Z3113,(R Z7004 u44 44),Z3113,Z3113⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4180,(R (R Z7788 u44 44) u116 116),(R (R Z509 u76 76) u90 90)⟩,⟨Z1364,(R Z5045 u76 76),Z1364,Z1364⟩,⟨(R u113 Z2528 113),(R (R Z6216 u44 44) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3266 63),(R Z7134 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4424,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5191,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2753,(R Z6731 u82 82),Z2753,Z2753⟩,⟨Z3521,(R Z7234 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3813,(R Z7489 u88 88),(R u36 Z159 36)⟩,⟨Z1004,Z4779,Z1004,Z1004⟩,⟨Z2135,Z5417,Z2135,Z2135⟩,⟨(R u26 Z2984 26),(R Z6884 u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z353,(R Z4050 u76 76),(R Z7626 u44 44),Z353⟩,⟨Z1183,(R Z4930 u76 76),Z1183,Z1183⟩,⟨Z2303,Z5851,Z2303,Z2303⟩,⟨(R u127 Z3152 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z579,Z4228,(R (R (R Z7826 u40 40) u44 44) u104 104),Z579⟩,⟨(R u26 Z1398 26),Z5072,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2544 49),(R (R (R Z6376 u40 40) u88 88) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,Z7162,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z753 79),Z4496,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1815 u100 100),Z5217,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2791 102),(R Z6754 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3547,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R (R Z7325 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4676,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1955 102),Z5297,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2849 127),(R Z6794 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3868,(R Z7530 u88 88),(R u65 Z225 65)⟩,⟨Z1063,Z4812,Z1063,Z1063⟩,⟨Z2170,Z5496,Z2170,Z2170⟩,⟨(R u63 Z3030 63),(R Z6916 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4109 u76 76),Z7677,(R u1 Z411 1)⟩,⟨(R u26 Z1242 26),(R Z4960 u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨(R u48 Z2361 48),(R Z6012 u44 44),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u94 Z3216 94),(R Z7082 u88 88),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z656 79),Z4290,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u94 Z1479 94),Z5115,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2633 113),Z6564,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3436,(R Z7192 u82 82),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,(R Z7399 u88 88),(R u1 Z44 1)⟩,⟨Z965,(R Z4735 u76 76),Z965,Z965⟩,⟨(R (R Z2001 u40 40) u47 47),Z5325,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6817,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R Z273 u38 38),Z3903,(R (R Z7559 u44 44) u88 88),(R Z273 u38 38)⟩,⟨Z1092,Z4887,Z1092,Z1092⟩,⟨Z2186,Z5636,Z2186,Z2186⟩,⟨Z3086,Z6959,Z3086,Z3086⟩⟩,⟨⟨(R u26 Z471 26),Z4130,(R Z7754 u44 44),(R u26 Z471 26)⟩,⟨(R u26 Z1304 26),(R Z5000 u76 76),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),Z6164,(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3249 127),Z7105,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,Z4341,Z702,Z702⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5172,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2706 49),(R (R Z6652 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3491,(R (R Z7214 u82 82) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R Z7458 u116 116),(R u65 Z117 65)⟩,⟨Z982,Z4760,Z982,Z982⟩,⟨Z2110,Z5395,Z2110,Z2110⟩,⟨(R u113 Z2953 113),Z6854,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4000,(R Z7602 u116 116),(R u15 Z309 15)⟩,⟨Z1151,(R Z4913 u76 76),Z1151,Z1151⟩,⟨Z2240,Z5701,Z2240,Z2240⟩,⟨Z3120,(R (R (R Z7017 u40 40) u44 44) u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u15 Z513 15),Z4184,(R (R (R Z7798 u40 40) u44 44) u104 104),(R u15 Z513 15)⟩,⟨Z1371,(R Z5054 u76 76),Z1371,Z1371⟩,⟨(R u113 Z2532 113),Z6248,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7140 u44 44),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4458,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1737 u38 38),Z5196,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2768,Z6738,Z2768,Z2768⟩,⟨Z3528,(R Z7248 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z173,Z3826,(R (R Z7498 u88 88) u116 116),Z173⟩,⟨(R (R Z1020 u82 82) u116 116),Z4784,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,⟨Z2143,Z5440,Z2143,Z2143⟩,⟨Z2997,Z6891,Z2997,Z2997⟩⟩,⟨⟨Z365,(R Z4058 u76 76),Z7632,Z365⟩,⟨Z1189,(R Z4935 u76 76),Z1189,Z1189⟩,⟨(R Z2318 u47 47),Z5866,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3163 127),(R Z7044 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4243,(R (R (R Z7830 u40 40) u104 104) u116 116),(R Z588 u44 44)⟩,⟨(R u26 Z1408 26),Z5080,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u49 Z2548 49),Z6404,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3357,(R Z7166 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z759 15),Z4507,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1828 36),Z5235,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u102 Z2796 102),(R (R Z6761 u82 82) u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3566,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3577,(R (R Z7285 u44 44) u82 82),(R u1 Z9 1)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4628,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1871,Z5246,Z1871,Z1871⟩,⟨(R u63 Z2808 63),Z6767,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3831,(R (R Z7507 u44 44) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1026,Z4793,Z1026,Z1026⟩,⟨Z2154,Z5451,Z2154,Z2154⟩,⟨Z3012,Z6900,Z3012,Z3012⟩⟩,⟨⟨(R Z377 u40 40),(R Z4072 u76 76),(R Z7649 u116 116),(R Z377 u40 40)⟩,⟨Z1201,(R Z4944 u76 76),Z1201,Z1201⟩,⟨Z2342,Z5960,Z2342,Z2342⟩,⟨Z3185,(R Z7052 u82 82),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z619 15),Z4252,(R Z7845 u44 44),(R u15 Z619 15)⟩,⟨(R u96 Z1427 96),Z5086,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u113 Z2573 113),Z6456,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3392,(R Z7173 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3652,Z7360,(R u65 Z32 65)⟩,⟨Z939,Z4704,Z939,Z939⟩,⟨(R u102 Z1967 102),Z5306,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2863,(R Z6802 u88 88),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z239 65),Z3876,(R Z7545 u88 88),(R u65 Z239 65)⟩,⟨Z1074,Z4837,Z1074,Z1074⟩,⟨Z2175,Z5502,Z2175,Z2175⟩,⟨(R u127 Z3049 127),Z6937,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4116 u76 76),(R Z7686 u116 116),(R u65 Z437 65)⟩,⟨(R Z1285 u90 90),(R Z4979 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2380,Z6068,Z2380,Z2380⟩,⟨(R u94 Z3222 94),(R (R Z7090 u44 44) u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z669,Z4303,Z669,Z669⟩,⟨Z1491,Z5124,Z1491,Z1491⟩,⟨(R u36 Z2655 36),(R Z6584 u44 44),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3454,(R Z7200 u82 82),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R Z7410 u88 88),(R u65 Z66 65)⟩,⟨Z971,(R Z4744 u76 76),Z971,Z971⟩,⟨(R Z2025 u104 104),Z5346,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6825,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨Z284,(R Z3974 u76 76),(R Z7566 u88 88),Z284⟩,⟨(R Z1101 u30 30),Z4895,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2214 u44 44) u47 47),Z5646,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R Z3096 u44 44),Z6978,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u26 Z476 26),Z4144,(R Z7767 u116 116),(R u26 Z476 26)⟩,⟨(R (R u26 Z1314 26) u30 30),(R Z5035 u76 76),(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨(R u49 Z2510 49),(R Z6184 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3255 127),(R Z7113 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4352,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u96 (R u94 Z1648 94) 96),Z5178,(R u96 (R u94 Z1648 94) 96),(R u96 (R u94 Z1648 94) 96)⟩,⟨(R u113 Z2731 113),Z6713,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3501,(R (R Z7222 u44 44) u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R (R (R Z7471 u40 40) u104 104) u116 116),(R u65 Z129 65)⟩,⟨Z987,Z4767,Z987,Z987⟩,⟨Z2119,Z5405,Z2119,Z2119⟩,⟨(R u26 Z2969 26),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u79 Z335 79),Z4030,(R (R (R Z7615 u40 40) u104 104) u116 116),(R u79 Z335 79)⟩,⟨Z1168,(R Z4919 u76 76),Z1168,Z1168⟩,⟨(R (R Z2291 u76 76) u112 112),Z5835,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨(R u63 Z3125 63),(R (R Z7028 u44 44) u116 116),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4192,(R (R Z7819 u40 40) u104 104),(R u15 Z531 15)⟩,⟨(R Z1389 u95 95),Z5060,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u113 Z2537 113),Z6292,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7152 u40 40) u104 104),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4468,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1771 36),Z5205,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2779 u38 38),Z6746,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3538,(R Z7256 u82 82),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R (R Z7290 u82 82) u116 116),(R u65 Z20 65)⟩,⟨Z811,Z4646,Z811,Z811⟩,⟨(R Z1896 u38 38),Z5257,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2826 63),Z6777,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3858,(R Z7511 u88 88),(R u1 Z199 1)⟩,⟨Z1038,Z4798,Z1038,Z1038⟩,⟨Z2163,Z5486,Z2163,Z2163⟩,⟨(R Z3016 u90 90),(R Z6905 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z390,(R Z4092 u76 76),(R Z7657 u116 116),Z390⟩,⟨(R Z1206 u32 32),(R Z4949 u76 76),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2347,Z5980,Z2347,Z2347⟩,⟨(R Z3200 u30 30),Z7069,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z630 15),Z4264,(R Z7852 u116 116),(R u15 Z630 15)⟩,⟨Z1447,Z5094,Z1447,Z1447⟩,⟨(R u49 Z2596 49),(R Z6476 u44 44),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3397,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,(R (R Z7381 u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z949,Z4724,Z949,Z949⟩,⟨(R (R u102 Z1971 102) u104 104),Z5314,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2877,Z6806,Z2877,Z2877⟩⟩,⟨⟨Z258,Z3880,(R (R (R (R Z7549 u40 40) u88 88) u104 104) u116 116),Z258⟩,⟨Z1079,Z4847,Z1079,Z1079⟩,⟨Z2179,Z5591,Z2179,Z2179⟩,⟨(R u127 Z3057 127),Z6944,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4120 u76 76),Z7739,(R u65 Z447 65)⟩,⟨(R u26 Z1291 26),(R Z4988 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u102 Z2391 102),Z6112,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3233 63),Z7095,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z689,Z4307,Z689,Z689⟩,⟨(R u96 (R u94 Z1530 94) 96),Z5135,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u36 Z2664 36),(R Z6612 u44 44),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3460,(R (R Z7205 u82 82) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z88,Z3722,(R Z7420 u116 116),Z88⟩,⟨Z975,(R Z4749 u76 76),Z975,Z975⟩,⟨Z2083,Z5351,Z2083,Z2083⟩,⟨(R u49 Z2921 49),(R (R Z6841 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3982,Z7588,(R u102 Z289 102)⟩,⟨Z1112,Z4902,Z1112,Z1112⟩,⟨Z2223,Z5685,Z2223,Z2223⟩,⟨Z3107,(R Z6996 u44 44),Z3107,Z3107⟩⟩,⟨⟨Z503,Z4168,(R (R (R Z7779 u40 40) u104 104) u116 116),Z503⟩,⟨Z1356,(R Z5040 u76 76),Z1356,Z1356⟩,⟨(R u113 Z2525 113),(R Z6204 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7128,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4366,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5185,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6726 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3510,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3774,(R Z7482 u44 44),(R u36 Z150 36)⟩,⟨Z991,Z4772,Z991,Z991⟩,⟨Z2131,Z5411,Z2131,Z2131⟩,⟨(R u26 Z2980 26),(R Z6877 u44 44),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u79 Z344 79),Z4044,(R Z7623 u44 44),(R u79 Z344 79)⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z4924 u76 76),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2295,Z5845,Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z7036,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4206,(R (R (R Z7823 u40 40) u44 44) u104 104),(R u79 Z556 79)⟩,⟨Z1394,Z5067,Z1394,Z1394⟩,⟨Z2541,Z6336,Z2541,Z2541⟩,⟨Z3321,(R (R Z7156 u40 40) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z748 79),Z4490,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1812 u100 100),Z5210,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u102 Z2787 102),(R (R Z6750 u82 82) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3543,(R Z7263 u82 82),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,(R (R (R Z7313 u40 40) u88 88) u104 104),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4662,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1906 102),Z5293,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2841 127),(R Z6790 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3862,(R (R Z7526 u44 44) u88 88),(R u1 Z212 1)⟩,⟨Z1052,Z4808,Z1052,Z1052⟩,⟨Z2167,Z5491,Z2167,Z2167⟩,⟨(R u63 Z3023 63),(R (R Z6912 u44 44) u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4098 u76 76),(R (R (R Z7670 u40 40) u104 104) u116 116),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1236 26),(R Z4954 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u48 Z2352 48),Z6000,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u94 Z3212 94),(R Z7077 u44 44),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z645 79),Z4284,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1471 u30 30),Z5099,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2609 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3432,(R (R Z7188 u82 82) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3680,(R Z7395 u116 116),(R u1 Z41 1)⟩,⟨Z960,Z4732,Z960,Z960⟩,⟨(R u102 Z1975 102),Z5321,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2883 u40 40),Z6814,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R Z270 u38 38),Z3885,(R Z7556 u88 88),(R Z270 u38 38)⟩,⟨Z1086,Z4882,Z1086,Z1086⟩,⟨Z2183,Z5632,Z2183,Z2183⟩,⟨Z3068,(R (R Z6954 u44 44) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z455,Z4126,(R (R (R Z7751 u40 40) u104 104) u116 116),Z455⟩,⟨(R u26 Z1298 26),(R Z4995 u76 76),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6136,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),Z7101,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z695 u30 30),Z4318,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5166,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨Z2669,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2669,Z2669⟩,⟨Z3467,(R (R Z7211 u82 82) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R (R Z7446 u40 40) u104 104),(R u1 Z104 1)⟩,⟨Z979,Z4753,Z979,Z979⟩,⟨Z2105,Z5360,Z2105,Z2105⟩,⟨(R u113 Z2943 113),Z6847,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z300,Z3990,Z7595,Z300⟩,⟨Z1130,(R Z4906 u76 76),Z1130,Z1130⟩,⟨Z2236,Z5696,Z2236,Z2236⟩,⟨Z3116,Z7007,Z3116,Z3116⟩⟩,⟨⟨(R Z510 u90 90),Z4181,(R Z7790 u44 44),(R Z510 u90 90)⟩,⟨Z1366,(R Z5048 u76 76),Z1366,Z1366⟩,⟨(R u113 Z2529 113),(R Z6220 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7135,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4438,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5192,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2755,(R Z6734 u88 88),Z2755,Z2755⟩,⟨Z3524,(R (R Z7235 u82 82) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3816,(R Z7491 u88 88),(R u36 Z160 36)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4781,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2136,Z5431,Z2136,Z2136⟩,⟨Z2986,Z6885,Z2986,Z2986⟩⟩,⟨⟨Z354,(R Z4052 u76 76),(R Z7627 u116 116),Z354⟩,⟨Z1185,(R Z4931 u76 76),Z1185,Z1185⟩,⟨Z2304,Z5852,Z2304,Z2304⟩,⟨(R u127 Z3153 127),(R Z7040 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z582,Z4236,(R (R (R Z7827 u40 40) u104 104) u116 116),Z582⟩,⟨Z1402,Z5073,Z1402,Z1402⟩,⟨(R u49 Z2545 49),(R Z6380 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,(R Z7163 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z755 79),Z4502,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1817,Z5219,Z1817,Z1817⟩,⟨Z2792,(R Z6755 u82 82),Z2792,Z2792⟩,⟨Z3550,(R (R (R (R Z7273 u40 40) u44 44) u82 82) u104 104),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,Z7330,(R u65 Z28 65)⟩,⟨(R u26 Z875 26),Z4684,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u102 Z1956 102),Z5300,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2850 127),(R Z6796 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3869,(R (R (R Z7532 u40 40) u88 88) u104 104),(R u65 Z226 65)⟩,⟨Z1064,Z4831,Z1064,Z1064⟩,⟨Z2171,Z5497,Z2171,Z2171⟩,⟨(R u63 Z3031 63),(R Z6929 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4110 u76 76),(R (R Z7679 u44 44) u116 116),(R u1 Z415 1)⟩,⟨Z1274,(R Z4961 u76 76),Z1274,Z1274⟩,⟨(R u48 Z2364 48),Z6024,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u94 Z3218 94),(R Z7083 u88 88),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z657 79),Z4292,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 Z1480 94),Z5119,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2634 113),Z6568,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3437,(R Z7193 u82 82),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3688,(R (R (R Z7404 u40 40) u88 88) u104 104),(R u1 Z45 1)⟩,⟨Z966,(R Z4736 u76 76),Z966,Z966⟩,⟨(R (R Z2002 u40 40) u47 47),Z5326,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6819,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z275,Z3907,(R (R Z7560 u44 44) u88 88),Z275⟩,⟨Z1095,Z4888,Z1095,Z1095⟩,⟨Z2187,Z5637,Z2187,Z2187⟩,⟨(R Z3092 u44 44),(R (R Z6964 u40 40) u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z472,Z4132,(R (R Z7760 u44 44) u116 116),Z472⟩,⟨(R u26 Z1308 26),(R Z5001 u76 76),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),Z6168,(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3250 127),Z7106,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4343,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5173,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2707 49),(R Z6656 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3493,(R Z7215 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,Z7459,(R u65 Z118 65)⟩,⟨Z983,Z4761,Z983,Z983⟩,⟨Z2112,Z5398,Z2112,Z2112⟩,⟨(R u113 Z2956 113),Z6855,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4002,Z7604,(R u15 Z320 15)⟩,⟨Z1153,(R Z4914 u76 76),Z1153,Z1153⟩,⟨Z2241,Z5705,Z2241,Z2241⟩,⟨(R Z3121 u116 116),(R (R Z7018 u40 40) u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u15 Z518 15),Z4186,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u15 Z518 15)⟩,⟨Z1375,(R Z5055 u76 76),Z1375,Z1375⟩,⟨(R u113 Z2533 113),Z6256,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3291 127),(R Z7142 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4460,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1756 102),Z5200,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2771,Z6739,Z2771,Z2771⟩,⟨Z3530,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z179,Z3827,(R Z7499 u88 88),Z179⟩,⟨(R (R Z1021 u88 88) u116 116),Z4786,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2144,Z5441,Z2144,Z2144⟩,⟨Z3002,(R (R Z6894 u40 40) u104 104),Z3002,Z3002⟩⟩,⟨⟨Z367,(R Z4060 u76 76),Z7643,Z367⟩,⟨Z1192,(R Z4936 u76 76),Z1192,Z1192⟩,⟨(R Z2319 u47 47),Z5867,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3164 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4244,(R (R (R Z7831 u40 40) u104 104) u116 116),(R Z589 u44 44)⟩,⟨(R u26 Z1409 26),Z5081,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u49 Z2549 49),Z6412,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3372,(R Z7167 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z760 15),Z4508,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1834 36),Z5240,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u102 Z2798 102),(R Z6762 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3569,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3569,Z3569⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40300 ok40300)
