import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s21535 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819740897712504856) (lf 57349) (lf 57349)) (node (lf 100617462112403) (lf 138546787287104) (lf 100617462112403) (lf 100617462112403)) (node (lf 9224371956933029609626) (lf 1099000919389798492) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056415)) (node (node (lf 94568470102148) (lf 136347495596056) (lf 94568470102148) (lf 94568470102148)) (node (lf 66524279136281) (lf 74773166522376) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852630117) (lf 9003056017858387312648) (lf 7852630117) (lf 7852630117)) (lf 3227955)) (node (node (lf 84626873552489231146975240) (lf 783720897457799212) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 581699) (lf 909832139229970470) (lf 581699) (lf 581699)) (node (lf 16040943823) (lf 9003056034351061729318) (lf 16040943823) (lf 16040943823)) (lf 3375473)) (node (node (lf 127005875298439) (lf 963869282075672628) (lf 127005875298439) (lf 127005875298439)) (node (lf 50033618231379) (lf 122609640030268) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880247) (lf 127550597431356) (lf 16577880247) (lf 16577880247)) (lf 138549404860480))) (node (node (node (lf 7158066364012550996100) (lf 95663149137944) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3557187605) (lf 138546787287116) (lf 3557187605) (lf 3557187605)) (node (lf 68725987057741) (lf 6272640657369000624136) (lf 68725987057741) (lf 68725987057741)) (lf 8657969217)) (node (node (lf 149535729000456) (lf 774704902110019612) (lf 149535729000456) (lf 149535729000456)) (node (lf 16644513974) (lf 74774039224328) (lf 16644513974) (lf 16644513974)) (node (lf 16577798375) (lf 7453313349478921994260) (lf 16577798375) (lf 16577798375)) (lf 3522881)) (node (node (lf 33537319477269) (lf 981879282807078956) (lf 33537319477269) (lf 33537319477269)) (node (lf 12027736546106338197510) (lf 1099000915765919782) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974505) (lf 9002839868166017318962) (lf 1974505) (lf 1974505)) (lf 3391869)) (node (node (lf 32438747504683) (lf 963869282746941492) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132995625029) (lf 1004423676336767044) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956185273) (lf 8560280157574954451026) (lf 141303956185273) (lf 141303956185273)) (lf 85763786211344))) (node (node (node (lf 4764803079) (lf 100059853537304) (lf 4764803079) (lf 4764803079)) (node (lf 134702591025301) (lf 1080981565829988436) (lf 134702591025301) (lf 134702591025301)) (node (lf 778331) (lf 6789203534629336137736) (lf 778331) (lf 778331)) (lf 3457297)) (node (node (lf 29139004497941) (lf 837755297698627612) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064504349) (lf 882810540257738772) (lf 33539064504349) (lf 33539064504349)) (node (lf 136905372803301) (lf 8117477200926966628372) (lf 136905372803301) (lf 136905372803301)) (lf 3244363)) (node (node (lf 1826977) (lf 1135001672419639340) (lf 1826977) (lf 1826977)) (node (lf 1908873) (lf 1004411580500721714) (lf 1908873) (lf 1908873)) (node (lf 16577880275) (lf 1044936275599523896) (lf 16577880275) (lf 16577880275)) (lf 10939531280)) (node (node (lf 1417261) (lf 100062001266742) (lf 1417261) (lf 1417261)) (node (lf 5839151175) (lf 1044943972181000255) (lf 5839151175) (lf 5839151175)) (lf 16846315707) (lf 85766202163216))) (node (node (node (lf 1138699) (lf 131948912050200) (lf 1138699) (lf 1138699)) (node (lf 135801968418967) (lf 1135039055815114848) (lf 135801968418967) (lf 135801968418967)) (node (lf 1990885) (lf 945830694041911304) (lf 1990885) (lf 1990885)) (lf 3227941)) (node (node (lf 810733704834072708) (lf 981870486714155036) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 95509714830349899919687724) (lf 81371108990996) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 68727060930605) (lf 7231952430489609371686) (lf 68727060930605) (lf 68727060930605)) (lf 3277149)) (node (node (lf 4362346513) (lf 963865984212058158) (lf 4362346513) (lf 4362346513)) (node (lf 51132458688581) (lf 945857083193573432) (lf 51132458688581) (lf 51132458688581)) (node (lf 136905641205941) (lf 1044936275868319800) (lf 136905641205941) (lf 136905641205941)) (lf 981880387217866798)) (node (node (lf 131403384938639) (lf 9298122885732774887482) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510256153) (lf 990907373118521426) (lf 6510256153) (lf 6510256153)) (lf 140754468946164) (lf 5100797968)))) (node (node (node (node (lf 155655) (lf 85767544340504) (lf 155655) (lf 155655)) (node (lf 6863008549520194945170) (lf 136347495694400) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332555817037) (lf 1099005860212703327) (lf 53332555817037) (lf 53332555817037)) (lf 2023615)) (node (node (lf 5301739535) (lf 1080981565829988376) (lf 5301739535) (lf 5301739535)) (node (lf 3825639449) (lf 891787499385962504) (lf 3825639449) (lf 3825639449)) (node (lf 958565) (lf 8560036929110215540756) (lf 958565) (lf 958565)) (lf 3424567)) (node (node (lf 10537361555) (lf 810742495222071340) (lf 10537361555) (lf 10537361555)) (node (lf 1630403) (lf 945847187588923430) (lf 1630403) (lf 1630403)) (node (lf 16040714415) (lf 1044928579018129450) (lf 16040714415) (lf 16040714415)) (lf 3506545)) (node (node (lf 1035927981061849222) (lf 98961684267060) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102158438020455122562727954) (lf 127558314950716) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2039929) (lf 8560235113882099269700) (lf 2039929) (lf 2039929)) (lf 113260637192270))) (node (node (node (lf 4630585349) (lf 819754091852234776) (lf 4630585349) (lf 4630585349)) (node (lf 33538930286613) (lf 1135026961187029068) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995575837) (lf 7453232278088559411208) (lf 51132995575837) (lf 51132995575837)) (lf 17249018097)) (node (node (lf 5570453523) (lf 6715425576528734748700) (lf 5570453523) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 860278798225293332) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040911015) (lf 828743702544842772) (lf 16040911015) (lf 16040911015)) (lf 3227973)) (node (node (lf 10537361557) (lf 94564443062316) (lf 10537361557) (lf 10537361557)) (node (lf 15503909063) (lf 891806191083634730) (lf 15503909063) (lf 15503909063)) (node (lf 8255348851) (lf 9002893911361545863218) (lf 8255348851) (lf 8255348851)) (lf 3383707)) (node (node (lf 10994736881380184383498) (lf 1080962874132398132) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 64327135158293) (lf 107764958199876) (lf 64327135158293) (lf 64327135158293)) (node (lf 1121531563521933496) (lf 9003056064037875679324) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 4295163920))) (node (node (node (lf 11208302727) (lf 1116992771199516696) (lf 11208302727) (lf 11208302727)) (node (lf 134152566751380) (lf 1135026961187029076) (lf 134152566751380) (lf 134152566751380)) (node (lf 1827031) (lf 828737102253850632) (lf 1827031) (lf 1827031)) (lf 3293461)) (node (node (lf 83417800140907063963435012) (lf 8855274910680699322396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 68723570860061) (lf 1004411578487455764) (lf 68723570860061) (lf 68723570860061)) (node (lf 1117024664621465828) (lf 8560235087493820203028) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3162451)) (node (node (lf 1237135) (lf 9150395804158429397038) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385855918146) (lf 122607492759602) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16309182643) (lf 7748515317645549535288) (lf 16309182643) (lf 16309182643)) (lf 10939269144)) (node (node (lf 7315365933) (lf 963872580610555962) (lf 7315365933) (lf 7315365933)) (node (lf 1108007568553951430) (lf 1098987168514957382) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 9298289549712696230074) (lf 810743593928343568))) (node (node (node (lf 1269899) (lf 117653516156952) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651826838) (lf 105014501302310) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 1098953083654209544) (lf 1990887) (lf 1990887)) (lf 3424553)) (node (node (lf 5838921751) (lf 1134992876326453276) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 860280998456541222) (lf 516155) (lf 516155)) (node (lf 110016824881924623630630956) (lf 828753598149492774) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3408225)) (node (node (lf 1368227) (lf 6863008549512073887796) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 1044936275599810616) (lf 1695823) (lf 1695823)) (node (lf 1135043461982863540) (lf 990899676335603772) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 837769597188259894)) (node (node (lf 16107552940) (lf 9298276008120105762874) (lf 16107552940) (lf 16107552940)) (node (lf 1549291054145634328) (lf 1044957723190165586) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 140754468896988) (lf 138546787123216)))) (node (node (node (node (lf 1138821) (lf 810742494416699416) (lf 1138821) (lf 1138821)) (node (lf 8929061901273685835922) (lf 113255335444556) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605909) (lf 6124985639985762959368) (lf 68725718605909) (lf 68725718605909)) (lf 8658067577)) (node (node (lf 13892706443) (lf 1135026961187029016) (lf 13892706443) (lf 13892706443)) (node (lf 8120705081) (lf 945830694914506760) (lf 8120705081) (lf 8120705081)) (node (lf 16443547845) (lf 9002776801278559600660) (lf 16443547845) (lf 16443547845)) (lf 3178813)) (node (node (lf 12550627475) (lf 9150395803058917769260) (lf 12550627475) (lf 12550627475)) (node (lf 11953940565911115702338) (lf 1004423674323501094) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1657386792662171752) (lf 909820590465564714) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3309941)) (node (node (lf 860199) (lf 1116991671688069172) (lf 860199) (lf 860199)) (node (lf 981902380672499858) (lf 891820484734795844) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121032761) (lf 1044942872938086468) (lf 8121032761) (lf 8121032761)) (lf 981902377450422358))) (node (node (node (lf 1122437) (lf 927840484519739416) (lf 1122437) (lf 1122437)) (node (lf 64325255864341) (lf 1135039055815114828) (lf 64325255864341) (lf 64325255864341)) (node (lf 105181121531399715726983196) (lf 747672312182259720) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 3219847)) (node (node (lf 14161191059) (lf 810733700471226396) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998078618) (lf 1004396185324437524) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076870068535266164902) (lf 1098959680723976212) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162439)) (node (node (lf 14832345237) (lf 94564443127852) (lf 14832345237) (lf 14832345237)) (node (lf 8486466157489704943750) (lf 1098971775352168490) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986896947) (lf 1044932977333436466) (lf 7986896947) (lf 7986896947)) (lf 95668450738192)) (node (node (lf 102815948431499) (lf 9298239976024551850036) (lf 102815948431499) (lf 102815948431499)) (node (lf 7852433477) (lf 1098986069003329604) (lf 7852433477) (lf 7852433477)) (lf 8389615707) (lf 117653515730960))) (node (node (node (lf 11208417415) (lf 981886979388424216) (lf 11208417415) (lf 11208417415)) (node (lf 30239992635415) (lf 1117024657037197396) (lf 30239992635415) (lf 30239992635415)) (node (lf 876645) (lf 7748461248061741924360) (lf 876645) (lf 876645)) (lf 3490073)) (node (node (lf 83418980840616371454885892) (lf 85767544635420) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738221912093) (lf 945837291984273428) (lf 35738221912093) (lf 35738221912093)) (node (lf 7181262891) (lf 9003001981259928535060) (lf 7181262891) (lf 7181262891)) (lf 3342675)) (node (node (lf 8191210140627507527822) (lf 95663149383726) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233317385788735498) (lf 122607895019576) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 112434528969722038816768052) (lf 9002893914660080746552) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 117660831105048)) (node (node (lf 11142328850567594852366) (lf 1135009369000771642) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 1004423676739420234) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 68727329366077) (lf 98961684070416))) (node (node (node (lf 13624270987) (lf 136347495530520) (lf 13624270987) (lf 13624270987)) (node (lf 3825655861) (lf 860278797419986952) (lf 3825655861) (lf 3825655861)) (node (lf 1925315) (lf 882780301003620360) (lf 1925315) (lf 1925315)) (lf 3309867)) (node (node (lf 14429642887) (lf 85768350105628) (lf 14429642887) (lf 14429642887)) (node (lf 1564855) (lf 1004403883113906214) (lf 1564855) (lf 1564855)) (node (lf 110016824881924623227781164) (lf 1098969576328626214) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3539297)) (node (node (lf 1315106070263595012) (lf 837768491032854580) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 13893198023) (lf 1098983324787834936) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 909835981346619452) (lf 8121147479) (lf 8121147479)) (lf 102265520750650)) (node (node (lf 1466419) (lf 136347495530560) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 1098993765584724050) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 115457138689183988937637950) (lf 113256140750864)))) (node (node (node (node (lf 1204359) (lf 94564442800152) (lf 1204359) (lf 1204359)) (node (lf 64325255864371) (lf 119852807913548) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725718605853) (lf 7231790284410349322248) (lf 68725718605853) (lf 68725718605853)) (lf 8658034801)) (node (node (lf 927837190347636870) (lf 1117024657037197336) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 12416630964) (lf 1044909887320481800) (lf 12416630964) (lf 12416630964)) (node (lf 7047274535) (lf 9002812830075578630164) (lf 7047274535) (lf 7047274535)) (lf 3408193)) (node (node (lf 14698373275) (lf 837764092986343468) (lf 14698373275) (lf 14698373275)) (node (lf 125357547602052) (lf 105014501408806) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175194345) (lf 9003056036550084984874) (lf 16175194345) (lf 16175194345)) (lf 3449251)) (node (node (lf 860217) (lf 981883680853753908) (lf 860217) (lf 860217)) (node (lf 6241820755) (lf 945863686705791044) (lf 6241820755) (lf 6241820755)) (node (lf 136905775456441) (lf 8560235117180634153034) (lf 136905775456441) (lf 136905775456441)) (lf 119857706958938))) (node (node (node (lf 1613957) (lf 98962489376792) (lf 1613957) (lf 1613957)) (node (lf 7852171285) (lf 1117005965339394126) (lf 7852171285) (lf 7852171285)) (node (lf 138553297944732) (lf 7231889363602151653384) (lf 138553297944732) (lf 138553297944732)) (lf 3293449)) (node (node (lf 14161240211) (lf 9297969746852769595420) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026797) (lf 828743701672427540) (lf 35738222026797) (lf 35738222026797)) (node (lf 13282196226605860044900) (lf 8560172037099036901396) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293511)) (node (node (lf 188431) (lf 9150548925446248644652) (lf 188431) (lf 188431)) (node (lf 1908935) (lf 122607492366386) (lf 1908935) (lf 1908935)) (node (lf 16577896691) (lf 891813885987225656) (lf 16577896691) (lf 16577896691)) (lf 10939269136)) (node (node (lf 6862972516324592599178) (lf 100061195796534) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132995510293) (lf 945864779774967878) (lf 51132995510293) (lf 51132995510293)) (lf 16980599019) (lf 136347495104528))) (node (node (node (lf 1122313) (lf 5637668888) (lf 1122313) (lf 1122313)) (node (lf 101717107957927) (lf 9150666042126304673878) (lf 101717107957927) (lf 101717107957927)) (node (lf 942187) (lf 9002839845076273135624) (lf 942187) (lf 942187)) (lf 3408159)) (node (node (lf 810733704834072708) (lf 1080949679992602652) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 68723570810925) (lf 1044940126843371540) (lf 68723570810925) (lf 68723570810925)) (node (lf 16846250155) (lf 8560054953404329705510) (lf 16846250155) (lf 16846250155)) (lf 3293529)) (node (node (lf 6509830173) (lf 95663954755630) (lf 6509830173) (lf 6509830173)) (node (lf 981897982089117834) (lf 891813887665029176) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905641320629) (lf 9002956965054864048184) (lf 136905641320629) (lf 136905641320629)) (lf 136352529055768)) (node (node (lf 16040452267) (lf 1135009369000869946) (lf 16040452267) (lf 16040452267)) (node (lf 8120967255) (lf 111057922941002) (lf 8120967255) (lf 8120967255)) (lf 114852675792889672658419772) (lf 1135006070465789968))) (node (node (node (lf 94568470102148) (lf 117653516222488) (lf 94568470102148) (lf 94568470102148)) (node (lf 35737953558553) (lf 860288693024784392) (lf 35737953558553) (lf 35737953558553)) (node (lf 8929278100447367282850) (lf 8560199052099731406856) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457327)) (node (node (lf 1677893641) (lf 1134992876326617116) (lf 1677893641) (lf 1677893641)) (node (lf 96718788228421268288241696) (lf 882796792805621798) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449731119) (lf 9002893904764476096550) (lf 7449731119) (lf 7449731119)) (lf 3211625)) (node (node (lf 30239724199943) (lf 837768493180338228) (lf 30239724199943) (lf 30239724199943)) (node (lf 8781650092016033906830) (lf 107758515421244) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 111057922768956) (lf 16712130791) (lf 16712130791)) (lf 113260637044800)) (node (node (lf 11289920815357227335731) (lf 119852807913536) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 138003542139083) (lf 120953527591004) (lf 138003542139083) (lf 138003542139083)) (lf 2105567) (lf 1117010363385823248))))) (node (node (node (node (node (lf 90117) (lf 837755296490422296) (lf 90117) (lf 90117)) (node (lf 102816485367955) (lf 117654187327552) (lf 102816485367955) (lf 102816485367955)) (node (lf 9224371956382669815962) (lf 127550597431391) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056383)) (node (node (lf 11544002692) (lf 138546787287064) (lf 11544002692) (lf 11544002692)) (node (lf 4362543157) (lf 122604673794056) (lf 4362543157) (lf 4362543157)) (node (lf 7315693637) (lf 6789149498030877360148) (lf 7315693637) (lf 7315693637)) (lf 3277107)) (node (node (lf 3959660571) (lf 783720898799976492) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 909818390569893926) (lf 614467) (lf 614467)) (node (lf 16040943791) (lf 9002812842170206535722) (lf 16040943791) (lf 16040943791)) (lf 3441009)) (node (node (lf 819750800901554310) (lf 98962489475124) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 102158438020456222141603906) (lf 120952655151164) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577781975) (lf 1099005860212703292) (lf 16577781975) (lf 16577781975)) (lf 10939433036))) (node (node (node (lf 1089541) (lf 963865983540641816) (lf 1089541) (lf 1089541)) (node (lf 7852171315) (lf 117654187327564) (lf 7852171315) (lf 7852171315)) (node (lf 53332555702301) (lf 6789149491433807593480) (lf 53332555702301) (lf 53332555702301)) (lf 8657838145)) (node (node (lf 1204243) (lf 774704903452196892) (lf 1204243) (lf 1204243)) (node (lf 16644513972) (lf 122604674187272) (lf 16644513972) (lf 16644513972)) (node (lf 15638257863) (lf 7748461254658811691028) (lf 15638257863) (lf 15638257863)) (lf 3547567)) (node (node (lf 51131384569877) (lf 94564442964012) (lf 51131384569877) (lf 51131384569877)) (node (lf 12027736550504384708614) (lf 105014769451050) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2105585) (lf 1044932977064640562) (lf 2105585) (lf 2105585)) (lf 3416479)) (node (node (lf 10994520702001000833034) (lf 8855401024664405458996) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 51132995624981) (lf 1044942872669356095) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410315284712) (lf 9003002015344788996178) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 94560952975376))) (node (node (node (lf 4765048839) (lf 100060658843672) (lf 4765048839) (lf 4765048839)) (node (lf 101167217918100) (lf 1117010363385823316) (lf 101167217918100) (lf 101167217918100)) (node (lf 778327) (lf 801715504489578504) (lf 778327) (lf 778327)) (lf 3490065)) (node (node (lf 46731190542357) (lf 837755298235498524) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570860085) (lf 882786897200971796) (lf 68723570860085) (lf 68723570860085)) (node (lf 16175145189) (lf 8560199058696801173524) (lf 16175145189) (lf 16175145189)) (lf 3359055)) (node (node (lf 1269911) (lf 6715425586424339398702) (lf 1269911) (lf 1269911)) (node (lf 127556637982856) (lf 1004418177570586674) (lf 127556637982856) (lf 127556637982856)) (node (lf 16577880243) (lf 101162318004280) (lf 16577880243) (lf 16577880243)) (lf 138549404860432)) (node (node (lf 4094009387) (lf 1135007169977778230) (lf 4094009387) (lf 4094009387)) (node (lf 135804116164807) (lf 1044943972181205062) (lf 135804116164807) (lf 135804116164807)) (lf 16846250203) (lf 85767544340496))) (node (node (node (lf 5033517067) (lf 136347495432216) (lf 5033517067) (lf 5033517067)) (node (lf 135801968320663) (lf 1135043453861691488) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876163) (lf 990866690986704904) (lf 1876163) (lf 1876163)) (lf 3260709)) (node (node (lf 98966516703364) (lf 85768350040092) (lf 98966516703364) (lf 98966516703364)) (node (lf 95509714816837451367415836) (lf 122605479493652) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 62129722466349) (lf 7748461264554416341030) (lf 62129722466349) (lf 62129722466349)) (lf 3342685)) (node (node (lf 6509830161) (lf 9150548926545760272430) (lf 6509830161) (lf 6509830161)) (node (lf 59928551710789) (lf 1004418177973239864) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104664461493) (lf 9003056044246666379320) (lf 139104664461493) (lf 139104664461493)) (lf 95668451147822)) (node (node (lf 8781505959233624260750) (lf 1116994970223116346) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8120868889) (lf 1004423677276291154) (lf 8120868889) (lf 8120868889)) (lf 1153060609606975708) (lf 5637668880)))) (node (node (node (node (lf 155659) (lf 981870486713761816) (lf 155659) (lf 155659)) (node (lf 8929061901273753084066) (lf 138546787385408) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725987057755) (lf 1099005867393450088) (lf 68725987057755) (lf 68725987057755)) (lf 1958111)) (node (node (lf 3154239499) (lf 1117010363385823256) (lf 3154239499) (lf 3154239499)) (node (lf 8120639541) (lf 1004411577682149384) (lf 8120639541) (lf 8120639541)) (node (lf 827461) (lf 9002758786880050085908) (lf 827461) (lf 827461)) (lf 3359035)) (node (node (lf 10537361547) (lf 810742496027377708) (lf 10537361547) (lf 10537361547)) (node (lf 1663171) (lf 1004418176765280294) (lf 1663171) (lf 1663171)) (node (lf 1974385) (lf 8560172049193664806954) (lf 1974385) (lf 1974385)) (lf 3539313)) (node (node (lf 8486322024707295297670) (lf 981883680853688372) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438020456222074355730) (lf 7248535612) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8658034805) (lf 9002956971651933814852) (lf 8658034805) (lf 8658034805)) (lf 117660831105108))) (node (node (node (lf 172037) (lf 837768490630152216) (lf 172037) (lf 172037)) (node (lf 64325524332597) (lf 131948912312396) (lf 64325524332597) (lf 64325524332597)) (node (lf 68725718556701) (lf 7748380183268449107976) (lf 68725718556701) (lf 68725718556701)) (lf 141304157634800)) (node (node (lf 10134659219) (lf 6862999529118679597084) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109995) (lf 747678908379611156) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577781959) (lf 9002839851673342902292) (lf 16577781959) (lf 16577781959)) (lf 3260741)) (node (node (lf 14832345243) (lf 1116987273641558060) (lf 14832345243) (lf 14832345243)) (node (lf 14430036103) (lf 990896932791222314) (lf 14430036103) (lf 14430036103)) (node (lf 7852679251) (lf 9002920932959310135346) (lf 7852679251) (lf 7852679251)) (lf 3408255)) (node (node (lf 102816082665643) (lf 1116991671688233012) (lf 102816082665643) (lf 102816082665643)) (node (lf 6241820741) (lf 107759388057668) (lf 6241820741) (lf 6241820741)) (node (lf 1153058410315186360) (lf 1098999263142969436) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 5100470288))) (node (node (node (lf 13355786375) (lf 102258876825624) (lf 13355786375) (lf 13355786375)) (node (lf 134152768102548) (lf 131948912312404) (lf 134152768102548) (lf 134152768102548)) (node (lf 1827023) (lf 7231952413996934955016) (lf 1827023) (lf 1827023)) (lf 3326229)) (node (node (lf 83418980732527781374738436) (lf 9150422815860589019164) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738221977645) (lf 909832138022010900) (lf 35738221977645) (lf 35738221977645)) (node (lf 1925227) (lf 9002956945263654748180) (lf 1925227) (lf 1925227)) (lf 3195219)) (node (node (lf 1564823) (lf 837765193840148526) (lf 1564823) (lf 1564823)) (node (lf 99739700883462732043010058) (lf 1098983324385181746) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224480056519836713138) (lf 8117450199120411656248) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 10939367448)) (node (node (lf 1351139265865949226) (lf 102261024358458) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 999917328870719638) (lf 1099000917913403462) (lf 999917328870719638) (lf 999917328870719638)) (lf 2072701) (lf 95663149137936))) (node (node (node (lf 1400971) (lf 119852807847960) (lf 1400971) (lf 1400971)) (node (lf 9076653868811560468630) (lf 105014769737770) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 7453367386077380771848) (lf 1892547) (lf 1892547)) (lf 3162411)) (node (node (lf 12282159251) (lf 927827290783072284) (lf 12282159251) (lf 12282159251)) (node (lf 516151) (lf 860285396503117862) (lf 516151) (lf 516151)) (node (lf 110016382146554406048989228) (lf 9002839861568947552294) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3473761)) (node (node (lf 1400995) (lf 819754092523339828) (lf 1400995) (lf 1400995)) (node (lf 61028197556295) (lf 1044957721445335096) (lf 61028197556295) (lf 61028197556295)) (node (lf 1117027414004498612) (lf 1044942872669356092) (lf 1117027414004498612) (lf 1117027414004498612)) (lf 100066497396790)) (node (node (lf 16107552940) (lf 5637767232) (lf 16107552940) (lf 16107552940)) (node (lf 1549304248285167640) (lf 115455969452114) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 1056879) (lf 5637767184)))) (node (node (node (node (lf 1204357) (lf 94563100622872) (lf 1204357) (lf 1204357)) (node (lf 1482805) (lf 113256140750924) (lf 1482805) (lf 1482805)) (node (lf 51133398294557) (lf 6567707497755597504520) (lf 51133398294557) (lf 51133398294557)) (lf 8658067569)) (node (node (lf 11745222791) (lf 131948912312344) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023577) (lf 1004418174752014344) (lf 66524816023577) (lf 66524816023577)) (node (lf 134155989721284) (lf 6789203541226405904404) (lf 134155989721284) (lf 134155989721284)) (lf 3277117)) (node (node (lf 14698111123) (lf 9297969755648862617644) (lf 14698111123) (lf 14698111123)) (node (lf 11953940561512599404548) (lf 1044940128051331110) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1657395039200723052) (lf 8560280135584721895466) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3342709)) (node (node (lf 3825524745) (lf 1135006070465986612) (lf 3825524745) (lf 3825524745)) (node (lf 1089988771729391762) (lf 1004411581708681284) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113643749955258445950943288) (lf 9003056050843736145988) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 117658683703382))) (node (node (node (lf 10000343173) (lf 98961684070424) (lf 10000343173) (lf 10000343173)) (node (lf 4094074901) (lf 1135043453861691468) (lf 4094074901) (lf 4094074901)) (node (lf 139103053766813) (lf 9002758780282980319240) (lf 139103053766813) (lf 139103053766813)) (lf 3285391)) (node (node (lf 12013723795) (lf 7896017197248293535772) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998013082) (lf 860285395295158292) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1908841) (lf 7453367392674450538516) (lf 1908841) (lf 1908841)) (lf 3211591)) (node (node (lf 990879889489084564) (lf 1116987273641623596) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630405) (lf 860288695843356722) (lf 1630405) (lf 1630405)) (node (lf 8255332435) (lf 9003056040948131495986) (lf 8255332435) (lf 8255332435)) (lf 98966985670672)) (node (node (lf 129205167038635) (lf 9298276004821570879540) (lf 129205167038635) (lf 129205167038635)) (node (lf 5704818709) (lf 1099000917779185732) (lf 5704818709) (lf 5704818709)) (lf 8389615675) (lf 119852807421968))) (node (node (node (lf 13355901063) (lf 1116994970222805016) (lf 13355901063) (lf 13355901063)) (node (lf 93696104730989123407855638) (lf 1080981565830070358) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942181) (lf 8117396129536604045320) (lf 942181) (lf 942181)) (lf 3391773)) (node (node (lf 83418980840616371656237060) (lf 963856087936139292) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 68723839311917) (lf 1004418175557320724) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040943819) (lf 9003056024455457079316) (lf 16040943819) (lf 16040943819)) (lf 3178841)) (node (node (lf 2214830105) (lf 927837186387722286) (lf 2214830105) (lf 2214830105)) (node (lf 129207314800843) (lf 882810542673657912) (lf 129207314800843) (lf 129207314800843)) (node (lf 112434676543674628493180980) (lf 8117477220718175928376) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (lf 10939531288)) (node (node (lf 11142328850567594819598) (lf 102260219150394) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510272597) (lf 1044946177043005514) (lf 6510272597) (lf 6510272597)) (lf 68727329235005) (lf 98962489376784))) (node (node (node (lf 13624500363) (lf 138546787221528) (lf 13624500363) (lf 13624500363)) (node (lf 31339772813337) (lf 1004393985495842824) (lf 31339772813337) (lf 31339772813337)) (node (lf 1925283) (lf 9002893888271801679880) (lf 1925283) (lf 1925283)) (lf 3326251)) (node (node (lf 14429905047) (lf 1134992876326518812) (lf 14429905047) (lf 14429905047)) (node (lf 1564847) (lf 105014501015590) (lf 1564847) (lf 1564847)) (node (lf 1957999) (lf 8117450189224807006246) (lf 1957999) (lf 1957999)) (lf 3162467)) (node (node (lf 1368103) (lf 837768491838160948) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 1098979471933562936) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 1044943972181000252) (lf 8121147447) (lf 8121147447)) (lf 102265520914490)) (node (node (lf 32439284441139) (lf 138546787221568) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608357357895706) (lf 1099000918718709842) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105595) (lf 6443139088)))) (node (node (node (node (lf 1204363) (lf 1116987273641295896) (lf 1204363) (lf 1204363)) (node (lf 4094074931) (lf 6443139148) (lf 4094074931) (lf 4094074931)) (node (lf 53332555767885) (lf 7748299118475156291592) (lf 53332555767885) (lf 53332555767885)) (lf 8658034785)) (node (node (lf 149534722342920) (lf 1135043453861691416) (lf 149534722342920) (lf 149534722342920)) (node (lf 136351858475188) (lf 1044940126038065160) (lf 136351858475188) (lf 136351858475188)) (node (lf 7449927751) (lf 828743699323617300) (lf 7449927751) (lf 7449927751)) (lf 3440961)) (node (node (lf 8043618171440365453450) (lf 9297996777246626889772) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630279) (lf 122606687453222) (lf 1630279) (lf 1630279)) (node (lf 1974511) (lf 828760191998033970) (lf 1974511) (lf 1974511)) (lf 3539321)) (node (node (lf 860169) (lf 98962489638964) (lf 860169) (lf 860169)) (node (lf 5704933445) (lf 945863680263340100) (lf 5704933445) (lf 5704933445)) (node (lf 141303956283625) (lf 8560280153176907939914) (lf 141303956283625) (lf 141303956283625)) (lf 136350381572192))) (node (node (node (lf 13221666949) (lf 1080962874132037656) (lf 13221666949) (lf 13221666949)) (node (lf 101716973740181) (lf 1135020364117311566) (lf 101716973740181) (lf 101716973740181)) (node (lf 16913244316) (lf 8117333079141820743688) (lf 16913244316) (lf 16913244316)) (lf 3457291)) (node (node (lf 14161436819) (lf 819740898383806492) (lf 14161436819) (lf 14161436819)) (node (lf 35738222026781) (lf 1004403881905946644) (lf 35738222026781) (lf 35738222026781)) (node (lf 136905372803303) (lf 882786898073387028) (lf 136905372803303) (lf 136905372803303)) (lf 3342663)) (node (node (lf 86441664369572614215221262) (lf 981879283209945132) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630345) (lf 882810542271004722) (lf 1630345) (lf 1630345)) (node (lf 16846332147) (lf 909828284765143096) (lf 16846332147) (lf 16846332147)) (lf 10939367440)) (node (node (lf 8633859947400709554314) (lf 100062001102902) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327672045589) (lf 1004418178912763974) (lf 64327672045589) (lf 64327672045589)) (lf 16980599003) (lf 138546786795536))) (node (node (node (lf 1677860873) (lf 117653516058648) (lf 1677860873) (lf 1677860873)) (node (lf 101717107859607) (lf 9298276023513268551766) (lf 101717107859607) (lf 101717107859607)) (node (lf 13060808272824844976194) (lf 882780298319200264) (lf 13060808272824844976194) (lf 13060808272824844976194)) (lf 3473695)) (node (node (lf 85771907383428) (lf 1116978477548437532) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570810909) (lf 1044916484390510612) (lf 68723570810909) (lf 68723570810909)) (node (lf 15772246187) (lf 7453286337776762372134) (lf 15772246187) (lf 15772246187)) (lf 3391835)) (node (node (lf 2214797329) (lf 1080959575597416494) (lf 2214797329) (lf 2214797329)) (node (lf 1053955576127045770) (lf 1004411580903374904) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104664576181) (lf 8560280143281303289912) (lf 139104664576181) (lf 139104664576181)) (lf 138549404860440)) (node (node (lf 11745419407) (lf 963872580610719802) (lf 11745419407) (lf 11745419407)) (node (lf 6510272537) (lf 122609103372362) (lf 6510272537) (lf 6510272537)) (lf 114852675792889672121417788) (lf 102258876825616))) (node (node (node (lf 10470113412) (lf 119852807913496) (lf 10470113412) (lf 10470113412)) (node (lf 66524816023607) (lf 828737104602660872) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852597349) (lf 8117513223126915891208) (lf 7852597349) (lf 7852597349)) (lf 3506479)) (node (node (lf 3825410069) (lf 9298239962830412316700) (lf 3825410069) (lf 3825410069)) (node (lf 11806492703664705601568) (lf 1004410480183771174) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175194347) (lf 8560199068592405823526) (lf 16175194347) (lf 16175194347)) (lf 3178861)) (node (node (lf 56628540203047) (lf 9297996781644673400884) (lf 56628540203047) (lf 56628540203047)) (node (lf 1974479) (lf 108858027065404) (lf 1974479) (lf 1974479)) (node (lf 16712130775) (lf 1044950569250865212) (lf 16712130775) (lf 16712130775)) (lf 117658683621440)) (node (node (lf 11289920813158069854226) (lf 6443139136) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 138003407855819) (lf 122610311331932) (lf 138003407855819) (lf 138003407855819)) (lf 2105535) (lf 136347495694352))))) (node (node (node (node (node (lf 155653) (lf 85766202163224) (lf 155653) (lf 155653)) (node (lf 102816619585683) (lf 1135024762163740736) (lf 102816619585683) (lf 102816619585683)) (node (lf 1810525) (lf 127558314983528) (lf 1810525) (lf 1810525)) (lf 2023663)) (node (node (lf 1171471) (lf 981902372551442456) (lf 1171471) (lf 1171471)) (node (lf 35737953542169) (lf 882780300131205128) (lf 35737953542169) (lf 35737953542169)) (node (lf 893029) (lf 747678906030800916) (lf 893029) (lf 893029)) (lf 3309875)) (node (node (lf 6107144219) (lf 6715425585324827770924) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 1004413778718703654) (lf 680003) (lf 680003)) (node (lf 16040911055) (lf 882798990016872490) (lf 16040911055) (lf 16040911055)) (lf 3457393)) (node (node (lf 1035927981531652258) (lf 1116991671687970868) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 102157552558725185994768402) (lf 122610311200828) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781943) (lf 8560199085085080240196) (lf 16577781943) (lf 16577781943)) (lf 10939531340))) (node (node (node (lf 1409359877) (lf 95663954444312) (lf 1409359877) (lf 1409359877)) (node (lf 64324987412501) (lf 1117010363385823308) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725987057693) (lf 747672308961034248) (lf 68725987057693) (lf 68725987057693)) (lf 17249050873)) (node (node (lf 3422724115) (lf 774704904257503260) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 1098953083654496264) (lf 1531963) (lf 1531963)) (node (lf 15638257831) (lf 8117396136133673811988) (lf 15638257831) (lf 15638257831)) (lf 3178821)) (node (node (lf 85837127663781805736280084) (lf 1135001672419377196) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 98531217821735768159698950) (lf 882810541734133802) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990771) (lf 1098976173398392882) (lf 1990771) (lf 1990771)) (lf 3539325)) (node (node (lf 10994736881380318609451) (lf 981883681256456244) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 64327135158341) (lf 1044942872669577284) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445854497302812360888) (lf 9003056058540317540434) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 95660598820880))) (node (node (node (lf 9597689991) (lf 100061195714584) (lf 9597689991) (lf 9597689991)) (node (lf 134152768102578) (lf 1135024762163740756) (lf 134152768102578) (lf 134152768102578)) (node (lf 778319) (lf 8117369107938839773192) (lf 778319) (lf 778319)) (lf 3178773)) (node (node (lf 46732801155093) (lf 7896044218846057807900) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064438813) (lf 1004410478975811604) (lf 33539064438813) (lf 33539064438813)) (node (lf 16712016101) (lf 909808495837659156) (lf 16712016101) (lf 16712016101)) (lf 3408207)) (node (node (lf 1269903) (lf 6862999539014284247086) (lf 1269903) (lf 1269903)) (node (lf 50033081294923) (lf 1004423675128807474) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846315731) (lf 1098979471933276216) (lf 16846315731) (lf 16846315731)) (lf 100066497314840)) (node (node (lf 7315234859) (lf 102259682181178) (lf 7315234859) (lf 7315234859)) (node (lf 118211661586583) (lf 108858899685446) (lf 118211661586583) (lf 118211661586583)) (lf 16846250171) (lf 1134992876326060048))) (node (node (node (lf 9814001136677396004875) (lf 138546787123224) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 9076653869361651925158) (lf 9298276037806919712880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876131) (lf 1044909887320457224) (lf 1876131) (lf 1876131)) (lf 3309861)) (node (node (lf 3691192343) (lf 1080949679992700956) (lf 3691192343) (lf 3691192343)) (node (lf 1564735) (lf 1098983322371915796) (lf 1564735) (lf 1564735)) (node (lf 68726792233005) (lf 8117396146029278461990) (lf 68726792233005) (lf 68726792233005)) (lf 3318163)) (node (node (lf 6510092321) (lf 1116988373153349678) (lf 6510092321) (lf 6510092321)) (node (lf 59929625469003) (lf 990893079467360312) (lf 59929625469003) (lf 59929625469003)) (node (lf 1135043461982863588) (lf 1098979471933669432) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1135002774548742190)) (node (node (lf 16174669997) (lf 1135009369001033786) (lf 16174669997) (lf 16174669997)) (node (lf 8120967193) (lf 1044950575089516626) (lf 8120967193) (lf 8120967193)) (lf 140754468946140) (lf 6442975248)))) (node (node (node (node (lf 9518817189505810874372) (lf 85768349646872) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 8929043885775664726162) (lf 1135039055815114816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332555816989) (lf 134148204101727) (lf 53332555816989) (lf 53332555816989)) (lf 1958079)) (node (node (lf 5301985295) (lf 1135024762163740696) (lf 5301985295) (lf 5301985295)) (node (lf 66524279119897) (lf 909801897895477256) (lf 66524279119897) (lf 66524279119897)) (node (lf 16443580645) (lf 6789167512429386874900) (lf 16443580645) (lf 16443580645)) (lf 3391803)) (node (node (lf 12550643867) (lf 810742496564248620) (lf 12550643867) (lf 12550643867)) (node (lf 1728707) (lf 990896932522786854) (lf 1728707) (lf 1728707)) (node (lf 62129856946281) (lf 882798992701292586) (lf 62129856946281) (lf 62129856946281)) (lf 3178869)) (node (node (lf 466983) (lf 98962489573428) (lf 466983) (lf 466983)) (node (lf 120410953375891) (lf 134148203995196) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121131113) (lf 8560280149878373056580) (lf 8121131113) (lf 8121131113)) (lf 13087014996))) (node (node (node (lf 4630683653) (lf 98960341893144) (lf 4630683653) (lf 4630683653)) (node (lf 3825639445) (lf 136347495694412) (lf 3825639445) (lf 3825639445)) (node (lf 68725718491165) (lf 8117315064743311228936) (lf 68725718491165) (lf 68725718491165)) (lf 3162371)) (node (node (lf 10403094675) (lf 810733699129049116) (lf 10403094675) (lf 10403094675)) (node (lf 855786745484361882) (lf 1004393986301149204) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16577781927) (lf 882786895388966932) (lf 16577781927) (lf 16577781927)) (lf 3293509)) (node (node (lf 10805813397) (lf 1135001672419475500) (lf 10805813397) (lf 10805813397)) (node (lf 118211393151111) (lf 1004423674591936554) (lf 118211393151111) (lf 118211393151111)) (node (lf 7852679219) (lf 8560280139982768406578) (lf 7852679219) (lf 7852679219)) (lf 3441023)) (node (node (lf 96218878664843) (lf 1135006070466150452) (lf 96218878664843) (lf 96218878664843)) (node (lf 7852499029) (lf 122608700719172) (lf 7852499029) (lf 7852499029)) (node (lf 1153058410180968632) (lf 1099005860212736104) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 113254932348944))) (node (node (node (lf 11208351879) (lf 102259682131992) (lf 11208351879) (lf 11208351879)) (node (lf 1499191) (lf 136347495694420) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 7305739390291907379208) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3424537)) (node (node (lf 83418980840616371656237074) (lf 9297996768450533867548) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35738221977629) (lf 909808494965243924) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315742795) (lf 8560280123490093989908) (lf 7315742795) (lf 7315742795)) (lf 3277139)) (node (node (lf 1826967) (lf 95663149285422) (lf 1826967) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 1099000916571226162) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007157) (lf 8560172056890246201400) (lf 2007157) (lf 2007157)) (lf 13086916632)) (node (node (lf 1417387) (lf 1080966172667019322) (lf 1417387) (lf 1417387)) (node (lf 1108007568553951382) (lf 945866978798223434) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 68727732084845) (lf 837768490630152208))) (node (node (node (lf 1663115) (lf 6443073560) (lf 1663115) (lf 1663115)) (node (lf 1515577) (lf 666607518017028104) (lf 1515577) (lf 1515577)) (node (lf 1892515) (lf 7748515291257270468616) (lf 1892515) (lf 1892515)) (lf 3244331)) (node (node (lf 14429642899) (lf 963856087936303132) (lf 14429642899) (lf 14429642899)) (node (lf 516143) (lf 1004400584578973734) (lf 516143) (lf 516143)) (node (lf 110016824881924623630434348) (lf 882796790993616934) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3490145)) (node (node (lf 1466531) (lf 819754093865517108) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339945998) (lf 101162318291000) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135041812513980596) (lf 107759387836476) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 100066497658934)) (node (node (lf 1966254) (lf 6443073600) (lf 1966254) (lf 1966254)) (node (lf 1794139) (lf 122609640243282) (lf 1794139) (lf 1794139)) (lf 1007727) (lf 6443073552)))) (node (node (node (node (lf 1335429) (lf 94563637493784) (lf 1335429) (lf 1335429)) (node (lf 3825639475) (lf 1135020364117164108) (lf 3825639475) (lf 3825639475)) (node (lf 68725718605901) (lf 6789068426640514777096) (lf 68725718605901) (lf 68725718605901)) (lf 8658067553)) (node (node (lf 13892706439) (lf 136347495694360) (lf 13892706439) (lf 13892706439)) (node (lf 8120639513) (lf 990866691188293640) (lf 8120639513) (lf 8120639513)) (node (lf 1892455) (lf 801722101559345172) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 12550627467) (lf 6863008545114027376684) (lf 12550627467) (lf 12550627467)) (node (lf 11953940565910645915652) (lf 1044926379995160614) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1657395039200723048) (lf 990885383758381098) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3252619)) (node (node (lf 7046750217) (lf 9150512901047276126260) (lf 7046750217) (lf 7046750217)) (node (lf 1089990970752647314) (lf 909834883244310596) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554793) (lf 1098986069003436100) (lf 136905775554793) (lf 136905775554793)) (lf 117660831187030))) (node (node (node (lf 13221568645) (lf 963869282075574296) (lf 13221568645) (lf 13221568645)) (node (lf 7852236853) (lf 113256140800078) (lf 7852236853) (lf 7852236853)) (node (lf 16913244378) (lf 6789167505832317108232) (lf 16913244378) (lf 16913244378)) (lf 3293443)) (node (node (lf 14161207443) (lf 810733701276532764) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 801722103908155412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7584161895) (lf 7748515297854340235284) (lf 7584161895) (lf 7584161895)) (lf 3227975)) (node (node (lf 270351) (lf 1135001672419541036) (lf 270351) (lf 270351)) (node (lf 15637995717) (lf 1004403883919212594) (lf 15637995717) (lf 15637995717)) (node (lf 8255332403) (lf 1098976173398786098) (lf 8255332403) (lf 8255332403)) (lf 100066497314832)) (node (node (lf 129204227498123) (lf 837769591886659638) (lf 129204227498123) (lf 129204227498123)) (node (lf 7852433429) (lf 909835982755938374) (lf 7852433429) (lf 7852433429)) (lf 8255135803) (lf 6442647568))) (node (node (node (lf 13356032135) (lf 1135009369000722456) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407757334) (lf 1117010363385905238) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 876647) (lf 8560117987306438590472) (lf 876647) (lf 876647)) (lf 3490077)) (node (node (lf 99516339626131) (lf 981870486714056732) (lf 99516339626131) (lf 99516339626131)) (node (lf 68723839311901) (lf 990873288258060308) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040943787) (lf 1098959680724369428) (lf 16040943787) (lf 16040943787)) (lf 3211609)) (node (node (lf 2214830097) (lf 9150512897748741242926) (lf 2214830097) (lf 2214830097)) (node (lf 120410416439435) (lf 882806688410271800) (lf 120410416439435) (lf 120410416439435)) (node (lf 112434676557187076642734132) (lf 909828287046959160) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 13087014936)) (node (node (lf 11745452199) (lf 102261024456762) (lf 11745452199) (lf 11745452199)) (node (lf 8120885333) (lf 1044946171204460618) (lf 8120885333) (lf 8120885333)) (lf 68726792364093) (lf 1080962874132037648))) (node (node (node (lf 11611119755) (lf 113255335444504) (lf 11611119755) (lf 11611119755)) (node (lf 66524279136309) (lf 801715506838388744) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990851) (lf 8560181037701221892104) (lf 1990851) (lf 1990851)) (lf 3391789)) (node (node (lf 963870385950048390) (lf 981870487116922908) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11806208975238779568160) (lf 122606687060006) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584211023) (lf 8560172046994641551398) (lf 7584211023) (lf 7584211023)) (lf 3195235)) (node (node (lf 3691372583) (lf 837768492375031860) (lf 3691372583) (lf 3691372583)) (node (lf 13893197967) (lf 1099000916973879352) (lf 13893197967) (lf 13893197967)) (node (lf 7986667575) (lf 990902974870536252) (lf 7986667575) (lf 7986667575)) (lf 1116994973108994106)) (node (node (lf 63225878470707) (lf 113256140750912) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439179) (lf 1044956066809110620) (lf 121510733439179) (lf 121510733439179)) (lf 2105591) (lf 131948912214032)))) (node (node (node (node (lf 1335435) (lf 810743593928343576) (lf 1335435) (lf 1335435)) (node (lf 33538661834773) (lf 131948912214092) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725987057749) (lf 8559955857719852957704) (lf 68725987057749) (lf 68725987057749)) (lf 8658034753)) (node (node (lf 149535729000462) (lf 6641602571436743295004) (lf 149535729000462) (lf 149535729000462)) (node (lf 136351858475188) (lf 1044909887320743944) (lf 136351858475188) (lf 136351858475188)) (node (lf 6912794663) (lf 7231952420594004721684) (lf 6912794663) (lf 6912794663)) (lf 3473729)) (node (node (lf 1286173) (lf 94563637657644) (lf 1286173) (lf 1286173)) (node (lf 12027736550504854511682) (lf 1098983323579875366) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 17248952553) (lf 8117396152626348228658) (lf 17248952553) (lf 17248952553)) (lf 3187075)) (node (node (lf 1333122668064718856) (lf 1116991671688134708) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 7852433491) (lf 1004418178778546244) (lf 7852433491) (lf 7852433491)) (node (lf 141303956283577) (lf 9003056054142271029322) (lf 141303956283577) (lf 141303956283577)) (lf 136352529055840))) (node (node (node (lf 1105927) (lf 1116991671687872536) (lf 1105927) (lf 1105927)) (node (lf 134702591025331) (lf 981902372551442516) (lf 134702591025331) (lf 134702591025331)) (node (lf 1826911) (lf 8560054936911655288840) (lf 1826911) (lf 1826911)) (lf 3375377)) (node (node (lf 7748434236364146507923) (lf 819740899725983772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311931) (lf 105013293056020) (lf 68723839311931) (lf 68723839311931)) (node (lf 16175145191) (lf 9002893894868871446548) (lf 16175145191) (lf 16175145191)) (lf 3162443)) (node (node (lf 1319063) (lf 1080958476085887020) (lf 1319063) (lf 1319063)) (node (lf 1908933) (lf 882803389875388466) (lf 1908933) (lf 1908933)) (node (lf 16443662547) (lf 945857082320977976) (lf 16443662547) (lf 16443662547)) (lf 113260637044752)) (node (node (lf 8633913990596238000266) (lf 1116992771199598646) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327135043605) (lf 990900776048754758) (lf 64327135043605) (lf 64327135043605)) (lf 16980598971) (lf 810733698323546128))) (node (node (node (lf 9739988966106397196292) (lf 119852807749656) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 135802102669479) (lf 1135026961187078234) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892581) (lf 891787497708158984) (lf 1892581) (lf 1892581)) (lf 3178789)) (node (node (lf 98966516703378) (lf 1134992876326354972) (lf 98966516703378) (lf 98966516703378)) (node (lf 68723570745373) (lf 1044957719029415956) (lf 68723570745373) (lf 68723570745373)) (node (lf 1126030764498567338) (lf 9002812839971183280166) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3178845)) (node (node (lf 4362346521) (lf 1116988373153251374) (lf 4362346521) (lf 4362346521)) (node (lf 1053962173196812426) (lf 909828286174543928) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104933028069) (lf 990893080339775544) (lf 139104933028069) (lf 139104933028069)) (lf 95668450885678)) (node (node (lf 16040452263) (lf 102261024522298) (lf 16040452263) (lf 16040452263)) (node (lf 8120885273) (lf 1098989367538212938) (lf 8120885273) (lf 8120885273)) (lf 139105067245789) (lf 102261024309264))) (node (node (node (lf 11543855236) (lf 6443139096) (lf 11543855236) (lf 11543855236)) (node (lf 3825655833) (lf 1004403881100640264) (lf 3825655833) (lf 3825655833)) (node (lf 7047258181) (lf 8560280116893024223240) (lf 7047258181) (lf 7047258181)) (lf 3522863)) (node (node (lf 2214797321) (lf 9298275991627431346204) (lf 2214797321) (lf 2214797321)) (node (lf 11806492703664705568800) (lf 891817740720455718) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175194343) (lf 8560280133385698639910) (lf 16175194343) (lf 16175194343)) (lf 3244397)) (node (node (lf 100617059360903) (lf 98961147297844) (lf 100617059360903) (lf 100617059360903)) (node (lf 1966286) (lf 122608834625596) (lf 1966286) (lf 1966286)) (node (lf 16712130743) (lf 1044956066809086012) (lf 16712130743) (lf 16712130743)) (lf 119857706909760)) (node (node (lf 11289920815357093109778) (lf 131948912214080) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 8191345281055680184474) (lf 1098999268176199772) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056439) (lf 774704900767711256))))) (node (node (node (node (node (lf 90119) (lf 85767007469592) (lf 90119) (lf 90119)) (node (lf 133603213598867) (lf 131948912312384) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555817045) (lf 1099005865245966440) (lf 53332555817045) (lf 53332555817045)) (lf 2023647)) (node (node (lf 3154255887) (lf 117654187327512) (lf 3154255887) (lf 3154255887)) (node (lf 66524816023605) (lf 1004410478170505224) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852564549) (lf 7231871355800711905300) (lf 7852564549) (lf 7852564549)) (lf 3326259)) (node (node (lf 6107389979) (lf 6862999537914772619308) (lf 6107389979) (lf 6107389979)) (node (lf 1614019) (lf 945860936248999974) (lf 1614019) (lf 1614019)) (node (lf 16040911023) (lf 990885382684377130) (lf 16040911023) (lf 16040911023)) (lf 3482023)) (node (node (lf 1035923583015338118) (lf 1135006070465888308) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 102158438002440724053245970) (lf 127550328922172) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577650871) (lf 8117513256112264724548) (lf 16577650871) (lf 16577650871)) (lf 138549404860492))) (node (node (node (lf 73733) (lf 1116988373152940056) (lf 73733) (lf 73733)) (node (lf 4094107701) (lf 119853210615884) (lf 4094107701) (lf 4094107701)) (node (lf 68725718556749) (lf 7231871349203642138632) (lf 68725718556749) (lf 68725718556749)) (lf 17249050865)) (node (node (lf 5570207763) (lf 783712102706954268) (lf 5570207763) (lf 5570207763)) (node (lf 33539064487979) (lf 1099000913752653832) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040911047) (lf 8560117993903508357140) (lf 16040911047) (lf 16040911047)) (lf 3195205)) (node (node (lf 10478164998020239958042) (lf 94563637755948) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14430101703) (lf 882798991828877354) (lf 14430101703) (lf 14430101703)) (node (lf 7986913395) (lf 8560172053591711318066) (lf 7986913395) (lf 7986913395)) (lf 3359103)) (node (node (lf 10994736874783114616842) (lf 9150566944242804670516) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 46734814781461) (lf 1044957722250641476) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315284664) (lf 1098993765584830546) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 102258473893904))) (node (node (node (lf 10134560903) (lf 100062001020952) (lf 10134560903) (lf 10134560903)) (node (lf 1098979476296319124) (lf 119853210615892) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1827035) (lf 9002812823478508863496) (lf 1827035) (lf 1827035)) (lf 3277077)) (node (node (lf 46732801187861) (lf 837755299040804892) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723570860077) (lf 891794096455729172) (lf 68723570860077) (lf 68723570860077)) (node (lf 16712081641) (lf 8117513229723985657876) (lf 16712081641) (lf 16712081641)) (lf 3490127)) (node (node (lf 1826971) (lf 810743596075876398) (lf 1826971) (lf 1826971)) (node (lf 58829040082955) (lf 1044957721042681906) (lf 58829040082955) (lf 58829040082955)) (node (lf 16846315699) (lf 7453367412465659838520) (lf 16846315699) (lf 16846315699)) (lf 102265520603160)) (node (node (lf 59927477723179) (lf 102260219052090) (lf 59927477723179) (lf 59927477723179)) (node (lf 135804116066455) (lf 122608834936902) (lf 135804116066455) (lf 135804116066455)) (lf 16846119099) (lf 94562295316496))) (node (node (node (lf 1171595) (lf 5637767192) (lf 1171595) (lf 1171595)) (node (lf 9076653869361651925142) (lf 122605479125012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925351) (lf 74774038937608) (lf 1925351) (lf 1925351)) (lf 3326245)) (node (node (lf 5838675991) (lf 1116978477548535836) (lf 5838675991) (lf 5838675991)) (node (lf 532543) (lf 1099000914557960212) (lf 532543) (lf 532543)) (node (lf 110016824881924623630630988) (lf 8560118003799113007142) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3375457)) (node (node (lf 1319068) (lf 1135002771931267118) (lf 1319068) (lf 1319068)) (node (lf 59929625468997) (lf 1044940129259290680) (lf 59929625468997) (lf 59929625468997)) (node (lf 9298276040563618513076) (lf 909834881834975292) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 1135006070465912884)) (node (node (lf 1425580) (lf 9298239979323086733370) (lf 1425580) (lf 1425580)) (node (lf 1549304248956272724) (lf 1044950569250971730) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 139105000128732) (lf 136347495432208)))) (node (node (node (node (lf 1106053) (lf 1134992876326060056) (lf 1106053) (lf 1106053)) (node (lf 8929061900174174208146) (lf 1135043453861691456) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133398294605) (lf 134155384815724) (lf 51133398294605) (lf 51133398294605)) (lf 9445859000902036996286)) (node (node (lf 11745222795) (lf 119853210615832) (lf 11745222795) (lf 11745222795)) (node (lf 4362543129) (lf 1004413776705437704) (lf 4362543129) (lf 4362543129)) (node (lf 15638241477) (lf 8560054943508725055508) (lf 15638241477) (lf 15638241477)) (lf 3506491)) (node (node (lf 14698127515) (lf 810742497369554988) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 990883183862710310) (lf 1613893) (lf 1613893)) (node (lf 70926084186217) (lf 8560181056392919564330) (lf 70926084186217) (lf 70926084186217)) (lf 3277173)) (node (node (lf 319497) (lf 1080962874132234292) (lf 319497) (lf 319497)) (node (lf 1089990970954113218) (lf 134155384815676) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121131065) (lf 9003002007648207601732) (lf 8121131065) (lf 8121131065)) (lf 136352529055828))) (node (node (node (lf 565253) (lf 98961147199512) (lf 565253) (lf 565253)) (node (lf 7852204085) (lf 138546787385420) (lf 7852204085) (lf 7852204085)) (node (lf 105181121531399715726983244) (lf 8560036922513145774088) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3187075)) (node (node (lf 12013707411) (lf 810733699934355484) (lf 12013707411) (lf 12013707411)) (node (lf 1126004372998078634) (lf 860280997248581652) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15503777959) (lf 1044916484390223892) (lf 15503777959) (lf 15503777959)) (lf 3342661)) (node (node (lf 14832378013) (lf 963864884029325356) (lf 14832378013) (lf 14832378013)) (node (lf 127008023044231) (lf 93465736896554) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986896979) (lf 9003001997752602951730) (lf 7986896979) (lf 7986896979)) (lf 3539327)) (node (node (lf 129204361732267) (lf 9150666023434607001652) (lf 129204361732267) (lf 129204361732267)) (node (lf 6241820693) (lf 1098986074036666436) (lf 6241820693) (lf 6241820693)) (lf 2056315) (lf 5637341200))) (node (node (node (lf 13355835527) (lf 102260219002904) (lf 13355835527) (lf 13355835527)) (node (lf 31339772796967) (lf 138546787385428) (lf 31339772796967) (lf 31339772796967)) (node (lf 843877) (lf 7453313342881852227592) (lf 843877) (lf 843877)) (lf 3473689)) (node (node (lf 83418980840614172431630340) (lf 85767007764508) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723839311925) (lf 1004413777510744084) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315742763) (lf 990873289130475540) (lf 7315742763) (lf 7315742763)) (lf 3293523)) (node (node (lf 1564815) (lf 95663954591790) (lf 1564815) (lf 1564815)) (node (lf 99740291233316286277107722) (lf 105015708975160) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 112434676557187077582258228) (lf 882806689282687032) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 117658683621400)) (node (node (lf 1433647) (lf 1116994970222854202) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 990902975072010314) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 68727329366109) (lf 98960341893136))) (node (node (node (lf 11476787339) (lf 131948912148504) (lf 11476787339) (lf 11476787339)) (node (lf 35737953558581) (lf 1004384089891045384) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990891) (lf 8560172030501967134728) (lf 1990891) (lf 1990891)) (lf 3260715)) (node (node (lf 12282159239) (lf 981870486714220572) (lf 12282159239) (lf 12282159239)) (node (lf 1564859) (lf 860288695038050342) (lf 1564859) (lf 1564859)) (node (lf 110016824868412175078228012) (lf 1044926379994873894) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3514795)) (node (node (lf 434221) (lf 9150404814656219037748) (lf 434221) (lf 434221)) (node (lf 12322920488879339913230) (lf 122607895412792) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1135043461982748852) (lf 1098986069003108412) (lf 1135043461982748852) (lf 1135043461982748852)) (lf 102265520652346)) (node (node (lf 1966252) (lf 131948912148544) (lf 1966252) (lf 1966252)) (node (lf 51133398278219) (lf 1098993770618060882) (lf 51133398278219) (lf 51133398278219)) (lf 974959) (lf 136347495530512)))) (node (node (node (node (lf 1138823) (lf 963864884028997656) (lf 1138823) (lf 1138823)) (node (lf 31339638579221) (lf 117653516222540) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398229021) (lf 666607515668217864) (lf 51133398229021) (lf 51133398229021)) (lf 8658067521)) (node (node (lf 13892968591) (lf 138546787385368) (lf 13892968591) (lf 13892968591)) (node (lf 136901614297269) (lf 1004423672310235144) (lf 136901614297269) (lf 136901614297269)) (node (lf 7047274567) (lf 8560090972305744085012) (lf 7047274567) (lf 7047274567)) (lf 3375425)) (node (node (lf 14698111115) (lf 819749694476828716) (lf 14698111115) (lf 14698111115)) (node (lf 97926681115943859833552900) (lf 1044957720237375526) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1657395039200706664) (lf 1044928579286925354) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3424633)) (node (node (lf 466953) (lf 963869282075836468) (lf 466953) (lf 466953)) (node (lf 8929206034056095482002) (lf 1004413780731969604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775554745) (lf 8560280150977884684358) (lf 136905775554745) (lf 136905775554745)) (lf 1117010366271782998))) (node (node (node (lf 1220741) (lf 981883680853491736) (lf 1220741) (lf 1220741)) (node (lf 64325524299797) (lf 9298140911126400680014) (lf 64325524299797) (lf 64325524299797)) (node (lf 14832844956) (lf 765686707470549000) (lf 14832844956) (lf 14832844956)) (lf 3211529)) (node (node (lf 12013756563) (lf 9150395794262824747036) (lf 12013756563) (lf 12013756563)) (node (lf 35738222026805) (lf 1004400583371014164) (lf 35738222026805) (lf 35738222026805)) (node (lf 8121098345) (lf 8117450179329202356244) (lf 8121098345) (lf 8121098345)) (lf 3260743)) (node (node (lf 221199) (lf 963864884700430380) (lf 221199) (lf 221199)) (node (lf 13356277897) (lf 105015306321970) (lf 13356277897) (lf 13356277897)) (node (lf 7718199347) (lf 882806686598266936) (lf 7718199347) (lf 7718199347)) (lf 102265520603152)) (node (node (lf 129205167055019) (lf 100060658925622) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045637) (lf 1004413780866187334) (lf 64327672045637) (lf 64327672045637)) (lf 16980599027) (lf 131948911722512))) (node (node (node (lf 7305658333200028598407) (lf 5100797976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730988573316399126) (lf 1135024762163822678) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 942183) (lf 828737105475076104) (lf 942183) (lf 942183)) (lf 3522845)) (node (node (lf 99516339626117) (lf 85768349941788) (lf 99516339626117) (lf 99516339626117)) (node (lf 33538661785629) (lf 1004423673115541524) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846250187) (lf 7453250308979743342630) (lf 16846250187) (lf 16846250187)) (lf 3277145)) (node (node (lf 4362346525) (lf 963865983540953134) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173398212802) (lf 1004410481391730744) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 139104933028083) (lf 8117513249515194957880) (lf 139104933028083) (lf 139104933028083)) (lf 136350381572120)) (node (node (lf 11745452175) (lf 1116994970222952506) (lf 11745452175) (lf 11745452175)) (node (lf 5839167513) (lf 1044957722653294666) (lf 5839167513) (lf 5839167513)) (lf 114852675792889672658419804) (lf 1116991671687872528))) (node (node (node (lf 11611119749) (lf 963883575726948376) (lf 11611119749) (lf 11611119749)) (node (lf 4362543159) (lf 1004400582565707784) (lf 4362543159) (lf 4362543159)) (node (lf 1990819) (lf 8117477194329896861704) (lf 1990819) (lf 1990819)) (lf 3359023)) (node (node (lf 31337759285257) (lf 1116978477548699676) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806492703664705601592) (lf 882810541465698342) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7584210991) (lf 882796793678037030) (lf 7584210991) (lf 7584210991)) (lf 3342691)) (node (node (lf 6912663591) (lf 7896044232040197341236) (lf 6912663591) (lf 6912663591)) (node (lf 13893165199) (lf 107764957872188) (lf 13893165199) (lf 13893165199)) (node (lf 16712130803) (lf 1044946171204288572) (lf 16712130803) (lf 16712130803)) (lf 10939367488)) (node (node (lf 11289668611578937106450) (lf 117653516222528) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 138003542139091) (lf 1044957723861254236) (lf 138003542139091) (lf 138003542139091)) (lf 2105583) (lf 117654187327504)))) (node (node (node (node (lf 1335443) (lf 95662612267032) (lf 1335443) (lf 1335443)) (node (lf 64325524299827) (lf 136347495596108) (lf 64325524299827) (lf 64325524299827)) (node (lf 53332555767837) (lf 9002677715489687502856) (lf 53332555767837) (lf 53332555767837)) (lf 8657969249)) (node (node (lf 1224996691971784712) (lf 6862963500321660567580) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 136351858475188) (lf 1044957718224109576) (lf 136351858475188) (lf 136351858475188)) (node (lf 16040927463) (lf 7305739396888977145876) (lf 16040927463) (lf 16040927463)) (lf 3506497)) (node (node (lf 33537051025429) (lf 963864884029161516) (lf 33537051025429) (lf 33537051025429)) (node (lf 12027664488512300269574) (lf 1098969576328912934) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 17248952553) (lf 8560118010396182773810) (lf 17248952553) (lf 17248952553)) (lf 3219847)) (node (node (lf 1400875) (lf 1135006070466052148) (lf 1400875) (lf 1400875)) (node (lf 5704933397) (lf 990899676537126980) (lf 5704933397) (lf 5704933397)) (node (lf 136905641238713) (lf 1098989367538319434) (lf 136905641238713) (lf 136905641238713)) (lf 138549404860512))) (node (node (node (lf 2617319431) (lf 1135006070465789976) (lf 2617319431) (lf 2617319431)) (node (lf 134702322573461) (lf 117654187327572) (lf 134702322573461) (lf 134702322573461)) (node (lf 794719) (lf 765686710691774472) (lf 794719) (lf 794719)) (lf 3408145)) (node (node (lf 1220629) (lf 837755296893321244) (lf 1220629) (lf 1220629)) (node (lf 33539064504365) (lf 122605479100436) (lf 33539064504365) (lf 33539064504365)) (node (lf 16712016103) (lf 8560181044298291658772) (lf 16712016103) (lf 16712016103)) (lf 3195211)) (node (node (lf 1319055) (lf 1116987273641721900) (lf 1319055) (lf 1319055)) (node (lf 1613961) (lf 1004410480989077554) (lf 1613961) (lf 1613961)) (node (lf 16443662515) (lf 990893079265771576) (lf 16443662515) (lf 16443662515)) (lf 119857706909712)) (node (node (lf 8633913991695749628042) (lf 963870381587464246) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761367) (lf 1004423676470984774) (lf 1761367) (lf 1761367)) (lf 16846315739) (lf 837755296490422288))) (node (node (node (lf 9195012228) (lf 6442975256) (lf 9195012228) (lf 9195012228)) (node (lf 100617327796375) (lf 1117024657037197408) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925349) (lf 909801896486076424) (lf 1925349) (lf 1925349)) (lf 3195173)) (node (node (lf 98966046916740) (lf 85767544733724) (lf 98966046916740) (lf 98966046916740)) (node (lf 95507501207548606221221916) (lf 105013293449236) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 68727060930637) (lf 828753594928267302) (lf 68727060930637) (lf 68727060930637)) (lf 3244381)) (node (node (lf 6509830169) (lf 1135002771931168814) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 945860937456959544) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 139104933028021) (lf 9003002001051137835064) (lf 139104933028021) (lf 139104933028021)) (lf 95668450983982)) (node (node (lf 16040452239) (lf 1135009369000935482) (lf 16040452239) (lf 16040452239)) (node (lf 8120967253) (lf 990907379560972370) (lf 8120967253) (lf 8120967253)) (lf 141304224719069) (lf 1135009369000722448))) (node (node (node (lf 11544002698) (lf 131948912214040) (lf 11544002698) (lf 11544002698)) (node (lf 8120639543) (lf 74771019038728) (lf 8120639543) (lf 8120639543)) (node (lf 860261) (lf 1044909887589253128) (lf 860261) (lf 860261)) (lf 3162419)) (node (node (lf 3825410057) (lf 6862972516317008347180) (lf 3825410057) (lf 3825410057)) (node (lf 565315) (lf 1004411579695415334) (lf 565315) (lf 565315)) (node (lf 16175194287) (lf 1044926380263669798) (lf 16175194287) (lf 16175194287)) (lf 3285391)) (node (node (lf 127005875364007) (lf 98961684168756) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 115455096930364) (lf 1728595) (lf 1728595)) (node (lf 16577880279) (lf 120953527566396) (lf 16577880279) (lf 16577880279)) (lf 10939531328)) (node (node (lf 102816619602099) (lf 136347495596096) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956933029675162) (lf 1098999263142862940) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056431) (lf 810733698323546136))))))
set_option maxRecDepth 524288 in
private def p21535 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1be0b5806e910f0bbc4434db382d239a2183c3071b6539d60b58e749cc30bbc7304e6f861a39ba714c4af1c513a7e0b18e489c1b188c7064e5589a23952711c30b1c4538961858e249c6315247184e138616384a704c2e91c11387e1858e1e8cbf0c0432f431980720c622b7c4330add078e17981e286f3112c1bc41b982d606e20ddc16b03753a761858db286bf0c2c1af435986160d621abc30b06ad36e60b68db884cb0bc4132426985e209a2135c2f104d50e3e186838e856b0bbc15a42af85de0aba156c2ef055906260b48188830b05a40c2418b82d2062a0dec16b037908260b68208841b05b41064397861a0e5a1c8c30d0721060e0b4818287a311241e843cf88920f3a1e6c4490799099e1788266842305b4108420b82da082a107c16d041d06fe0b581be86630c24198435b86160d6a1aec30b06b90e561868394879311241e443cb88920f2a201c44708050ffe22383fe87fb111c1fe4401888e1002745c3091d15399e1868e669bbf11246ef4e0182da38026f4c2f11bd113c60b484f09d3700ec6e24719891a159a326c7190c993a662b48189094a0d0a0c3c4af030d196632c813a9d033a0464583b319f13a5e01683149d2b034472883148cd31c6433446898e321a22749c1ab05593a462a883150d5a1c42747c0a51ce101be0eb806f03753a36324871083c3183c0f081509d17015425783309d1305b42de85b704213a1e049808f00410c5617f83149d0b0e741da83b119693a0e2dd84330bc50e4e18683929d030ed41d88c86824b040c092465782b21bc409286a30cad221e2de82ae87ab0f8c1ef83d5110d13ee27e84fb08f11c5e38c871684ff0a5413f8291108139fe25284c89cfb0124019805e9cf732f41cf8d8a9ce30bfc01680cf1ca20c521c9c549072526f64de8e709cf3189c2f0439381760e4a429c86310a60ae440d4e7786860dc41984e758616136c23c4e73806e376e0e68dda85630bbc15846738d2a19ca4dec28f04fa26f2738c84904ee218a737c0b1072939b601980db1cd7006402f4e6980920622733c44708920e3a732c4ad0952183a731c30d01620e4a730c5bd0561275e4f888e70576275a702c6271c09397e18683928c731b9431c4e5d82d212940c24e5b810e074a159c2ef056525be17785bd05650fae283850308f10a4e1e083ea84f711f418a427584ea09ec72d896b052625ba72dc2790502261213dc275107a20a413d882c9cb317f42f985aa9caf0bbc29d853f0569395603181a89ca7120c18b46ad8dca1ab26eec0a7005608e41d48de11bba033a324c6e50c913946357864b8d2a192a2b4c4af0ad1393e30185ff0bfa05fc135814903c5393627b82ed010e0742725c61705f1392621f861f089917a603a85e9009a0082723c481004e37fa722c4810ba213ba721cdcf0cb9390604186250c1d38fe184844b08920cc271ec5990b42183a71dc0f9076a033a71cc063034d19fe38e867e9c6f38dc27084e3145d38de49484df128138d60cb818f19c138ce24484851b2938c605d839684a70bac1294e2f87a60f6c4334e0d85ce3832716c029062538ae184804f012e0cc20c3c16900aa07740c34e2984b215a2713c3d307b6220a712c06d06b1388e087810b06b119de39486768ca71c8c32940838b7216dc23c407f80fe00440414e2182d2061a70fc06d06b515a60b485689c3b12342cf84c89c3704dc04e4e198b7610cc2f24e1789ee145270ac4f702ea074a709c06d06b9384621985e69c1f10fc0b28e0d089a1a7c376c6ef0dd938360b282fc9c1700dc6ea80209c1316d408382a89c0f0bbc2e28e0589f6183a701c44705de171c3074e018a9202ec10649b7851e09f44db465f893a010c19146378cbe1c7c31b4dff846a07240b84dfd806201ea2d6c5bd0c1d16a62d685f50b5137ee37e86609bf318bc3524df78b9e0eec2a94df5806201f26f9c235038605c26f8c079025204b40a84def862613bc6f6c6a90dfb1c5437e4deb846a379e2e885528cd7379c3354de98b0e03cc13346bd8d7a379e38e86a49bcb04c406d431988ea118418c4de38752029c0684de1891208e40b84ddf8b0e03cc1e64ddd8cc6191e37f864681c716542cd860e81bb038c00980dc9bb701ac03c4dd986163762278c4a504b601440c444ed89e211442764dd989b601cc1ad4dd780d607540dd4dd5815a02ac0a84db5889614241bc45e9825204b403a8151015636d22f3c5e70be617a26dac16900f60084094812d1b69374e0b6823f1b711ae637286b88e0317c428a87270e521c02358c71d0d7918be31786b09ba302bc06f4dcf8e3a19aa37cc0030d9b133c0d346338c661b32318c6310df1373605880da9b9701ec6e4c01b01b51a0e31986828d6718c43594dc7860e0c626e2c30709220c62340c0af01c119b634087150cd9370e0af843f00b611346e0c0a11b7f1bac320c7070c8136f607680f1004103be07780eb004115be2dd810f07fd15a602a818885f70b9c17d42878ade11842b44275850e36f41468275108136f614389bd04e6218a143c28704de0a14424488b87c20f7c1e9888a9b770e641d58d489b7302bc29f820c944b21c451683db144936de6dc8db7045e08546924db9844e36e26dbcdb71b7308d410d8d209b6f346c1118d449b6b01440a84db380720c626d8c03701c136be1cd83ab198d) (ReplayFast.packedGroup 6 0x6845548f2904820bc42d182a094e3066c5384f299e122c4c793c19915dd2ba67938ae9038a2c62793c1c11e253c9629e85649e3714b478d8aea9e47029c0528b071e3e2baa790c3dd070d3c7e17782f11e3b02ec2a482109e370bbc17885250a56084405d8b069e23133c7888ae89e331bf4274467d800600140d4866d03f917c633e85f09e1b0bbc48c8f0d1e270bbc1798f129e2f14fc1054f15857625ea788c2ef05e6132c26681bf00e62c0277dc5cb0ad93be60988db0917322b445582bd11713bde24b80410645241629b80a9070d068617782f11df62414575820b1c023b4c77b853f160e2aa44b581a1163a07046ee828f1df13bf60b8855112871bdc331490585e23bf478881a185e20bcc77d894305de25a448281a115d23c4e03581b89e233bec57982f105de25a4787c2a7039a2ba2786c2a715d13bfe77f829a9df70bc414c8efa9e07123c7344efb9df63c0c5774f0b84ee25fa784c2f31e0f14840f64f058a7a39ba781c27704fa20b2780c2f105313bfe2fd82f10c120a642d24efd842a3be277dcef715d6086c5794ef985322bba77bc2ef05e2082c769853f155208e458e4ef585e20bcc779c04903053bc627b85129d5b18840b08eac8a87151c2a14eef82aa049a1b6c08d06d93bb608c85c707fd3bae74882fc9dd316cc15446f58b0a09aa346c68d0de938de24583149c170f941ed8a5a9b5b03bc010820104cd28ae27a85128ae701ac0b58e0a850315cc1408592927b28ac71b893c94c310642098a4e945738dc53084e5145535966b28d610b1e36b26b2c58d0b223592773c3dd07c628fa772c40b101d3b8e1f28a24816b02e405a81509dc33b842108425100d3b864398423101d3b7e2108423083623ca76ec15d059e185c14282f89db70434159425381d2094a01dc03b01bd3b660868e609c0b055432186551c0936fe6df809c907b06ac15945db907a027203cc03100f116c62d885da9daf07cc7044ed583e60aa2769c0af0411392e07983ce92ab022404389548aeb185472542538aea094a361c6c3013d0fc608283f09da3180c2f24ecf8b8a06cc159494985de2522766c0331c1e0082765ce0f00bd3b2622f846f0ad53aa6246856a935711346df8ebc934f056c02d809e933b0bec09386550d3d26562db856a932316d418a410b8212042c01049858a7a398a41ec64102751b1636d86c48faf20f43eb89ab02c626742918991134e2614311844d0dd6190404e837b132926ce086896e934f108420489b31c32269a4d7c4910ad526764d589af0c3e26144c88ea9133a1c8a763c5f50bfa1792762c5bd0bc93b0e30b82bd1d593b0605880de9d7f15fc3074ea3868a0db627c836c9293170415885438a86183a488c5c5056522de16a8ea2907b1f5c45b899102aa26ac211883d135e26143118e3b05a2113448886eb03ca252241ec4230c3e370c41e49499292190475ec08701391b9e37587050c821b9c33b808709ee385c38e8195013d3aee37f86989d73059471d4eb7826e3ab22dac6670d5d0fce2da834507e506be0d784dc9d6b03bc1344eb38b8e100a758c0871d593abe01b807a9d5b0bec755ce9101391c2e27b8e990e16144a754c28f10793a9e0248e209c97392c2264ea5894a3882751c61705f53a8608784008a2f04642e384008a23145c2f585109d33055c749c62105f53a46321869e933b106c4ce4e3b8c4638ea73dc7050a291c2e350870a8ca3194434f4e77889a396e37687088d871b0c31e4e538c661aaa725c5db0dfe1ba24cac089132938ee17d8e398d3e38b6376844c9c3719cc31a4dc182c637042264e0f808a011c0a84e059c36049a6fbc03100f237ce00b805e9be3121c7484def864e0f3a6f5c089013d378605d8549041d0386007801901c117a601b85e883c30bcc0f04dd7806e37c2185c30b1ced26f617f8dee8e5f05a474c472d9d0a39ea395c0251c751ca62408df68e4f12246f5472385ce383a390c2ef1d2509ee014827a8e3f16e4702471d85da396a13fc27f13791c561738e4a8e1f0bfc729470785fe38b2377c4d11c711b960158de08d8f12246f946a382d6375a17ec2e705f9074617681d086a30c0c1a8444d887e113218ec30106390c8e180832284ab0bac12a41d385da074a1a6c3030699095e175825685f30b9c17c42f785ce0bda17ac2e705e90c4e17f831286230bfc188431785fe0c5a1c3c305070d0c7e180831e86430c04190432586020c921c1c30507050e2e182838a870b0c141c243f388820fca1b6c44506d91a8635186a08cfb1a8c33e46558dde195234ac6ef0d8d190e37786428ca31bbc32846678d2a199a343c6950d0d0036372800c8db31b9436c46cf8dca1b3a032c70700c91c1638387048cf31c1c33c46ff8e461c8236dc7230db51a36391868c8ceb1c8c33a465b8e52196a361c7290d851a2e394868a8def1bfc38746e18dfe1b8236bc6ff0dad1a4e37f86928dbf1c5436f46c18e2a1b0236ac71f0da918ee38e863a8c5b1c7431646c98e3a1b222f8c72f0be11bd639585f08de71cb42f8465b8e4e17c222dc6f508b518ee379845a8c6b1bdc22d413b8cb604ea032c63b00c9003631a800c8c5b18b40064dff890237fa734c03b1b8d0aa617482a887e311041f8436f888a0dba1a5c30306950d3e181834e86930c0c1a44389860a0e226d7c3b31b5d)) (q (ReplayFast.packedGroup 6 0xac15380a5035219bc6e786830cba07f4229817084a3006c04041f79ca60c5a0fac623089906fe00d807c82f707ec0bcc67f0cb904860ab899c811702a429b838880cb06840328b3716ee2af4017848b0442022c33286ad062a0ecc55e406583420194560802b1676086c5d484850392022c32e8dcf0cfe0484052814b054e133c0fb81750349048677f8b2480cb00bc24589690426022c33286ad00ca2acc08fc3b306290196017848b0426022c32e867f1b9e01941d9811f0382070c7898aae823f047c77f8aae823f0a9c08f81a50346116400581fc823f0a9c56f84cf023e06a400581f6823f05d40a5408b85e629c2032c213091600bc1798a69159629c4052821305fe052c17282f105e6197433286490d5a034418b8121023e26d415d89b9129a09440fa817b02f218ec31684cb068e022c0df806514d604ea4dac14b05de0bc417989b49597052c17782f105e62b2a534c21302960bbc17882f314d22abc565c2a7136b26d40ba894a94d3122c0178b011e262b2c0e08adf02e20d8c33286ad062d25a6177896914d22acc10d8975054e301a534c48b005e0bbc119897512fe0ae4534496992d20ecc5594969843625a41d98c069c8b0af44844c07891600bc5578b011e2606fc56581c115be132c22f846f06c605c433086fd1c8a13bc77d8ae492d3086c0a582ef05e20bcc4b4471b8d421c6a4b4c2a7128b25140ba896897df114c18a4be58cfe1a425efc61d05f923fe0ba88fe97330dc403683f506b12dc622f846f0ac92c3604381611d852b6616489c6834307c40a581a10916122458646c7873e2dc20d0cb990d8e3c340178f1f05e62b647848be517be08e45f781a097bf052c6038bdf1bcf06345b341a183421b926f2c4cf09d52ff600b807c92871c9c4a18dfe95b33c2456c4bdf85de0bc429f823d04152e6636381f115822f7c5cc4bef8a560ea4053865d0cca198c36486490dee0e1c06783dd0aa12c365868baf047a2c8a5efc21304722c325cccba916ee00ac78f8b9905de0bc40e481710cca198c32486f716562ebc29f82110026006c5ef811d00f52f7e053839f01a12cae1d4852b1bcd1b1e0a582ef05e23b4c11d86c7164706345a946c785e20bbc769821305e600bc36387130cce29c60d081708d8f0bc41778ed30476084c771846f0a4a02bc6e98f1f03e200dc5ef8bef037e29c42a986c71646174c6f28b2a8d8f162417886c704fe2d3a363c02f13221b1a538c14b031a29c20dfc2ef05e606fa5f7c14b031a3c3a5efc03717de00dc1d283b71bca2f7a5f7cbef074237945fe4f0f85e20bbc769823b04263b8c29281f114e23c3c2a84a79829606340c78a789e1f0bc41778ed304763c7c0f88a71074a2d7a786c19102953bfe0e68f129deb0bcc0f64dfb9bf613aa5b8c0fb019d19f6153867c955314f472f4a7185e22dc46e98b32930b0a9c592414b82962614538466b8cd60c4a538c14b155229c2771c2ef05e202bc1084e8f87ae0c8a734c3bd1d1d29c65388ef506852c7623785669633003c00c80de96270bc477f4b0d85de0bc45d78f17167506fe03581be960f119c24a8e1f06d20c82580c2ef05e6136c03981be9553052c17882f3155211740c24afd944a288c771886895ef084c14c4ae98026371a512c3bf144a0f641ee886c95532aa40a5447b88f608945744af38c661ada3fbc3dd07ca1fda3fcc7f90f720f6c3fd4ae98a5a3c32554c2f105e6371c0078182801b00343324a7185e20bcc25780550315261617882f31cb90b7e26385a28297052c57b833d16260cfc5384255802e01ea0d0c1c103cd052e0a58b0d03420d9c58c41a182962c341d5802f0916068410983170d5e199c787414b95d2095455481a104260b7c5898f0315ee122c01781710cca1ab4579802f09160954554814b0c120f3c18a839b07622c1c4c28b1c95e70b7c19c8b1285bf0b7c58384b315d2095455481a10426052c2fd8609079a2bbc57b8e9b163a168c199858d073a2bf41e08a4295df11fc017839b14d326440b842df88fe2ba412a8aa90342084c16f8e6915ee00bc0b886650d5a0c5418983b1163a14f473783f514d22c02575c49706390b7e12a8aa908fe2ba40d0821308c2398c73783f516020b7c57b802f02e21994356802f08fe0c4c534c36316310b7e0a5860906660f3a12ac25505be0ed458e46f387ea384a16fc25507663cac57b425595e63cc47918f290cba19fc33186f70342084c01586650c9203440678f271e362c7458c8f110cc21bf457482df14d20bbc17282f305760b5427486211e662bbc11e8aeb03ee14d429880e504aa1a244a584f70de53cce7918f290342084c01586650c92033c16f82ef05e209e44da4f319e463ca432e867f0cc61bdc0d082130056199432480d11e4e3c6c58e811d05be0bbc1788af3057607f4575853f04223cbe009801b00f53c6e16f81a104263c6c2a982d515e53cb615d82d513bd3ca6574802b0342084c0b88f27891611fc57b833d16253c3e574817085bf0b7c5794f0d8b1a0ed42a842df9e4e2bac5748f0d1e1e3ca40d08f09162611fc1098ae9005605c4331869305de0b7c4e380c310953cae24883069e4f3cac58e8f091626068411e8f269e573c24589847f0342084c5748f29005605c433186f7017e153478d82491e3e2c1c1d4872716313ca678485fb0c12) (q (ReplayFast.packedGroup 6 0x29861d48550944b19fc31d81fd09962b2a342caff0933012421cc03100bd0cde24a8499092e0cdc0cd8a73144a10e454f8a608873125424c8497033629cc51284390d0a299a21cca2508712a7e10d8b7c9517096410680190cdd2986224844b156d1a1619b8497044e2df222ac01903110cde22a849709320cdc5d3858d0c0e12cc2fc85a3159e220222ac607096617e419b85a3159e2a7a21ccaff009219ba19bc49709320cdc7728a8a866f2b3c2248455066e266c1ed8996866f10e456783370932125c273c19b14e50cde57184970932115c24a84b3066e2bfc6d980490cde09345a080a903f61a1432484e71d360c12273c02b019d115621c8acf15c6125c24c8457092a090411e8be90056029c22a80cf0c8a19fc0cd8a73066e2bfc5a08eb71b65115607c8a73066e00d46028afe88732f5c5678ae3089e115c22a8447096610e458b8a61060a09045e3802f133626645588367096a102c35486fd09cd29862278457014e00b47388315153e1a9435786c90c960e1c1c480d107b6266c2af8a608873111c5db80a7005a39c418a8a9f0d4a1abc364864b070e03441ed811d1336157c21c4bb7860a2d6e1208af182620372567c49709322b3c5d38ee51e562a2c1cd8bd6959f125c24c84b3073a0ed45678a8a95c7126424b819914cd2b3e77d8304956f2d047458aec951711242258b0b1d162eea539c44908962a2c7458a729563113c223844b06260d8c7128bb694cf11242258b5b1d162bc2346c23b1ba114ce0c8819b14e5116e11d80af087b00dc06f435f80d606ea1a6c34d042a089c59c434d96a2086c59a430595c60d341af830515ce378c0918be908fe0c0c22d8631024611fc5f4844b06fa163428584b8860b0d7c091847f060a117422f8491158a00bc21e8acf06c60c4c3528dcf0a662ac40e681910d462ab2299c1c50dde066c0e7819114de3a9c556443d888e112c1ab435f899a133c567835f15610c166dc8123060a0c1c5624305860a0d367878ace860b00bc182847f17d2299c21e836306261a9435786a91b9e1ac431d86670dfa14cc2978537156e2f2c5588063038a3954377834d069e05c427589bd0586041c15484f90a1e1a325e5c1990322066c55d8aad179629ba71fc44b06f9378e22484470a5614b45698ec3156d36e67728ad2978f11242258499092e2f1a605c25903053016024805e97ef00cc73580de978f2f1c7458b1a97d311242258499092e2ab47458ac8976f11242258499092e2c147458bb697af11242258499092e2e4e57d8e8b17252f2e024825903aa060a5dfcefb17392e9e224844b16423a2c5e54b47815e083a58bc4490896126424b8b111d162efa045c3ef01152b7629f80af047e083a0d8c48b0361104631786c9070e0e1422b83450639048e20881231e562e9a54fc8510892302c521485188922e22091c4111dca2fa41cd848b005e048a0a0c043093a0c82091c315024610447728be9088e291c0a08bf710a2286a0a0c3ef1e1e2f5a091c6a5024617e42248607088e0f6c1f28a3d148616ac0a08a45081610d45fb414182460f6c22483e514861b242088ee517d2157c4cb8b17070e14dc5a38a9f15ba030447684490282051c0998851142d2a7e2088db9015e2a7a58bc4111dca2fa405180a701522b745a38db9153f037c12c8033162e063c54f4adf8a562b7c6f144118822111c2258e2517ae30141b2889117ed302e1ed8a4c8823302c2248411142d302e6058e3f076a2b7271fcc0b1df60e745f44b8987ca3b9a512c04b1c7d224630085f9088e178421a488f862e16d40d8435f888e112c03984db06bd21de29f820e8247048c43b86010bf2111c21a885110d6219c1c08be91cce14f42f04851888e10d460286010bf221445d38f2b0bc12146787836317ad10462fc86070b462892091c12317ee111c4288bf7088e1044447485d9d761762428c40b1e3d048e5fb8447024622447888896906f173c441480b8892111c761412390a22e2441b8123006e086c6e88b4682472e245fb8141028e111c56e8133024620344058409100d21464288bf70c0217e40a081470bc60904099885c96d7033c56fce8d0aa5214630085f910a2178c5fb8f1b17ee111c790485197ee111c5b5883710a2217456f8f23111e10944484f23881a106444b485d888e156c7338be9073221ec43e840d101121465b5883717ee18042fc8141028e2e24099823f056217942238f1b10ba214415e88909e43223c4488f1f883a21ea78dcf1b112e1046208887c9e37102c788c407110520de5fb8447107220dc203883296d72dac1138b889ca3394406546d587d21b543534f0f888e112c7124f098c4213d40b08885910a0bf277fc61f1d3e39ee72d851485ef188417b48859cf61a7243bc44b089221dc22388851c4a21a41a28bd69df711242238ee29dcb14f47334ee381620e42761c30d1c613ade12681fa933b10b40aa861305aa3adc4ce4c078b8e04641594b3785aa0b244254adf90163b9440647f98c5216aa2d6c6270b591fde3fb87f895970a940de46cf8c921b3c79080ce958312943374abd88d20622559c867155f0f9450d4a7188ce3882535c4db06b929a60ea8e20936b11641a84969886a10ec341c10f080519be12c8188868f096410641b1805e05c208ac1b1022a0ab20bcc0a9043607f40bc817085cb) (ReplayFast.packedGroup 6 0x9641244637804e017431b8170985f339c7b78199031a30ba7b7cf6f18a9339e0cb819b031e339a7b8c47f090a122c6c8480d838620327b7c191184535667b783bd074e35627b7cd51075235227b6c0371b990d3e35286b1069d3dae1dc80f910cd09460098250984330f40c88c208aa714ac2a94f699ed231940c88c249ed3063c0cd8cee9ecf157c56f4cd98336063c66c4f659a1a070c6b6449d8a9212727b1c02b18313d860e28c34901b018c1724153901a054a7acc5ff0bee179273dc61f1cf53c062068a18945b3d84516493f9e0224fc7ac4153941a054a7b0c86d07c6286a7afc8df07c2201a7aec62105f93d667ac885e9eb718842894e5b9cb6144206dc0af01b53d661ef88589eaf222c4ff893f10b1290e52183db110127a62af85a687ab2e241ea887990f221f2406ca0d02ba055c40648fd91fa0af416a88c691fb279415d88f8919706ac76d47e98fd20af416a88ca8fd323f415d89e88fb71efc3f447c1858627123dfc7bf0f820b243ed4f55880a0fca46ec2c10586237269dcd371a860d8c69d46118c3a18423dfc2bd05aa1efa7a9cc9b0442346a2ebc6ff0bad127605d83948087010c24e4f31865a015a4b1c3db12c525861f283dd12c109560078254917b22f479846118c22282a7a8c1ff02293d3e46b89cb0592282a7a6c2bd1181226644c8f4f1e9a224a7a7c3e507ba294a7a6c3d911113d2e25383309e93137c2ba4f478a7e0832690c61b0c3a281a506c16502b2057c40249cd85b6283a10ec21d1a41236650688d9059227327a2cd451936089468d4f3b86123cea466c2b7059a0b3c466415390be054c46b4f438c2e298a79ec2cd059e23f279cc4d306b53be6034806702a12f9626a81ba90f30f6443c4081806e3724040493f87ca0f8c4fd48bd8182031445e493389c2138c4c9489f815e3be2171cbe505c5227644f889d0576241a44fc2cd056e227a40dcf39103624cc49f4f399e723cf44984f41864e0f2279fc10d03fe0ac257dc16902da099224fc49f099114162828afa861b00dc06d4309861a0c241e44f3d9e7224cc40a4f3b9b7a0f3a79cc3e307be2062794c10f0729378e04c8150925b106c20e892c8d8b0f3c79483c887e70fcc3628de29d4310cc7504f3783fe37a279ac0f304d53cce2fb86050b45195e32b844c9e6322a4061896c9e5303b41ca4e6183fe3982520c3db14813c9e49a8421124d24ce1f083e5126518b6316865c8b9b173432d449d893a0c92791c3630e1d3c8608c811107293c7e07982689e333c643304eb79d6e24e278dc0c102013c4611c83bd111d296600083129133297c44c83db14b13c2e02881889dcf37841354a519dce226452883e114bd3c064318a0907c227fa77fc0551c413a9e0288ea69dcf3b9c44983df10fd3b9e1f283e314953af640c83d9102d3ade1f283dd126d24e640d893f07b624e2758cded0e1d3a9e12d81889a6302bc1064717816a0e5a316c0a70c591c0e38b8702924b0a9c698491b924a0b3c15b891a924b246416189249d4701ac03e4e8d86e6387a733c52d014a07f2428c0a510a1392e230845d04b219bc00c82108bd305a42f441798a6e05e2172c21d05c926f624189bc965708dc595470b8c421c2a71dc1611d6138c61d88be891170f54445488f8916223a70ac47d1d2d16b617785ac9bcf09047804de3811a3a8a1f9c10707e5376e0b08ebc9b73058c71d4d7585da38526b4c48b1ad122de0ab88b684f70bfc13d46a3839a1a8a2b7c4470add35a601783129acf122c1dc888e95970ea45654be9890e0c525ebc3f506b92f2e01980de978f161c7254bbb893e12843074bb78a7e08f42b54a69894a29a25d3c1ab180d2e4e00d8013025e01ea5a0c10f07fd2c863068605089203c41e78b1b809e054258bc29703092c160a581911bcd1e6e2a1820e8ea305a418484af01051d3e3a7875108f11e5e3cb83db0f352bfe57f836706c635d257fcd6906ca359a52aca5515fe25fc060885895ff031c061882c94ab201445680c511a122d615b82bb116922ce15b82bb1165222e445889511160f5c52a4afb8a0211e2391c6230e452ba627086130a250dbe04484f506dd159629f8564911f00bc4474ae380d606f256fc6250b452b3e27a8efe8c630e7c1da83b30c622eca565c02b04722b7a428c52d03f5139e79584e68d4f0f044824567847a0832273c56709ce0c6c25983428c633b945ce45678062301406544b98a7e159a23dc22104662ce21f7c233045a2d421d1cf0b12d90cde000831481972b2c57d847d1e1e2c142738449088e032c58883ab06c20c4435586f7066e2c2c1e083ef14790cde224844709660c347188efb1dca2bb4182847b1641032e5658afb08fa12cc19b844708960df421b850b023a04c41828391005a0c5435786a70c9618c425c83a310a23b9406580a716152b2e5658b1111233cac4484acb80723c3c5828b1b06ca17e430384b31b8e11842488e670b462c841d18b0b073a287a55ec6e51c861bba1d1c58d16410e461c883a307660ed45d94ab780322af21d1c39f07223b941d98b9c87230e442308e67092222441d14391867e11242238ab715d20e4255bc19b073e2a4a1d1c3a318020ea45f143a387760e8c5f94ab185760342342c44908962e4a14dc2590535139e273833b0d092a7e0188dda94cf1924363c0a70d8d)))) (q (q (ReplayFast.packedGroup 6 0xa7e2bd8587053d32f665e83ad196d3dde255857b06613cd60588bca9d7f15ec1e64ead99720ed46c94e9993da0f7c4f545658aca090a748c0751b911b3e1cf86ce9cb718942f085fd15bd38b61f0897e9c3b161c79a4d598366171415a445188a23a2a600c1e303d90fe626b83f906b92fee2a0839486eb3e8435b407180e20dd41ac4be38336311a5e8c4910ad92ebe29e8ba987ea0e525d0c223046a08e464a43f187e208841198d2487e332c410d8c9887030e042f683f0970b3a4404d4b7785763a62093c1030592049a28cc6250a323f125a9c45f08de15b245cc8b9119a237445f41f383e6346a5a2c4491d7d29c62a18210878f0f1c198441980663e6a09ac1d514e21a8a04dc09b026a0282090c617020a106409046c381123ab21b7c0890d860dba59dc45d08d215b2592ce5b1d3d2c8e30f8e2c95af16ec2f249858abe16a24a2cd591eed245614482950fad23fe24e8f0504891bee233845f099119ee0b5867a88a3377c2b441f9978e2e2467241a196ee23fc0d081cd164906860fc82a7034107e60d0814b164607e448a88ff03820bcc22886fb00ca09045d481ed175e133c2858f9688a3245410988ff038219fc4a2845108b205c400281fc83f3245410988ff0382052c32e8dcf0cfe06345a9894508b207f40fc800b02ea068a4a2c67f1b9e245410988ff038206a4032800b04822b5c0fe491582960bbc17882f3034224545bb821b128924560d088ff039a26120d0c1a1167523fe47f81a116763c4c4c248ff922a052c17782f3168a23fa48ac2f105de24545a2cb7703922ea24c2c98516ed2cb616489c496230bbc178823b04112b5e2968bae952f05740b087b48997133c277439191be28842128a1a8197132c1c881230196066c0c8802b152e2b5c58844cb968a0e442458b85152e38fc2858ba10e0e1aa40c786fd16222fec6f284eb165a132c3514ba1888e112c7128bd106c62fea5c2c02f07220d040654b45867a2e821d4c5211c390e465c281c917f5032e091819b03222a5c06980cb18020ea456b8391047216346624ad79cfa2b5a1d4c52d0a562d144058be28713029c1d4852b07113f5e01c807a8227044c05e43f188260fc27eac57b07913f1e17985070c1d045e08b8fc69f5b00c47d642fb85f617627e9cde9093a377a392c1191d660e4c3924fd182321c962e382b085f71c9435082fa9f9f15ec6f74fcd8e36164a7e5c6fb1bc93f261da8ada9f8f044c0104f1f9e3e11e27e2c4bb0c1d100e0a284029d6704647594fc38c362f327e0c5bf0b8611e27d8c4871f6137260088dc89f7f111421f8a348007111422080029f7b2bac5444fa99f523eba7ddc3b514d93ee6222844100c613441a84f9d9f4a3e747d54fb78c5215ec2d14fb597d63ece30d8ae08697391c5bc40038d6a18bc36086a50696000c1894fab888210fc7d54fb1874a0c547298faf8882110c29583829f5b01b40104fab8b9e10ba7d4c6c90da53e9e36b86b69f4b111422084cd06913e8e07c83e895d711142218aea9f431b5c1f44f9f8882110c05383849f3b1ac436e4f9b816200827ccc041063d3e5e2e8848109d1074e04681d29f2b155c2ae85049f270bc42be860e94d701cc53541bf802606fa77ec015003a01f2667c583079d33162448efc9977333c65d8361198915062a285410c1d3e4625281888a7714ec29c860e9f1f035406b8e869f1b15e42bb8478813f058404f4f8b880a1c8a7c4c4c70ff13bae0b0805b013f3bac04f4f4f897e3d3a7b6c5bb0b6e17f456f855d0d8a0ca4041435586aa0de27a7c4c501053c7e00e835c9dff155c56f4ee78af60f3a75ec4ab0c1d19ee0b481e289f30b0c16789c686db058417d41d389f20db433d81d28be3111417684f90be2074a75bceeb0139391629e838e920f051409944c3920e391448944bd897a130c0414ea181e62f1c6ef8b891dcd1a561518de88983157c2f344bb898212ec041467b8d2a19ea069c4e70245033606980050199211e1478277108d23ee15e88fa91fb23f47a748d5883e101c46a4e8d877a264208fc025023d2b2e2448aca96571204595461b82623db2308c61b0c21348630c8d209c6300a47184e858b763a82672c5871e3d2e262578efe949b134c74646cf814e1b3a440c28f0522220249cc9391d6e3af2497ca4d125e27c2526c291052a215a521cce50322356a497c28f10e121e64458879148629323cbc92f0f2e1d5a497c92f0ea60f743c9492f87ca0f643a74879971221e240ac81512620f6c497481787a60f8440b4ccb864e2f1a396c72d1d0a0ecc1cd8cca9483290452549f993f6234420689f88ca3194417a46df8dbe1aa220bc4170846291a7c3cd93032233e2643cc87032232e2679ccf30322363244ac29111293e1615d89d4985b30b47c1c19b031e33f26bac08d1ae912a625481849483290443f888987a62222520c3e114813e064dd827d10bd39de66f818f1891386e2688e1b0ddd144e30f8e770a253dfe20285e498633dfc0cb818d18613dfe62b818f19d131fe7bf8cff031e31fa7bfc19b032230c27bec39f075e368a663c3b5075a0e746634f7b876a3062616cc2d032231f2675c197031e33aa4c8c1b1091600bc4c84f7982fa0a827b7cf6f05413dde64e8cab074a328a738c0a7074e39c22dac1b10b6a35a27bac24b01b609127b9c24b1edf) (q (ReplayFast.packedGroup 6 0x38323bac09500411dce03b807508f11dbe246853d0b3e09042b5457f87922f1c2bf820c8edb387c22f8e9c8ed7000400480ce8947071424286af0d52199c37e81b10996084c2e58b1c88db11b425284a300ae00823b4c5bb0bc116c630984df0b611d6e2108fec894f129c75e430986123f1220cc30908311d4e1848fac8e930c247e041178612045a085c30902151d1e1848f4e8e8b0c247b644bb861212ea3a1c3091f191d061848f8e8e7f0c2475a473d86123e5225ec3090979141618485048e770c246d64573861215ca1f5c30907d51ce61848ecc89f70c2427d45e9861217a239bc3091c81020e184808281df0c240774479861236f2010c3090041007e1848478802b007c00a80de8e6b0644653471d99b2308233ec4c70af61fe21b6c61706d90e861d68b2281170e8404543c789560f1a33dc165152d195e0368fd68bd715dc77f4477815e2c42239c309039e0284743441782b2195a172c1c305c90fce2148416820f0ed47be409d856e237200ec78306f6027433e874101420074239835b1d0a041c2f583f30e7611dc3bb43f38e6e027405083f308123ae43bc45eb81421df439f84778c4638ea083c7410cfa11cc00e835b1d0a1e143c487990e6e02841a28f55013a35e423280151b8e2bfa04ec4770e821e0c313867d0142041c33d876b02ea38643bb877d0efe02840438163081202743bd863d0bd619dc38e467b82da05a470e8749020f05b40b4867b08ee02840838e0d0d3e190c6ed410788ee0284083876d02ea1cce6ed85db82c218f432086770d3a1c742f582fc820f1e0c39b84770e82189c33e8e190bb6041c3cc45db82da05a470e874302c2028404382ed0bb605b40b48e1d0f26039c3a9447786121cdc3a087830c4e19f4050847708ca11cc2368739056e1ccc70c8f1f0e7e1cf40ba87450e691cf639d816d02d21d1c153873d19b51d1e39d816902d6335c39ec34506f61cf239bc16d02d61d0444387470eea1cdc3b7874102da05ac443875b0c821a743b48e0d0ee51da60b6816904da09dc33687688e8f05b40b58741110e1d1c0b6816b0e82221c1f287728ee3040c777476582b239223adcddb014107ce15b81f28e87110c220879083e709bc0f947418eca1d043c087430f3e0af43b947438f021e5c31180a10ee210843a180870e621d6a3b8c787057a1dc23cbc7810c4605940508797057a26ac39b4797814226ac3a147838142073c0f647418e821e063c0877f0f0610843bb47838f0218543bdc0a117421ce23a0c7410f3e188c0508e3b0e851d063b2877b0e82108420e87828e831d04050477b8eca028475c87418ee62c343a0476582da05ac156810d0cfb007400a807a82f314dc33e81788eaf07040f7474588ee05b4232847302d211b470e8745052e1e5a3a2c16d02d2387423b846508e611b433687968cf709b4147829104ee1d1433687568143028433d837d0142079477e47498efe1d241ed877a813f022404f476399d206446b0476182ca144a3afc1611eb91d7614884b70f150db615e836c8e630a3c775467b812e142433d40a18ec6028420281ed0ebe108420487650ec2189c56b40a18e621d8c3ae81610c461134375864103da05a439180a104da148467350098b76178a803c61309c21762802c15b00b604027b0c521099133c6678818f18d1352628181e29947328c1cd839f1939328e65183b31a91394616f85a90afa0a6228cc3090a310d7e15882ad09b20d7a6c5c1311b0f01b47574d7f8af212c26b6c02d014e394418a4907827e241a65ac02913792c8e1d8839d1b0d22161d683ab0732362a3cec2c9130d1e560ac815702aa1f923c7c78f059e0b34479478f933e0b54458478b8c4222123acc41b0e450b7e31482de8eab3d8462b474f95fe35e46b683611afd1d3627b87008e130da41be46e98d921c342a94125859204922ebc5d70dd111d61cf8d8688e30e6465a446b96461c22090c2d50241118e16a8eb883fb14dc0fe43098eaa0c243a683e10eb10c263aa830908ea118c238846b0f1e1d3c3c5478d896e1c023aac78d0f1e1e54184879d07c61d52801c617013d1d661ef87588f1f400c3c6874d8f1e1d32801c3d307ae1d523a7c3e10e9d07de12080d8811700bc245836103ee022a336c57d04c907f605482a703fa19b472a5001821a0ab27e5c6ef06c6373c7e54f15844e06c21c5c44308820e2a466cf1511993ffe266836309d53ff66fc83149ff717f42f985a693d318944f444d182ba0a3c7ae434f80c613441a74dbf8bfa17821f9c40907e52e8604381631b7e11321f8cba107e13fe612e81889fef31fc61685d51ed10c262bd83089feb050c09e81329a0f34546bf81c51a0d34560e181c91a291e3e1f283db1fea1e3c2bd878a9feb0f6c184878a9b6b025c6da4ff3821203540994ff18a8a0e3a7f7c4c71f6d3fb626f85129e2b0b5445c48cd9172233478a4feb8856238a7f4c5bb07293f9e30783fb17f53f962048423083623ba2bac42502b215d26f1cef91bc53f8e12082a293cf15f447dc6250b5523662b084929193236447d88c905aa279a47dc2bb11f52c7622f8b1c9fc338747efc0bb1bbd294e1f08a529fbb03b475f4fdb8a7a0e527ecc6050bee16aa7e2c5570aba11e27d0c8650586212a6b7cd6f195a0ec46584d6f87660ed46b742db85b627427cdc0ed0799) (ReplayFast.packedGroup 6 0x18a440a87430b490d7e035835f03712a5e18083031ae12a4e2568ff8950f161c07985ad0e752a0e2af8a7d8c4a178253bc189021603bc0a84a73825e04ac0a84a718a86380c21a4a6f9ede0a8a510c0391d45285e6a282391935081e103801e934700e403e49a18b5a01f20c5c4470315253e036807c87ff02bc0104117822e0ffa4a4c0b301e91226242848919a9224623c83ca90b73e9c1f348518dae0f9a41ac533041920c64a789f51aea26ea40bc7490801074e3a481d290170444010479b81d602f23c6cc070939100e1a985c308060de23c1c47303c51d5e028804d02a1112e05d8549068d011e023804508951ce667283928e6f121c74b471f844a214238bc01b01bd1c460ab82851e351b1e11c8e8c8d0b0d6c1ac84d707fd032e06587828c97032c76546318196205a253c0cb094d146606585188c1f032c6f1460b81963f9a303c0cb17f518060658a708bf3032c7e345e981961e6a2d6c0cb1df1150606585408a77032c29d457381963e4a2a8c0cb1775150e06585ac8a67032c2a144e7819615ca05ac0cb0169126e065873888f7032c4a444558196383a0f0c0cb03c1112e0658dd68893032c38f4447819639921f7c0cb0bd10f560658e3c872f032c39b40e38196038a1abc0cb1c0d0c160658dd48527032c3074151819605420e9c0cb0a821c5a0bac85f07a6216a0a6c17503a503f61f089a0819703f42fc84490c0e182c1a080ca81fb032c1a08abe81a70f0407d88348197032c06980fd150d034e069826d0bf21124303878d005e032c069818d14e605347728a93073638dc35286af0d92192c35386c714ee29bc11f883081fb3cac07e40cb81a603fc136835701961124303844710f22bd44f484348247216444182bd109d03f6069826d1619034e50b80fd02462a9c541859f01a5048e2fc84490c0e15340918a6f076a21e41ea85a3052614b429583ee8527153419e82928247153477d8a930a560e74091829306ae22440654293950e00bc564412388920f52069c1230a66034a07eca1701fa2a0a0a3c461099103f630085f9028e181c07e8297060a153414985a30a4a14b429584bf031e0e5c5a18b0b02da19bc58b878100322bcc10843978892111c405839708aa2bb2182c30509ce167c19e847a860b03f42fc8607060a09042d1833d14f90c161828b110c610c16182859f15cd0a4e2c485f90c0e15342d182df067a15340a68a7d004e1d5c66240fd8b1205341ab844909ce12cc2cf84c7004e0cf453e847b0912288454b85510e1a1c4431786490c721b640c786850082112c5628efb173a0a4c1e080fd06460f9c4d18e49093639ea510c5890b3e11ec013814d132237c4296852b154607245104aa39702202c59c447b829a2ecc4c8847b171d29f63188a7d17662b9c1cd8efb17e529f631883b1073a2efc5624831829a11244cd899707b62bd2225c14d06ae112c07c876b106220e441d8acf00b9139e2fc86070246168c29984e6942f2aec53e8a1715462d5c588c19b067a048a551c14d091639c45b18ee510162dd45518b3495772aec77d8b630bf2112430388790b562d4419e8b57073605344c881c916dd2a8e2438aa2961b17e422486070f192bd60a6844915af20cc41c83d310692b4e75281e51cfd2b260a68a871be22a9a1f7c449088e29dc7618a92829b0fbc0a68abf81a60644091414d87de05342cf8a83889221e223dc1c9181d0fbe1f78b8f046611ec5a68ac915cd0fbe11a847b167208e455f80af04262f2c11a847b167205341f7825915050fbe11a8239157e11ec59c80af04263b4c106846907de061454143ef8c02051c15981d5150505361f7814d08f62cd4564c21306ae227c065447b843607c423d8ac88f631ed43d883d90f712b261098abf06ae2bc40654aad891a0d3675484691ec1053656b8ee504da0534224860708962bd45568227069a2e0413483c11d162df2556cad71dca2bd40c6822d0892112c5568e8b15a60f045644af585060a24224885a95e706dc1594aad845a2ab256bc22f044e2e3a1a6c26d1ba60d32551c2251cd1132e0e284ca87df0fbc55d8227157d24161e08a2915e624120bcc2a702f12a3e0ea81cd03d12a0e57a818f150528a61e0865e944311242238b491d862fb250bc0f901f629f2299c1730a651e362d388788ae315c430c878c86af0d5c510844910d338bc43483e1142d2886436844914460f5c50d4a19943210742038a28943328842058a1891c3238420f8f0091c3238420388de8c17168c43c43579c7e111c225860b06ae2a8c290812317b62b5c19f819b151d2a8e290812306c20d945d6833f03362a8a57fc00f17f92a5e295852d173a202c59f460b8c16180478784dd152e2b5c5ed836117592b5e1b38365172d2a5e01c89ab839a3a8a4aec3950a7a16dc2f1493788421c8a46ecb3710060af44024819802237ca40bc0311d9520562b08559003d1e7e3cf882107ca25723cfc3df07c2209a3cccb89178d1e5e057823f01bd0d3e1b1834f1ad11e4e60382108aff15fc07683ca8f23108475c46138c26137c77847899b5e32da093c155085a049a3c3c48d0ad91e1640a881710320f5c49b478380a62c6a3c0c4c5097e007a08cc1190b8e3bb41c982b08eff1084724477d9aee0d946be407380e6136c0dd477b86ba135c2f24779898e39423bbc6231c72))) (q (ReplayFast.packedGroup 6 0x2c4451e89370c2e266c43e87f3059e1cc404f8087146a25641bd8db506e6222455384df0b5e1c52238c2cf149d0d6619f889d02322f2c1ab8aa906b2102e6d7840b075e11c2205cdaf08ea1e221acc819006233a403d4357913a0d04799877906b1048e2fb8584823304646d38e6c82330cfc1a088d9052e0cec44e8819003a09b408c85970b3a2aa440a81ed1de60dec28d8d7f14622a9c3a48357086a05d46e9874f0a661da4091872307b6102a299cdaf19e60ebc6434119913a0d04799811906b307b40e68dd6823309241c983410be63ccc19f88d9052e227440c801d06f6148c16f85bf176614cc3008579023206cc1ac8964902b15641f58aa71bae13640ea8d7f1029031e1f580c691d327644f982bb11d123ce4ea88f315b228022f1ce890bc5376e4e582c31415376646484b70fd1375e01884990f05275679688f28f2727b44ea82bd145d1a0e3418da5073e334a341c39d076a33222dfc89d103210ec21a837b0b7e37643c945bf8d063acc2df82109bab0fcc478491d923a1c8c49840c797520e5a062c0c7018a201a6e9cb1110d2288c1eb886c8e2b05d433d8715147b293c7138a4491b71fa446d440b948a102c51e4dbd8062206403e4997932e266c1ed88329b5b06cc76d4dab846606c2463c02d1d2902ce05988c6896312c430387490525369e0188129025a192a5ebc30501bd29062be85a2911322245204ba982fe35fa420cbd708de2ea21aecac506b90a26144828304e221026cfc4d309ae0f5437d45a58c4a16920a0c1411ad12b162698ac48bf30e3475f41e18bf23a9c0f04d958bba17ca6bcc573161503f61eb80fc9adb19348024c9785060a2442c4bb391b22c8a2c0c2f10b01294e362887894633ce41ad83590b862a9a3c9c35b06b211bc3c948938afa1cea16dc8150b4d06f626c82db037922265188889112528c61eb8a528be717f42f985a28bff0f3c1e480ed175d152e30285ff0a9614120a0cdf90281051e2348146916b22d44dc827d10b127be00e805f1766007a479c8c311e60af446848ed91e223b41ed880891cf28cc4f882d511cd23964728a3105aa27ba44ec0131cd5191632282330436325a322cd23044232ba208c4110c89011e00b8046906b0e9c6b647458b6e3fa2216c423085916c644e82cb1069132e24284ca882b10542d845018e8e1d12201c5010805159e29f85669aeb00bc71b43c780a60f1a6b8c3f508be0d7400d84610729357e00e801e888f05cc223476189ea1d826a9c4831f9535461818e1a9a8b161c750473b95f61cea674c12f025618c247cc42711f1339e61f842d11e132f611982351955081e08882068bef0eac2fb45858b0a32f24dbcc071d85259600e89648bef0ec42fb40bd8a7e02f2421c9b710853386141828f1071336e1338afb01dd27364e688da912b2254147829514111cfe57d873e99b309e44e04cd786c6354a103c01d040e0aca463c0b702a1210e42b8277108522d614782771089217642e88b513060b044e548b5916a0b344bc485d91ae22d4463442d885210b4527420384060ab23b4ca4f13ba0af44fd47158c2e217438a42b18bce1da421b42078366081c158479d8f3a25c216dc2ab0491027604e82da99a311e41e6496589f625920afc15f10ad331625d8e78987f3b7c1c8841d083e23a22ebc6150bae1132610c42108362802607c57b11f5281650282928987246c2614bfd8c4e179205ec53d01792fee3ab8e2097e724b44984bed87ee10d25edc53b1d512efe14182910fad2eee06a80d700412ece0248d7e975b16d462d4ba1832e063461248ab91562e760cc8b97832e31924fcc9f9033206346774b8f982e063c6424b7d9c6a312a513cf1902e124a60b98185088f052c2234927902624a41f089268f331e6470e492d925a3c9a2ecc6170bb23aec76e49f999be06446a048d591aa27e2162c2c5115922ae624819b1a8120d615c82d1115517c61598111106a0aba046c08d0be1245662988e18336356a209c863144e286c20988e290c73f94470458380da0fe2145c9150b060a0c14588628b072df43eb44b18b0612c25c0cce1032235325bec295052220b25bac2010f35178600e83090bc12dbe0e481c51a112d265a48c3e95672acc50f4b63838a072461b4b57860a0c325a8c213050d2d3607782a09693070c6334b45978e21e25a1c4d90525225644a885e829b0d140a64b3f886e1da421d4b399ed2072463f4b3781e6161c0ff826a901f237440745338a7614cc1244b3587ca266a4b2c4dd003d17062e285c10f012096412896112c929de252875714ed17de2c28cd083a7074c14945a78c0a17dc2d34aed9fbe37a21abc2ef05260d5c5764b238e86168a58dc5411cbd16062c08292856b17cc15a4b1190d2286a564c2f30526161c5644b0d8c4a15ca128c2511b612c2e223818895eb0974149425b82ce0a8412d81508aff38042bf4af3817a00824fbc9f714152bb62e0801e940b2d142c1801e93ef21941ed8a0482eb05d442c89f707b627ea258c329096105d60ba83e107ae280a573c37b1d152b3e0af87a895930bcc2538e2a87772b241dc83bb1aa12b266a583bd1abd1fde1db8ca48b0b0ecc1da83af1b1d16062c28581003d1ec63fb87b0958b135c1494abf9b8a16a255dcb451ce92a9e2cb859d0525022e6d38d951b3e34d40458daa9547) (q (ReplayFast.packedGroup 6 0xb6616582bf05b227423c4c20d0f12082a484c0af1a62151c1044695837e01fc4d98210853b1a5414e40b7841a082c05b896e858b16c44b882c51211262e4c589a51335275601b81bf01bd0fbe0b9814b07dd27364c9897d057a25ca3e2c7c5197a285a4c0c7d713aa277a4bbc5f5145d258e5c4834292c30ce41bc47df932234da3edc1ab0a891f161168227045e32c210cc2191e89081e106820704151efe3ed87bf0fbe0aec3e248b3939a1f5a09cc62105fa1cc434d81391ad9209e6da81ec895315a46da84a8904b25dc4598980902f0ccc5e3410f9dc6043c40b4469868e11a43374753803a3cbc3a943d9904a25841ec882692c320944b08962904717b428947f189ea1fc21c7c38f0e590f661ec83e5104527a61df832290c701d403b8020885305cc0a589e8815b00dc6d88681015a0ab2209c8630852104a4a5c947056e252a4e3c97f138e0b0446848179cc63b8c2348816990f0ddc1a140ef8e2e037c07780af04d5273679e89cc982332040c78d0093ef066c0c88c32919b26446b548559f420adc167885491730b0c15b89f68f3b0644608409d8f3a22e4466809c89532e240c184a9009a0de23cec8cd0f3a22e23bac0910ee931ee4be88cf0582271263bcced031e316a4dbc9b71bc102ce0598600988b38745318dde8e2f004438b4c3b984e06446374b3593c6282415d88f693cb09243c6872c93bf2cd441945478a8e3b6a442c5bb1fe107f663d8c4518c630ec0fe8c76874322141d049a5933210244c444f989f2280415b89de931726944c58407131911d623a8ddb059e0adc4f2441390c637542094a058bea2812238c47113f52fee4bf87231335260e6ef8878905720ac41f82bd105911d623a89828a8b301c24e854487430e846c7839b1b45151615782ad0a8a3c8247ac4b71c2d10a6209840f085223d25f2c10f07f90e466738390979731cc0c78cf8940b17f43028a04934b106c20789a494c7298c24e4bb399960df2531cc071bc128be2fe86050c1228123c6c78d1e3928b64f68f8511c5135e26b8e1e925704b44d0490b825e04ac30744eb945a13aa146c90b12560a344094829987e3fac517423183ce146c0f14219905208c410c8c94905332c410b8d2488f711ec531882889db3ac4276482988f620a2336c53f0cd92d2670989fe9667086c59942fb8c2e0bea263c579098d2d0e5b18b4896032b14709409581e20252440c4cf11011fde0988eae812b025479843bb877632743fb8caa95773c4c5a18ae2945b37b4189421f843e08dc64949ff945a27fc1b38cd6945b353c6ae83611aa9226e5808aba912f223444b83d9113521c65598a2d07c20f7c43849f19d3227c25a3cd4d0336312a574cae90a4207e41a18b4583ca2e22588c2111e3a3e6a574c521185d2b9e03b80750e7d27fe6a583651a8d237e46f89eb0576274a440c4851bf605c214ac88110b20a544ff4a87836a01ea531c1b3003d27a606a83ee836b01b40da84dc93c32f1c4f449d58fae23761ef83e31071203e47e87e907ca0b223f4c8dd101e219415d885485931fa41644979888e2fea4b5c13100fd24462488f24898f17f42bb896483f307bc26381f9122227543fc44c7898e07ba488c1f91035131e0fc84c7103523fe2a8801e891f123c73f48538a12025c0f148299222007a3b6c3e5100d07e64bc81f910f11d56573834283f3232453c897903de007441481f9007230bc2568ad910a6186c040837b025204b447f876d11561d5c54385171d0a09fc49f8a6305a60ae43aa805b0fbd214e0fc88290072371412541f995d2232400e882910a600dc58881f902fa2a1c096816690a72c444148f3714f225e445589e112d6214a588cae914f215a41a14ae994f230ba56cc1d503cd29e629081ee90a724fc148885294c70b4c15c885494bf0f3443c49e1915607244f04a31805200b460a4a0f891a13224f9c78109b3135426c80e292d703fc07d896a90a31aac2c6885093df298c1ee8a5693d33c2c1e7496b833230722aac9e90bfa2a0a2a7c55508a6153a414c979103625e40b7882910721f5c1ef8832905325e40b787d707ca0f8c4cd4511968e36da235c1d917c90a26235851084fb0a2413e882d04ee20a213ec28f04fa25aa4f0cd610336315a4ecc7870a7a0ce47ea49d58af61e124e7ce2d130525e653c81ef1f12131c31485fd0afa30bc57f8b0a91b7166c2ca88da895b377c2b483c9079612b478547c18f8207240c78cde91b70e5c29d878691930bcc0f3483d85b22ba42f69006902b07e40c18b89030a03c466747c19892072462b4789816e0aca38acc071c2517de4648dd9096e0b222dfc8f113f60aec4ee45859eba0bf46908a5e8a671f044f944b187b6278223ac979057a26b21b9c2b7059e2762164c8db139e0b2450743599ea2202c15640c7818e0bc414c835904820cfc0324359818e0bc4150860905e60b7c0f640c79b7a031c19d8119968a0a82063c0c70af60d0419d8bc70532007440c8f3b00660f3c0a183c90232031c2bd834106762f1c14c801d079222742ce856106b2146c0f28ef309610d662b0833b113a00741a0881503d904667f785f303da20f478e8248818f0cec00e8341023217ac1ab82990afa2b7c2ae80c703da146c224803113dd031e2be80c686af157c2f98a82823304641ab83590a9a0cec136805902ea) (ReplayFast.packedGroup 6 0x25ca351c6a30df7275c1f188de8d47169447488cf138a0b044be86038abe164c1ab45a58b4a3d3446745a585aa2cb229cce591fb235e2277c1cd15b101ce0ea81cd00e512b657f890b00fd0f2650283c888f70ef439b41eb83d633740c781910b4a311a13ac3f11321087e1b384ee83d71bec2568d331a6a1a8c623848503d61c1c13a41eb8a7212b46998d350d46311c0138485038207ac6e7865d02e2084c1f8821f1e0634a20f5c539095a34cc0f58d3503aa340c26781c1039e2d2c37781a71a560184301847b04e91bee29c84ad1a6607ac69a86a3188e009c0ea8d03099e12140e081cf16961a943578dcf0cce1bbc0d381711a5601841f88603806e361c09681290c051a8e25685a5868234ca29cc4ad14f234ca256c49917c507ae0f58499188d07ae0f5819b1a65123e2be85a483d7079c0f58ea50032092414ac429061907ae69a8ea500320a54290848f0df634a43518d03038a07ac23d83ef01c111ee64c83f10766264214ac77903d909d619e8d28843f0d9c5788d2e840f0fd453541f3843e127c14a81450266007403b807503e61dcc6078207080a10cc4388ec9130224fc7098d3b056e11ec3048a7304ea29441be8327190e15fc02c8ed90e461a443ee447b828a37bc13a837c840f00747638f3b19a2081c1c688711d922d22103c32b004107ce39d8ec70c1205140f98b3306f907ce39d85f50c0a087c76388790aba04ac00e857908f617f429c8295161a081c3a1849f1c3239140a28131194604cc0f981cd09b907ce0ba837b095a222402c89970d2207cc3f983db0f5d1cee09988fb10f11a465c2875e843f127c14a81330bce384445f85a510f2260433d801d00ee01d40988cd11c02086410ec21f043a32aa33dcfd310f1127e24f829504f912b61b88342835f16e40d7449f8266279c14a828a88db373c348429588da090c14a846d028a04cc219849d130a084c0e0849f130609fa24fcca310f212b44c88b80892700743b9429588da3fd47638133130a0a543138e190486127452f429580ea01dc7638133130a124c497827f112a0a54573873b0836012447e449388da090c1be85e70ab6241c7ac8133028a127c4ff8371092622741a1449f82662614438449380ee007403a8021039a23fc0f689b302fa0842236c145003a035c06a81311eb22ea403a8429025a04a424d8ae9092505160a2849108d9051603a8077117e04cc00e83331e762b7c43c413f8cf60bf2099c1330a4201dc4138ef502623d6409f8145091a39fc249c37d003a1dd447f414581aa26e2099c521104e3bd4099813f803a1654312837d0e8e1cf414941338a4201dc4138ef5091a01d400e86fb093e132473f84931fea0d040a28133027e23fe0e68c00917f17d46df48279c2214842c986fb1c2614841be8339104d180e0ed88be8b570a8c73082a08b27007464a41f3937e07cc4ed45518bbe17742af85510991160600e87471505124e2ef85dd0a7623fa236c0771b8d0e3e30e859286131b141c74145828a042423642758a3614843138e19003a09d422e845f09260c242c085dd0ef60a2c4ff88708b03189c2f28b05166509d6313801d038216ac30189951d9215ac2c0853d0a7614fc13a81a1169e2d9c5af89a515dd265630185ab1329180e2f38e790c062cce097812b0c622ba22d5c5ab159f2ba4098812f0256019431845ab8c4e3b1c2d54a8b95161d3a517ccbb145e32dc1b28cb295172ccc68a81c303920d8468846df8dbe0c5a200c3cf079617d42fe84010c0d290e5218199159d229652082988167098405948a388c2117454546158c2a10846e147fd8ffa22941f088a2921f243c1f0881095f72bec132853f003d32563a38a7c8353133c0d4415f82be27b40ae886c82bf05940af4c939b76352c1cd8d5689df175427747398e721e3261ec2251ccd178e2f1824897e7011404c494984ba06123abc757152522863cc887881eb014c07a45b18afe2522162cc3d18f2307455e8c80857f16c415f88a1058926e60a38ea8931b26344c98eb912f9109e2138bf2874706640cb8c6e84e30e8c1418271137131ae2de8a7c9873122c719491582d2015401048fd91fa245220bc41f082d2bd60ee8af492ef25dc1e848cd8c8a23325d4c5fb1da12cce0e181c91a192bce61c8e5518d524660c68cf49143246416088a0857f0afc1624acf9486063467e45cd8a1a1732496c67b125914ce33d8acf02b61f921b9c3730a652b3e33d892d10bd29de0e28d04949331fc38e81c71ed128be1b38363198115fe5e3857e934301fc09789a0925b058c5674427925a109c4a0492b80fe00dc4954a178d0a0ff24efc0670131272669f821b1a391e062ac878084af039412b49ad93be13e2405c10b15e5045615681151015264e4c9899b135a109c4c649939392262420e89929393106c210899e8fd3305c0cd8cae8f7f1fa402d87be8acb15941254847908e3e0247ec197033231f2469c8d305822722479c7e911e60f8447e49df88ea0f8442a49d188121084524440f8836103c2138a5c8a2314443e24179838605e23a9c2550ea526961138b329237141c5d44893852e224a16cc2d9123517e607685f887ff05b41ff496f8c3e1b9a45fc16914ed15c622185708ef701b43bd4179843605e22f0c6250bc1176616785d8821f043c2308e62857f0b5c2d882bf117d))))) (q (q (q (ReplayFast.packedGroup 6 0x364c01284cd023a04c40978cb91ad605e44d58d0b00c60b9469381a101f20e7c0648d8901460e4c531878d047a03cc5e387390b5a24520bcc11d060501761798363001a009402e8cb9047205e463783b505d204746b58e470cca1924181c0f901990ba603f82f306c6003402e8cb903820094372865d00f6018433086fd0d621214162c4cd087610dc2e583ed09d20d44285870882f332e41da8cb90a9a05e4295852d1b12349c1628a9f1bfa01fc685806103821b9432e8dcf03520a946f080c704950b1605d801d034204ac097841108aa35ac01081c90ba201d449a41798056250c6b5405d88ca009201fc3c1060500360128f2b090a0bcc266800d067e3204199818f1a02065c6b1840115260c64183845d00ba00fc4f0851f1cc63692046cf2f061901767958c810072063c4d58d011a3210043378d8300c60b940f5403f9e56320401c818f1356340468c8d83080219bc0bc81ea801b0cfc1798025001a0ccc1a283870dca198437e86630dee197431783b5047200fc01c8f2b099a11842e887271f2e153c22b85290a4e162c02e80f907ba31d44d5865f063a0234162405d84721b9433186f7076a153c2c5858f0d26199431c86490cba18bc015876b019a047403d806b05d2017454e8a990e9a0b12174cbc317821bec68742e189ee2af202ec05d06460c841b58f090ae20ba417044618dca19943248239007231946bd872b1b8e065c4d580a51a823da42a28e4b1a450e1e0e081c5039228846844345805612142aa83031bfe0f046b94303876a08e424280a70a5615541c386e50d921394386860c801b0ccc012803f001a0cfc60e400d804a00fc65f803905e601041a280a3004e0c0c4d58c8f195e018c0068e46868b0094183845d063200fc65f8f2b068a2f1c0c78c89080206221a2c041004e0bcc72f8cc90d0614ac1e083450cba37fc657403f80721192012c2f306ca0d8c6c6833f18fa0bcc1b283631b1a009474d8da9031e33f41998d97032e356c2308da1073a00fa230c0390162371c22e84611d4e398c24f8bc707de09540c4403f85e60d941b18d8d004a3a6c6d4852b004e01041e083450cba37fc6be402585e60d8c1b28d8d0072333419f8dc7066631f42488d9701f236a411c83b5004a3684179836500561b3c24282390d4634b463e846d007e010467e8d971c521692236c2f306ca121411c8c7d00561b3c3518d2d017615241b18d8d007216940cb8c2d031e096410889ab0efa0a9468a8d1308da18dc3998abc8df71d3455e46cf85e60d942e88d7c8d4702942968b6a868b18bc364831f068a0e0a236ce5508da0b82208c4330939033e7ee8ddf04190096053802501f20f0420880ce8c1b0e742a942f385e636141b38d9b0ca2330c3068d768c8f03e441a460d876608cc0e489908c1317442a744658262372a179c0391b8e0cfc199845d08c211942488c791b3a191c6cd83ad05e603e40c78cfb0c1201fc79782550c19182607c860885e736746cd85cf075a2f4c6618dcb025204b42f38d77046a0724723899f126a198c06a80750dee220c179854f07ba2912323c647198619460988dc90fed191e1da80f90c1203e40c78cfb080201fc797860d838237746cc8e5f178e0622304c239023a03346bb86470cc6391a2aac6630dee199401582390a561b3c2aa460389063ffa273c6090ead127e0a7892a8837106c4e84355829e139a101c26d093d02460488354822304441014533925a14ca2fdc16312dd17c6543807e8b0b38342c240ef891a236a00ac01501dd13ae24184ea85df0bbc2f845a5832e23821b9c3731399152e5d08e768913057416686510e2111be4148390816b39647ec84dc80e31bcc1fa846f00e20e545c980b4809301246698341183e063c0cb8c8b091232aa28fc19b19a50126024819b183d1226783852109120a9457281d503ba324428f854b03d5122666a81ed0682307c57281cf03aa07742d28c91099e009c24481c5034a373c32e8171042617ec45183f08bf712940b484c90b820f522d2c1d5192207740e78ae50a3e0d0460f802719620fc40e18cd50912133c0b88e430349147e12c8ac11c96006430085a10a3e39fa2a5c2a719610126018834119a6017c02481911915130e018894e88ef2154415440182e6052c12a804d00a229ca1bcc54b06f10bce01080cb08f22c8420042f1899e17544de42d98262179a0d7c503035d053e77a8521029e0b641788b1316090bc62fd86090b460bc4150824485b311dc582414f9bce2c14179814f0b3e07b43048f88829f053c7f182d8829f3f8c795814b02e618340a781f915d223fa16cc2c71cd9011e4648046858f04b4094863106822c12118c23103dd087e241821e85730b64163898712260ae44bd42c78b96130c16382d312e1160604b81ec8813285451b840914750bae3f98eb90fc50b9e0cc8b8085670bac17389168167054415980b30525111e2fe85f5088e25222aac52b14c10f8e2c0855505760f8c42b4555909a0f8e2aa83e30542169447486030e6d0f8e2aa85810e6e0a5c4eb86a305760f8c4e945558df61cdc2d2855511d116063a388cf0b021694474873709822614202826d0e4628b239ec01d0abe33122c0c7370b4a23a451685810e791d1e4eb880707ca238a39ec76d13ad1cee31282b08e6f31ec39b88c1056e22ba39bc2bb059a) (q (ReplayFast.packedGroup 6 0x163c53d837b0a751bee0d480291c620ef43528fb10c5e0b0c37d8709159a2e6456847099b163f0a380c1a907621c0401483bd0d7a3ec47da470183520ec4550802f0d791bee5da8d8b158d036601881a907621bec098896b1e5e03640e0821313211bee37d81a907620cec56386a306822b6a37dc1a9076200b47d8834f0682300c5f386bd00ca2f521dec3bd088610fc71880f90da91af60f586bd1e451b3e1ce8b9a8087111422180428d6f0eb40d446a3888610fc2c6885b15d5198622284430d461adc367866117851b3e221843f0b1a2bac1f38fa917711a8e221843f0c661b5c7d783e70b1a2f9a349c33917491a0e21f8a1a8cd70ec40d44661863e010454e4639964e3ee45ca434f888610fc1a74637888210fc49d460f97d213366fc8aea869f21445f443498cce1b8a0d4cc0d06922ec40d4865d0d6207ac5ee86650d5a35a46ba836717fe01946c5872c858711142218f9883d70d8c7d241a9858630241a48bb103521104290860f0362063c0cb8213163e2dcc5478b31171a36ac10d834f009207ac5ee8d8704b224221a4c2c3067a3022161c19b03532a940d4833f176106a6307834917ba01b40d4836717fe1fdc0328b8d00922fc46d583a70cba1b247cf41a986922f7419d8bc90062253c30781cd171a2cc4267802f090a111422183130b6a26f435282c31b9e18bc0d48007063d0d262228441099a0d8c1a486b10d4a35a2307c1c91719178630285fd0bea0d0c7bb8ac9054207e2272c1e509c901c61a081ed067e13f41368acf00e20b9c1b38a4289fb09b449788430afa3e2227ccd81124a345a14dc29b03ba0f52181c303050d0f6e27c897f12ea0af44cf438d82c23ada067c821019e0a3c4a640cf929a256430780a107b6255c067895f0c4a14047c585e4819f033c1c643db87b620821c6c79112a1033e3e5860f0c6e1a7c376838d128e252c16582cd059e240c453895f021a189476c85bd03e63b3c53e8e191d8a256429f849d0bc2140c20280cf09fa3a7c444438d92b218e44ad86370d3e1bb43e5882102b6183c74f840509820e3231cc8210f9618e41bd89530c97022439846398c46256231bce0d12b118c618383428c1f1e7c4ac438d92be1dfc4a8411780420e3408b460d8c1a211413788328c1b0a1413c896c8c17336443e460789c2144a264c57b0a1237bc1938db501da13247ea43039372189c1814107820e331c02442a99c120aa408188ee82ab1ff40ab81550f8d0b9e5c082e7123101c60c6819919fd0196032807081670194059460180ca2f5a256c065095915460328550879301941e4453980ca14e22f4c06516ad16b60328af48b4b01944d0458b80ca2c022b8c065121515560328a728a9f01944bc40ef80ca03ba2a0c0651635136603284d886bb01941ae453b80ca367a293c0651589147e0328d7884b7019412d41d380ca074a28cc0651615140e0328aa68197019406544eb80ca18c2253c065094d13a6032851889cb019430744c980ca182a24dc0650c0d11b6032860088cb01942f4446180ca16b222ac0650a811126032853a8837019424d441180ca11521f6c06508910f5603283d4872f01941cb40e380ca038a182c06506090a4e032829282a301940a843dd80ca04a45dd812d019505ae032816b13e502de05b8886831701941058f470b7a006414983eb03150ea60bf81e6870f05840448eab0ebd0b6e28182da8133019458c809917ad0dae02d8856868f20646fe4113871a044a1a2c55b0ac6007a062c11d068a219c062882e868b03040618988840b004c1028cda86470d9c44742f387620ecc024427584ea32b417984b3061b0c343f443218072253a186c275067e32b213ac275182e1264186431989060d8c33586ee861b32141868191195d0c3613a8341182d09d602c87e904ea29e2181c06517b509d602c8197171e326c25281c1061e0ea46b782751322096457b4275861e35bc13a42f3867a32ba174c1dd1d490b9641f82d50ffd0b8e5768914829700346c8406580ca0cf419f8f0d1536063c0a5414f899e13aa032c14f00c90b8639a8c82838f15fc4db40f781ee3d920d0c5d1038e0682153c3711c3d068615381a0858b2c1c26441a185c630f207bc1c914ed033620d8a1880f7020c2f240258dee1c9a011cd711b8e00440098840801b009401182f306c6003401b8cb900f6068407b8d93006235ac24281710cc21bf42668f970ba2198c37b86650c9231bc5d28ba3076a03e406687270a9e047429485270b1601fc0e6870105c2342a07bc0f705e60d8c0068025006e32e40188c6f099a065c0c78d4d19ea35ac11e84ef1a4e203468540f7801a0bcc1b180f7034307246b540f785e60d8c0068025004600dc65c807b006231bc24284cd02e2199432480f71a4e029407c80c9023a0174685806305ca35aa07bc025004612141798363001a004c01b8cb900f605c432e8dcf006231bc29f8877054a395468581a11a9a03dc0e68810834300341798363004a004c0188c6f068e063c67a405d839a01fa012c2f306c60034012805d04262bc465c807b846635aa02ec2f306c6003403d81a1004a01740bc812b025e192a0bcc25500bd01ee0e289ab1a15017602e82f306c60034012848518de009c0b886610dfa1974358807b00c20b1202ec48505e60d8c0068c6f004e05c4332864900ba) (ReplayFast.packedGroup 6 0xc6c1a18029000a0c6c06c84450886081c0018be715b614f47318bc703d6010c18f831d162a00f424a818883d700a4001820715b600145f381eb0c5e1a946ba861b07562fd2001c1eb15d618bc3528207000a03640018ad11aea06641d58b6116b62f82001c1eb15d618bc35286bb0cce11f4103802f1aea0eac40c8df5038205c41098f350326000c7d98bf8840f07ac1d98317005235d4352862f0086126458a41eb801200a45d28361001200a45d2849903222be2014c1eb005200241a08aa117560b0c35d8667046e0cdc57083b3040d0cde0e080d90ede2db478a8b8a846f00245d582c30c5e1a9435a86c1037e08dc5ec8fb9165e3a8c01b8ae10916047a11bc31b01b2253c5d7803707162b820f5c029000a2faa014c3410051064e566806515a900a606c848d001200140148b9b150a14f416186b50d82064c5cf8065172a3ee4593816b1e4a15ac29085508327002416186b50d8208dc0028b9b080a064c1c4836515862e5452680d90a7a123418d80371cc63c141fd80e31e4a00747638f3a8327036434183af158607ac3b78af903262d52014c005000600a41a783ab06ce1a0a014c0030906001418d80d900520b0c31786a50e0e0c541b3837502d20cdc5e68be1023e01b452683f915a2038c01b889111150cde1ba82c30c5e1a9408f8337179e2b5403681ea86eb00a4161862f0d4a0c5406c83bd023e1044032837488230b0c31786a5023e036423d8b030ede064c5ae43bd858618bc352800501b22f84584811f03262b445ad8b6086eb2b54587876f03260ef21a7ca91152a0194546433780ca186c23d41eb806e02c475783ef00f9000e222844309060d8c0f580030d620c7c3528a5881bf07246d540099e560362002c00501b2037c1cc839f00120cdc1a58e9b173e0f2459e40df800a037c36586b3066e0d3c5618207150a2bac1a08ba4869f037c36586b3067a0cfc1a743378d961acc00280d91d362bac1ba8ba481bf001422084431f3e0d2c1c280a301bd06560ca8aaa81bf0364004803701be08fc74d8b3c801303647958ac2800b1114220844307360cdc1c28383000a002219bc44508861b2c31986b30d560c7418f844f066d0f2611f889e801300242298ffd063d0ef61d58b64873b0f247ea8b7087172f145fc8389875e081a1bfce9b17210dd6161834115090d860cd8a84869f2bac1618a9c869714dc054838a869311f418a4317899a38520d4c443087e03e40d0c3e90dae1aac6ba40d981b206a419e81a1062e0cfc7dd819b1f910c5e0d080d9067a06a419f833306920c5c54e86a315110d2656d86a3158d0c5e103819b1785081e221843f01f20dd416141a181b20cf419f81a10352081c1bf839d0cc1081e19980d88343036419f833d040e18bc19981a11f7a2a720d0c0d9040e18bc18b8333067a06a41618bc51786110c21f8aeb0b1a068433286d907ce0eb4192c61b17790c5e06c833f067a110c5488be71dee0ccc5dc420781b20cfc0d4865d040e2a445f58e4716fd081e32e80d9067e0cf40d48333040e06840cd8c02840f2a7454486a3075a186c54a41a19c8e066c5c340d9835203640d08207075a2e7a103c66b0343081c0d4832500520d2c1a781a106922f641b08316869300dc0d48441087e253c6c381c1023a2e2c2e9823508620d240d8434f81b20c941038029069600dc0d48bf90d7a2f3c4a781c1170608d44c843178352121c18b86ab0dc2110421f81a1085e174c5c5434b81b20c94103802903520ef40d48ad503422b82192c0d90352110421f8bab173e173c2088b95064a197436e8431023a361c03f8ac303821b92192c1a9175603645cf8411172a173c220843f069610c408e8d8700fe2b0c19281c108321c4a1a5c1a91756081c371866706950c960d4862f175603645cf8411172a081c222843f15860c945c8837114690c96222844300820c9422b82390e51081e00e80d90352110421f820717562e7c54285cf069e10445ca84c30ea6070408e838908622b0c37184198cce1b92208c3651f390e26220843f023a04a4096843108221b7435886c9046e3ebc20c8b9a869f081c06c86b7173d081e0d483b1003a03640d4820717f22a541a78ad5005e1af45e7806d1b0e04a409685e71706106c2e8823501aa267a1a7c0d9035200b419d8bbd0c1e0d045fa42078352081c550802f069e0d0460142078352121c1b382070dc21aac18841a1890e0682103c3671f5506861b386df1f5503660d0807f038206a406c820715860ed4221843f0dca197433286b10db208dc6fe8fa3150908de036806b0c71081e30d81a901b22eac2408b9b0d9e3ebc364870d040e2b0c5bc85d10aa6084c5784207835203643678b9b1f5e1b243868bab16562de20d0c0d903522eac240844102622b0c5bc83b50ba208dc0d08b9b0dd20e220d0c0d903522de40988ac3175608dc08e83b50a76081c59381a1167a01dc03a801d025604bc03280bb172a00847dc840101961afc57c8b910d66010a103c2370ba21114220802b1bfe2b2c32e86650cc62e6c35886490dee081c0688727172a002c4da453b835203645d58b790ba20724220843f127610cc4a0447b94da2b8456682c306c6000a1fac029005a29b206cc0d90e021bec5468d8b14da06a41d8802d069e2a74221843f08f63ec43558a910dae0fd437983e71c4a))) (q (ReplayFast.packedGroup 6 0x14e3148333005a006c19d81bf168a2ba42cb81eb0a36140c025826d1e5e004c4d581110a420d5c0f2801911260dec02980ed0bf215c46168ff71ed20334204896713861e4c0a68a5c80a7014c2028bed18fe3da46e98175001a1c8c07b876880a7374c5178c2d1fee0ebc51e404b80320cec0df83330c5200742908b4515d20a6452081931fc22cec1bd8330805b148419d806906f600b40258f7705be002459d8331066600744318f890c5207ac029851b01ea0a4a07bc19b032230ac1cd8c2681eb0a646ef8bed1fb6145c15c830d0e9e249c07b8b431ed6341a034c07f005a012c029837b1eee0b7c7c4800916760cc45a28c450531014e02e801d00d60084314807706f63ddc16f8f8900122d4c59d8ae303760cc427f81d505320a4c1558e1c809700b41998629003a0cec19c837b1eee1fe42d18f67052e15642b0856909f6140c0258435087629c43a4812f065203d42b8855508c207940b68a490f09012e10783290e92126c75f840b1fea0e44616402d866618a400e8053009e012c02a8aff04aa15545748069005a0a5c195833911b207ec107caa90816081e7fb8a3c83f7092479985f3164636b423640698c52014c027804b00aa09542aa8ae906561de4554859f0b2e07ac5f2806883d7149c15341c385261d241ae4027804e3d8a0dcc03701b702bc1f780da835315742ab83eb1619068606082cd04e906566f684ca832700242be84e882db075c0dc40ff8a7e03fc2b1816d041e064c07f8563002a0a8a0b6c10d136603fc2488563002a14fc2d581f310f207bc0f381d515d2339444e820c8277006423640ff81fe189c09d8bfd1d8a05b478b8e89047a064e0f9889d03f105b609d80ff0c4e3b1456e8ff50a7e05b4763807b002a15ac11e826903e60ea209dc53f02da03fc27d8627002a17740978307176e15ac149813b04c208042aa846115d201140188020827704bc095862715d200c44d586950166079403a837b17e503fe00a853f0ad608f40f981ee81bf007427d40d981963dda054c1cf01420faa00ac015136616f40e6806b1bea11ac28181f8802b02a424c8015016102a600a80a9016307cc0fc40a9815200540f98df500ce08c2054c015039a01ac6fa81f8802b167c2cb86251c3200742ae855f015202c42ee808301b2031c14c817f01be051403b80150ef601a206fc59f16721e1206cc59f001207b2058c01d0aae157428183eb09f607b2054c5970c4a386400e85570aba157c14c86c501e635146ef83eb093a0a4c3a8826a8007000c2e640a38006196203cc0030275010e001865a805b18942af82970bc500262af804313aa157400e855709f600b402185031b2a0024483807e801315742ab802d0b2e010c2af801d09f618a41cb8543157600242578230801300241cb40438aba00742ab84fb005a140c314855f0b2e150c0f282991a8a031c2dd858b1b2a0dec3188e8b0666010c03b801500d33da46168dd3131608cc5174043882630b2016ce590c52157400e855709f60a4c3a1802d008613740e6806b144201e457440439d3a1d4c574402d8c52007427d82930af200b44b281f3098607e2016c1cd144201ac6fa8ae88053066c60a400983ce246c14c4005891a112400f4003805a00a4001800506722a72002c00500120ecc0d4402d8052001400483b3005a0d2402186af01f2199c55080df1501010e0028009076600b4221843f0daa0d22014c33b0007000c0028009076635d4357866716f6037c5e24009800603640048f2b17210026199800906762a12004c33303361a4a002c003000a00245618333158d00260028009025a372409680a30051002600280d9008601b4034806b1b9204c4004807507fa3a6c5938b79038618da021c0290086028e19980d9006e373406e8b9b042608fc1208b3d16aa00a401b80a90a6e0d2c368868703f6093c797891515f1010e0148037088a10fc098801d07ba3b04300833317362e7c1bb8399146900a6001837f01b1002606c853d1cc6000c23083c506fd00160028009006e010c014812d1b99010e00e80b1006e000c033877500423efc02783ab064900a601b802902523732014c0d90a7a398c00e8037000610fc0a880f1078a11e430d8355177a3a4459483ab16f6070c498400995c20014222843f00123efc1d5819306c6284a004c003158e110c21f8371064e2b341b18a22800b000c0028ac7067600140018ac700120ce456d4009800a29b41fa8ad1073607ac00480ff1571002606c8441088609ec35286c9070a0d2c0518ab50ace09640ca4005801200a400281a101fe000c221843f1aea1a9435586b10d921b5c37083e70b12010c19c8bb88087000c222844108860e141c1800b01461164292835100860ce45ac4043806e0364220843f04822d6c6d88719023a172c0998431129e2f3a014c005034203fc02180d90882110c5f38b69073609046ba86a50d9200a41c241a18086000c0d0820706762f0a103c3410343010c0018a9d06722a22002c02f03d60014221843f034107ae221843f07360fa422084430da61b5c36486ab17de0e0a021c043006e03640f582130482081c57781c1058e37da103c0031772012c02f41eb97ee010e06c84410886066c548839b1aea1a9436483850696028c53a823f087900a6051843c80130e6c002c3ab0ca22f82001c0290012) (q (ReplayFast.packedGroup 6 0x3a6c248856481c333941718f3a81a7040c76a4021803a39cc0358129025a0ffc010835f03ae0c1203cc275045a3d4a031c8a31cfd00f603c867903a1007e5d0819704da22ac19e8063007a085400f8c42807b319c01e8c5b175a26441b383630766318c62f8d8b04e9018e0cb8ba104da22ac19e8c69045e319c6348c5b007a26445d683b7074a0d8c6318c6100ca317a01ec1c115b22d0a00fc4a5091a007429f801f007a064c2b6856b0c0a061c26a82e9002a278462e81c701c206ec63080d304e900f601e823f04ea084c2528c670a421214015848d003a14fc00f8a0f09b2038c5b185c302e212743328a6718c100f611f82750056084c252848d003a14fc00f8605030e135417484d318ce278461b8b63007a2a5c62f84850726018c0b8862d18c106ee109822f045a085463482751886064c3cb800f05d106263538e531ae905a606e8a55005103f62fa85fd0c0a3b6c2324049845608a402440eb805a0d0a028c7af10fe21647848874800b00140de805109e212940c4825f048e1294028818901e606ec56b80fd132d001619e8051000a03cc7c8400580a23e4402882e904c612340df8051029204f42528169000a03ac0e94005891a06fc028800501d7166c5694005800a05a407581bf00a2218a002c48d02d212941318293010600140a1825f037e35640e081bd037613c46518243013a1f7a0dfc4f1068207e20dec4f11cfa07e402880ab029204f40b488630bd106ee10980511d4a07740c984a50312097c2788db6832712940b480ef0605061630e861714c905b612c879a817302e4794414f8412151c1064073846608d40244041838a220201acd6303363162014c041194e00d40148c9c808300d419e8c9c806b32a40a78c15032601cc64d81c90a4206141b18ca100da0fe45268035029e28c460a833902da264464f86a50f8a0104317848d01c60b120c2c14f182a01cc64d81c9031e320c2008a69191a133c2da8cb5059e0dac3f0414f829e0d04653414f8062301425982e080530cfc0144073994a061464e8ca900e6053c01781bb00620d04170894f194207a454781cf191a071418c41bb830a32746528ca903f2053e0e08367039a326c646802f05e101ce0c28c9d194a32a41b3850b00e607040e68c8d005e053a039c1bb15fe061464e8ca519520d9c2908ca70a1601cc17081c5026a32320ddc185193a0eac652407389060c4435486fd0966180c6f28ca1191a01cc170416d89060c4c18a803582da00d464e836306ce32846528065194500d60248dc5006a305419e81938336329a0b6c54d02da061619e833f0052329a0b6cc9d128a0eec1b18065194105362ca8527000901ee136807b029a00740b6818509d215f413e418584da01ec00a814d02da123c13e416d8e7a26120a6c20303dd01ee03d826d086619ec13f407b8516007413f826d04063b1c0f381ef0c4e179c07f856304ca05fc03d4111883a219a083cf5f11c503de0d581ee81eb03d41cf83b318d903d660c839b183501a6417881109c620ea009ca4d0385002631480690a42002445280090a42004c79580c70685002607a81cd0a421fe42bb8e5900d215f43c4851b0c520bbc2bc81e5030a16a4004857b002602d41a180f7013a27e207bc18503822b3c163889d04fa041c07b85411945041e7a989c906e611d423b88b9084212c207bc7df06e6290c3b1836705cd03d6290862900d2004c6de81f9114a03b61a1806f892218c2034c069016a01bc6de8ae8816b00e419e8abe80df01a4290806f00722afa037c06915d2148446c837b039a146c0348f890af2396433e80310c52007455180b50be238945678b41113a1502034c52100d2031c314806f04820234748812901aa04c421482d91f6e3ccc1bd8541142e081c616840f1ba501be29080c7002601bc06cc5610c6101be03481cd0a420794063829704921e34037845d08be2c5c1ab8fb70be60dec70f8969020e081a04cc5f31db501be1838521018e004c1a140698a4206fc57f80c7002618a41a180391442146c0f387830a3e37142f9404d809a277a029c57d1251012e30e838c805b004c19d833900d200b403f8523168a079415182a100960ac411e88a080973da44078b3710f100b6016806900260a845a2804b1c3a21e2025c02d002601a415182a1003a0804431832b10f100b6291802d15fe0ccc1bd833906760a9c0368e2303d6119c1e3833107861a1425685e10aa900b6291851b037e0ccc034802d06f60ce419d801303ce014c1508ddf0b0e01bc55d82a101e603340ed8555009501be22a8e030729014e57f87550662119c25584a700a601bc0a481e314e22b8a037c55500de0262029cff500a60a8449c82a30dea292411e81bc819b292440d4099949224e2029c06b00221694029406986660cec574404b90362a2c438402d86660cec574837b0666004c046802d04821c5c025405392722a2c57e404b848204b401b804a805b04b401b802d0e2e012e03e81e5013100b616c812d0252032c098826d003a3fcc1ee886300d601b4230802d07422acc5458427123900b61e2810e8027004c01b837b005a09547978f7705be07dc7c4402d86f6004c01b812d0252036406582df1f12090401681490c0100b6272849e802700b4025833b0032004c19986290a4226ac46c80530b463edc2bc830b098d) (ReplayFast.packedGroup 6 0x3522028c10f096600a400280f900a20cf4651415d81f2014209fc4bd17f904f669e8d1b1a6e062469c41398aae02a41cb413791ee278c59a8770824f0e3c38d8bde82331214513410f8672167c08c41039e4a0e72059c4f5016503de7828242816b3b1c1f640b38c321452002cc57016a0cf419c8c4b189a0d9c1b18c53189e01b452683f901c601946288005078202cc149851d0bbe226426f8a5b111a0f9452b40b3816a0cf462b8c4b06c6313c526836718a601b41fc80e309422ba45074005816a0cf46258c5706ce314c1b18c4f00ca31441cd8a4d00da0fe419c8c4d091a17fc2fa84a111360f2c0a1813d0292001461189050166310205ac0f7016a21c207bcc4b03f2315c6b486a90dfa07042da81cd189230d4119821b099e00a4620821f0792314a078c01d0976038a073c00504cd02fe07880bf02ba07ba05fc0e713ba27ec3f98a4f06da1a7c321887d020602fc4fd87f301ce2774527836d0d2e1a2c2d9876901e205841078ee903e203dc2a682490026091207bc10f05f502fe43e80f713f61fcc10780bf027103de4cd89fb0fe6039c4ee8a4f0ed2083c1b686970d161a7c32185b304ea03dc1128ee9020704dc4d340f7821e1762078c20f0fe627ec47880f1133621f4060813881e323c407389dd13f6083c3f98b7701e2293c34f8655024e0352078c9fb041e039c4ee87f311e22ddc34f8655020616fc312855f01aa3bbc202900907e5039e07380f1027e03dc527413f91e21fcc4fd820f133a0352078c0e710fa1fcc4fd820f01ee293c09f82d31262134406a84df0c421a6c34b869d0d1219dc38280f10c2628ac7ad9001019e28d42f781f103fe214c4e0817304ad04fe43e80e701ee293c3f989fb02c2083c74986990dfe04fc06a841509be291c2e38f3f0c16350a09fc7f301ee293c063805b18ce043e26f80d481ef16f454140f1833e06ac72680ce81cf07b410789fb0c421fcc43e815f10fa27ec4cd828501e2043c073820f0c421fcc09f869b0cd2193407b885302e605f40f7900500b6067405f80c1096623c408688cb0a8a1c8472c816d08d1043e43e8a3f19960862078c20f13f6188443e899b050a04fc34c8675021e28fc078819f035624c416582190992189449e81ca81e3043c51f887d04323f3c2648327028603c42d882b48433083c4fd86210fe6057e3258a34821f21f44e080e5041e27ec31087f313360a1409f869d0e0a1a6437f869b0d12094c08788f100b6057a087c1f113363b64527810f043a291c5d38218843b105406a42199262088c41e420f841e27f210aca7d0bce164c6ca420f90fe1fd402d828f14962e147064207810e400a102c01304a107d600980dc82bb00540998e5a81ab035464b89eb00f61fac02d82050d22287206ac98900f627ac0ae828f1436383434f86430fd6016c0fa8207080a083c055837b143a04e406a8869017e3fd47e7420f89820352103c07b13d6057414787771435081603d87eb00b627ac147815d1436383434f864306f607d63f58deb142106fe11e844a82af055c20681f4801f003c00b817d0e7d05461098510821f11c44cd40d5955e287a01dc0af00750336320809a819715ec7a0404980920862055cc3f037e11ba045c291096e1d7417e85ef1f9901f63508b768027004c15182a1040a21e2009c12d025213ac009800901160df4066803706863a6c03e8f330b0207ac0f4408b819a0074094812d006e0f74065868d087a180476080ab06ee3f7419884510dea0a62009c1510b4216642cf800902620cf4066801d006e0ce426284bf0b263cec34688891ba60df4009874f021e0e841bc8a3d0eea137c06a808b046a265a0a8c0cd025a04a400e803705462d3406a815108e63c1a066c12d08c20334278806b00ea1484107837c819b03340048206819b01d4096846100d604a42758207005a18c422e8ea70199083e42981e6840f01d40f74205803a04b45e380f308c20f72101c0ff050d07ee16682cb0ff904e6147813883a3139c0e840d38582034a0c4c39b03110126024821c837b17140de41858c420612013c02f004d07de00d820483d323fc0f741e1842626b2001c50f000504e60ae813883a707fc1ac41d183c2153a0afc2850911045600e8114822310847a44107883a3ae203dc07b10e621b442b8111020e3b84231411180f621cc42b81e905a6204c0e982bd109a06ac40f811102be21b40e8886f1c9217ec3d541d383ee057c42b886d00f621cc0e8886f0f5604446dc85130e460b3c16984f7105e204c40f81d31085044603d8873022221b20fbc07b10e6215c43681e9059e0af42ea882f109a1c8c08682ad03fe210a0f4c7ab00f621cc42b81e910d907ae03b8429025a18020f4c1111b71075e16e8159084a138430385ed0ae9074e03d8873057a0b544268107021a07fc39040c58c3223d203dc87100f6074c083855f105e03740628275059a215a0e9c1d318d621320e9c1d300f7005403d886d0c4a219c42b8e8310d6101c39141d383a221bc436861f020e040c39d855f105e031443382c1082d074627e887110da215c706869f0dda21a442b886d0c4614843d581610e96074c0e8844c83a715ec7f786290a0217ac2ae84fb052507460888872838b0cf419f80b5185e07e457e81e51029070e1d98028837f10b447c8390837b06cc15741bb850e)))) (q (q (ReplayFast.packedGroup 6 0x22ac01181991ed211fc2858c670a1a143c25a84b703da073c5478c37168602c414b856918ba0c0404c80b5899e18ec31a865d0ce61be40594099813202d46214099852e30dc11d823d04ea31a43638abd0a56316c62f8c610cae026478e40b58a5a036463440b1839e142c5478c3714fe0a841268259188602c405a85350a62010a05acd5118be04f413a802b014a05ec0b840b18c7a1a5c04d82f70fcd029e0cc802280df1a0462140538c5207e43fc8e5903ca014a023c5210c4e011c03780a71e562cfa053c0eb006205e4037c047025604bc27580090a4201bc01680ec80df189c70c8e79117e16dc0168a52808f011c0378049016101be12a8439014e00b42f3806f008e2ba2053c01d027d027e00482a0808f179c03c80471e5e2ff42dd862712ba08f4109852100fe07340f281c1068e095400480b51c26104c0fe898303063e0a03cc0090545011e2f38f59008e004c7fa80ff00122ff42dd862708923b1c150826b168a294a023c5e717fa16f405a8ae301fe002400e81e705460a847278344807f066c011c0471a82360407d813d04ea01e404f83331ae6029c6c18119004600fc6bd4119808e350407d813d04ea029c6c183b5013e0cfc63280f90642195c0a28d81106e35f2053cf2b013f01e40238d4101f604f413a8d811ad6120c1b38d7d00ca35ec04f8c6501f2191c0c78e71023a33bc109864504aa3cbc234409f808e350407d813d04ea360403c8d6b06ce35f408c8d8300ca35ec0538a4d00da0fe428183b3090637f46fa809f038203fc466411981f635ac0238d41027a09d403681191bea07043634119808e350407d813d04ea35ac09186c680f303ec036807907f2011c6a0813d04ea00ac5268d81027635ac08c83b31a122dbc38780711e22223c2e58d830426191428184a30972387c15388a306d235cc0a08cee8277011c6a080fb027a04ec13a4079808e350407d813d04ea04ec0238d4101f604f413a8d7d029236046b5807902322dbc6b382130c8a06fc0e3833b1ed105266be8d83075a035209ec0131b0d03ee0238d4101f635ac09e8275002637247eb413d9b0203ec6b5800d02773cac6c183b501a904d60098e72823307340358df5023103ee6c0800d01aa03ec1d9827481f7011c6a0805f80260232023c135008e09d402f8d6b1b02003411683671afa120c07d80651ce235ea09ac04704ea03ec03d405f867e2e5a023cb9d04da04d2019c033008e017a09ace7d13f1008601b802082473da46c084ef16dd04660e68aff026a3da204fc11d16a2231a038c1950e1d01266de837b03e601c402c834102460024024807b13e2079404f8a330fde2554801409f8c220f9404f87ec80930024038834102460cfc19d837b03e6016440c81e517e604642bf813b06b62c744c08bf7009104ee00e89ff0ee61552091c51b0a460a2c13e8e590ae501c640c80711be9027e04f8a1280e31264163800903ca07cc0918ce500b201c2091c24b048614fc44e8211024617f40e68eda824709fc0f281f300b20cec08c8493079d01c603881198f623d5c07b820707b101e620580d4804b37fc08c866308b2009201ec2ed0079006e03c8227046600a2008c01b00221e0c0d681ee80ab031c09d8e810292066c09e80550246053472e81d513c905367b98123829a057412e812303ba3c1a0aec14d0e5a39747c881dd0032048c14f854080ab15a40a4819b027a01547b9814d8b420a8a02ac18700aa2a4c2b482931ee60a8c19c85f282930bcc7bd8c7282471cb4091845505260fdc184413d85e63ab209dc173031e0bcc09d813d06823e1a09ec173031e04ec0c883b5068232e208cc1c90ba2046209dcf7b179504e60c68c32826f208c2eb40ef81de01ea093c3e110c9043627182888207137c03d40f7912e382c4f740ef87c20352055c0ab087623f2073cf7501b902ce24281708143096409d866e813b07340f3409781ce099204ac02702e1024e0098db0812301cc13a823919e1023e04788ad0ffe09e4454408f811e20141378800811f0a1413988ba80a3043c24680510a4239fc0498ce504fe1234028801d0126148419c8103012e0cf41a08e7f021e12cc0028b7d0ab6084c672854d013a070c1d5823f011e0e6c737818f19c5023e00e8fd10a6624fc52885850e461e2c34f808f0bde13cc32a80950122049c5dd81370ff502764c887c11861025e24680510699024e0288878811f14cc04780930fe21e2a049c08f0f163c242f781271471023e4fa885f141226ec69080b30e060a02028c52103da12340878051011e02a40ee866c811f014425f808f06fa025c4b0408f839e02842ca859b021e12340a6852703ba2bea028c1cf0142123404785c101c6077c05481dd03b214240af853d1cae043406e827d06820142047c341021e166c0fc808f03ba3e4422480190422064c14a8242811f12342ca81cf014212fc2cd810f013a052404b8093011e077c071844901de1d2409c83cd162203da09cc1cf0142391419e813d116a04e40cb80f4827b043c2598005027a04e65dd808c813b043c2468595039e028425f81390966057c077878704fa3c5c29e800502c2142404e83351e962c6409ec0291946057204ec10f0f0e14f40fc833d027a02741ed807519461fdc6494161891a16540e780a1097e04e44ec815f839e02842ac878102d6) (q (ReplayFast.packedGroup 6 0x3c42b982930a0615e40208db313f101060298f68802b155c2ae80a506fa021c2ee855d0c4a0a4c02080e30ae6008400a843706a612a47b440878aba17743128293008215ec00a833b06fa10dc201889d155100862ab855d0042037c05240218bba1894010855d0abe034400a807e804300842ee8625052615ec00f855f002a20941e9885c807b157c00a80dc804315742ee8625052615ec00f855f002a00840fd82b7059a034446283d7017100862ee8625052615ec2818573003e15742af8015004203444698169011e0b041eb884a804315742ee8625052601042bd85030ae6007c2ab855f002a0afc05b819f09b606dc392802105ae023c0b440218ffa240415987c702aa245c48f8921010e03a408280a3007a1b6c1c0401f8152157c00f80210aba189414980410af615e407185030ae6025c00a80bb0c1a0354183807f04aa06d469d8dfd061502ee06480d103f502a600f86250042140c2b9855f002a09c40b44021803e18947bf85570aba02a406f820f019e005405d802102a602fc175861f0dce1d92010c0bb0aae157406f820f004200543e188d10d8623aa05dc5570aba037c1078021012e005405d87c311a223ac1c38285101102ee2ab855d0152037c10780cf012e0b343f180bb017d025e00f85570aba157c00a8625116225fc04b82d1057624344ba80d10bca101406040d18ae60a4c17781b3008103064cd87d10152037c067820f017717ec3b240978abe25fc3e8801f0c4a266c7bf8db8803f157c00f899b0abe007c4bf8015116216f44ba82bb0b7626643e8840d1b71007e2de855f002a007c06489c6803f005400f868f0b76025c3f189fb11aa38144684097802a007c345869702a60a0c17a401f8abe005406885bd0abe005400f80dd01b1007e2af801501ba28342ae801f0b7616f42d785fd0c4a188c064809704da0be434f86ed0176055c0d0887a8177005402188ec812f037413a80c1055202ec04b88bd1089030642780c11185025e0f8821704ca025c0c0853881a327ec47880dd034221f2064c2b7059a230a05dc0d31dae23ba05cc2b7059a200a002c10f000902ce2c380c8803b141c00e40a5815207b204ec6250bc901761048ab70415013e0ee81ec8033157c43c804703de017405d823d0ab6158c120849300ee01d40e680b30ade034400c809d009e0cb419785551c4a007c6af8f5909b902762b780a507a216e43028ec709ba155404e8e248167017403a8077008e02ec2af855b0ac6090405c89071eb207b415081e902fe05f400f8d5f016606bc6658e24817302ec2ad805d047a177405c85df025e074470e80e681c316b428c405d817601fc02e8f2f047a157c2ad8563008e07b40768e1d01e6059c0ed817f08c2096c6af811b01c206ba076c0bb01cf157c15040e186a60df202ec0bb047a017205dc0bb00ba03fc797853f041a01fc0e68c071fb6377a02ec5bd055e3b6402e40bb808e02ec0f640d994aa271c13a40bb85320364797887701e60a7475f87450175036600a80ff0539007600e82da81a3007440540c9803a038205dc01d035102d600e88628167007408b40b1803a2eea053c01d07b9029600e8976813b00743ba409b803a074a04cc01d1121020e00e8b4c80df00742e0406d803a042a021c01d0a01010600e8742807f00743a04021803a141200fc01d0105005e01f8000800f00dc0734003985e0144675813918b1000600b8c5b000622ac00082131e56001a00bcc670042073461b84cf0382000c011847f002e0c3c017804118be007c6318367062626f42e78c690686128c1534041805e0c3c18c8f69039e258a00fc003004207340e08d8b00da0fe413a80a7003e0ecc6248c691322084c1108f69188614fc12c87888043005c020821300fe010c57f807f0082084c6338017006e04c41028021129e318c6248b4318be0d94146404384ea08e41108c690406310a020c0030001007e00182390001005e00b8003003a3da4000821303ea09d411c822118d2310c2ce85970a7e0964451818b0ad9001e63482390446001c13a4003802e0cf462d810f18d20ec400186c7132209d41098223000f004c01b806e80070cf462d810f18d20ec46ba86a50c5e319c24582ff067231740e08b6302de01ac0218135184a09d432f8a2900060efc6308c430176001a00bc01f1891001e5148c610a92397a001c67f014a1c7c29681771449000601188ab03323da40c88c670006010c00081cf03aa30dc00b80070056017c13a400798ce133c011847f02e219743328dcf0c5e19240d386ef000e002c0308c5f1fae04f4199811d04ea317406480d1092e3a3a00bcc67004611fc62d802f0362354c020866518be0d9c356813d18c60c5413a83a700ca3182000c1ed1712111c04e8c370046317424b8c670086148c28d8009052602640588c5f002e1bbc3388dcf0d721974059800113d20f6200bcb89088e02d400b8c0b03061e6404d40b58072007479d809b8f623d5c2ed809a81630dec26b409998b62eb41b3836318c6160c62f404389de2d8a001c8ab18ce008c23f8f690332142c25a84b7151e2d0c61b81ed039e077404c87d701b2000c05880b505fe0c0462d833318b9000e633850f0a1a11fc53f80430b5e140c6348a7d0a52000c3b380b481b318f434b809b05ee1f3a058c5310a5e310c2258c608133) (ReplayFast.packedGroup 6 0x3e0078059018e0082007c341033210e424c80450046089c01e826d003e01240478291051e09dc302801d001e212201fcc89031e3072008c011025204b40e6805c802300fc06b801100a2019c0268e91014e06e439c809910f100fe0088aad009d0046024801103b600fc02d81670bd1004602885a7002200fc757805a807f018c02d8049009a014405488cb00ce02bc01f82090afa2b9a01fc04900a2016c03185a7007e023a031c05b009201340ed81ea80b7014402940118022012202bc1cd016a053c07e800e809f00dc6e8806680830e8c5a3401f80b6007c05183e100ad007e020805b009e058c00f893f009a018c034875b0bda012401a811102ea23cc3ed80ca80c7016c00f806300d3049c5004063927e007c026805b1842013c0b184df0eb62c9409b85ed009212cc2a681110b5217cc4658175018e078401e829718fe15a4038404f80b61f8c1f0804e80b724fc03e8063127e01ec03587e513ea02243ca80a51246217c02d89a706de18f431f831b0cee194c04f842b07ae030c0928a0313962f1c7738fd500d220c40a1849d0e41007e00f893e80fb007c505406b8fca01ac02d885e80d724fc03d87950fca027c42f80c300fa26ec42380e500d6040203ec3d71996280a03dc07b014a248c46b8175127e124c7e7407b814a248c46b8063127e1f9442f815b00b627d41b7831b02ea01c62498ee680d703343274069974e012202ac05500a5019e1228db70079019611682748037090c00d803c80bb13ac0fc40338102004c01981f880a71f14125803c809f013c3dd805d0f69013e02987b3009e1e8409087a880a7014c3d1804f0f4201c43da87950f5e107c032807b021a007c25b87b880cb013c3d087b500a61e8c03881d70f75014e03880650f76014c3d2804f0f421ea416a81030e15019602987a5009e1e8403887b50f2a01ec2118e490dd61c1400f80c50f71014e03d8ba70f4e1ea402787a10f2a1ed421180711c9201f4378404f80a6007c3dd804f0f5d014e02987b480bb007c029c7b907be1eba027c04f0f52041c3da404f8f6a107429987a905a61e8c167803d00e201dc03d84df0eb61d6409b876109ee09b42a687ad13561e94125842910a500f602787d10092260401e801f132500f602e80651d3e1bc4350803d0ebe36e40338053009e01a4035878e815339640288ffa80d3013c1ed4067809e00f45fd801f177d014e02780531219013e029890f00ca013c01e806905161c8a027c067007a01a40278065003e02a43e487d90e463ae415e806b0f9902a6034806500ba00f40b28e490de21a8402780a909a22072054c06900ca017401e81651c921bc4350875f1b72019c00f806b051e11da035c26d119609f42fe81f7001e02d2033c06900ca017401e81651c921bc435080670f7a36e43af8bbf003e1344172406980ca0f7c3eb83e1083a007c41f406791ba1f5c00f803d00ca056402e841f1c921bc4350811d00ce36e41f082e480cf00f445b87d880bb019c054806480a701a4035806500a602ac3eb801f00ba185403340ab80d201941f2806681530f8405140698156007c3eb80a900ca0f940e08068815724cc054c0ab132602a2055c01f130102a603280ab01661f6400f80a90fad02ce30f8b2503363702055c0650b9600f41698791131902a61ef87d080cb019413680a880cb1f4c032803d1072016c34840a9907200f43e98ce100b60082052c1c10099013e0e7804880130024027401180120042051c009041d027e00480be813b00245d9409b8012061204bc0090c5501a60048068811f00240f4408780121612042c0090bed01fe00488e480f300240a3407180121eda035c0090fa9019e004883a80cb00244d440638012281a02ec0091361015e004886080a700244c7404d801207ba025c00900c5012600481ec808f096402e403580120df2017c9f718210026004802f018e00262908008806303840f14009801203aa016c00d033606446148363184d002600480350092012c0298039054201d40268083016a09b4016881700ae2bf404280471eae1ec407b893700610136024803500260132029c0350092004c4d18a2100ce08c4026c0091e5629ba025c0090212004c02382a1054608045ba89110491012601a809f006a005c03c8fd700d601fc12a8039008e0a5c04d880e806b00240fc8ae9007200d4024807504fe02cc43c404995d2071401c8521006a07940e680470cae09540dd88ab185e060c02488b301360b22024cd650b22003201ac521185e00d40f2804706f601340f580aa806b2ba42908029000a0c1c07c8491006a1f1412583b5106500c6023800900963d0c1c64021800a00bc002837d006212644d58020805f01241a34005800a312c19e81f918aa30bc000802f18b216a42c682350fae092c0dc8244805f00147958c4a800b315c0028c5306ce00bc00081c90baa014c038832309da30d411a850b151e000a029c0050756314a002c651061e00140e48000800b312c014800518a60ee40438322800b312c00286c718b10016625800500a60d8c627806518a23154625808715dd014e06a865100a5021e119800080a7070c6254043833633d2020c0ef13d900f64e7882c8043214c0f6401f842a005601e8015003e15740108043110a0c1c2054021813a00562ab855d0c4a1774010801501be))) (q (ReplayFast.packedGroup 5 0x140248003039e07540ed803703d6361c7578255022a01841f1800d09f2068c68b4011800e000c00d4009800e000c0334007809a001c01e81c1000600540048011052e000c0078569002e004c124810f0685005e00782550e5d002600a8007007a0704001800900230044087805f049100460078c7f008616d44c883b3005a04f401f4009800e0044009803d0006092400c81cd200201d403b80490012007404181db016a01b405e809700622dc42e4811310f10046003803d0006004408780208023003c00a80071ee2070401e8017004a090404a86650d5a19746e780190a9a0734001801f02a6009c014899116e2203c7e887150a8a10dc00880f48053005c0e08003001e00a415281bd0e2a2bcc0cd814a8053003c04287bf18dd009e04d807f0116239a012c03d000600860468248802b001c01e80150006004c7958248803b3de40244015807200f400182551e5600841244007842607d400183f1000e043c0cd86448017065c0054005801e06640cd80048023047c5174001801e000411380048017086c68f40078006003c00082330436304a001c0030a7e001c0054003800e000c01d8003067a001c01e8073002d002e0018bd1002a26ba003c007047a08ec02681cd0092073c00f80a50006084c19e8017001629bc2f980111196392c1834011809238a432b8db50069002e007802f007e31fc38e83b500561b94267865d0cca373c32486cd034a002c558400780060134795800f00060cf4617803901b6014a001c007007a00740288049004a01e400181d50096014c00880ad02a10096003801d0092000c012801d009a012400381db00a2014c05781eb1b61000e003801d007a0144001845b001e0242001c00f0a9608d40014025808e01bc14d4007814a001c01282a1001e007402880071872084c11d80950cc61bdc02a80490b12168425f8991004e07741ea806f0141009e0078029179618240224025801e00740288007042608ec02a802704da07fc12c8297003e01344c8802917960114012804f0bce04cc2998087080a1a7c3768e490b7d013e014800f179601142e8809d01ed001e00e805104960044003401d814a013c02b801c802f003c00b4057807a003c14c82591ed208cc01f80af012500fe007803e809f007411d823d00aa003c1098991008638a41a1401d801e07e4024804f003a02bc02b8db0809f084c027823f0082264400781c3076606640cb8c1c809f092c00781b9185d010e027818f0085013e0078c3a807f00fc0cd879c808b003c638818f19ed00a60078c76803b003c01e801d005208cc4554041801e0102010cdcb1d2202c200ec22700c9) (q (ReplayFast.packedGroup 1 0x40288db6800300240038003000a0004005802280130024003800300a2019a004c0110066002400880a5000e3a6c02081b10cba373c00788ab185e) (ReplayFast.packedGroup 0 0x480070006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21535 : (runProg 6 (evenMask 217) (s21535,get4 s21535 0) p21535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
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
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h44 h70 h76 h82 h84 h88 h94 h96 h100 h102 h104 h106 h112 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u104 (R u88 (R u70 Z395 70) 88) 104)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s21535 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4908 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1264,(R (R Z5737 u96 96) u106 106),Z1264,Z1264⟩,⟨Z2345,Z6700,Z2345,Z2345⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R u70 Z298 70) u102 102),(R (R Z5040 u76 76) u106 106),(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨Z1404,(R Z5987 u94 94),Z1404,Z1404⟩,⟨(R u49 Z2546 49),Z6882,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3557⟩,⟨⟨Z586,(R Z5316 u96 96),Z586,Z586⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6262,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2846 127),Z7396,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3826⟩,⟨⟨Z963,(R Z5536 u96 96),Z963,Z963⟩,⟨Z2084,(R Z6512 u94 94),Z2084,Z2084⟩,⟨(R u127 Z3057 127),(R (R Z7730 u94 94) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4550 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4959 u76 76) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u18 Z1296 18),(R (R Z5801 u102 102) u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2362,Z6764,Z2362,Z2362⟩,(R u63 Z3273 63)⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),(R Z5077 u96 96),(R (R (R Z379 u6 6) u24 24) u40 40),(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z6023 u118 118),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2622 113),Z7110,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3619⟩,⟨⟨Z683,(R Z5368 u96 96),Z683,Z683⟩,⟨(R Z1788 u36 36),Z6292,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7577,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3874⟩,⟨⟨Z1025,(R Z5573 u112 112),Z1025,Z1025⟩,⟨Z2141,Z6556,Z2141,Z2141⟩,⟨Z3115,Z7837,Z3115,Z3115⟩,(R (R Z4733 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4980 u76 76) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1330,(R Z5840 u106 106),Z1330,Z1330⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6806,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3395⟩,⟨⟨Z471,(R Z5129 u102 102),Z471,Z471⟩,⟨Z1506,Z6130,Z1506,Z1506⟩,⟨Z2684,Z7148,Z2684,Z2684⟩,Z3665⟩,⟨⟨(R u79 Z746 79),(R Z5414 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6416,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u113 Z2952 113),(R Z7640 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4034 u72 72) u112 112)⟩,⟨⟨Z1076,(R (R Z5634 u106 106) u112 112),Z1076,Z1076⟩,⟨(R u44 Z2191 44),Z6589,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u127 Z3163 127),(R (R Z4757 u72 72) u96 96)⟩⟩,⟨⟨⟨Z194,(R (R Z5009 u76 76) u96 96),Z194,Z194⟩,⟨Z1383,(R Z5870 u112 112),Z1383,Z1383⟩,⟨(R u113 Z2527 113),(R Z6833 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3491⟩,⟨⟨(R Z510 u106 106),(R Z5160 u102 102),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1522,(R Z6163 u118 118),Z1522,Z1522⟩,⟨Z2768,Z7333,Z2768,Z2768⟩,Z3746⟩,⟨⟨(R u15 Z766 15),(R Z5495 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1929,Z6471,Z1929,Z1929⟩,⟨Z3006,(R Z7685 u118 118),Z3006,Z3006⟩,Z4350⟩,⟨⟨Z1174,Z5697,Z1174,Z1174⟩,⟨(R u44 Z2255 44),Z6659,(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R (R Z3225 u94 94) u118 118),(R (R (R Z4850 u72 72) u96 96) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4914 u76 76) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1282,(R (R Z5748 u96 96) u112 112),Z1282,Z1282⟩,⟨Z2350,Z6707,Z2350,Z2350⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z309 15),(R Z5044 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u20 Z1408 20),Z5995,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7065,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3575⟩,⟨⟨(R u79 Z645 79),(R Z5329 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6271,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2852 127),(R Z7441 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3831⟩,⟨⟨(R Z967 u84 84),(R (R Z5552 u102 102) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2108,(R Z6524 u94 94),Z2108,Z2108⟩,⟨Z3071,Z7756,Z3071,Z3071⟩,(R Z4634 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4966 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1300,(R Z5810 u102 102),Z1300,Z1300⟩,⟨Z2366,Z6771,Z2366,Z2366⟩,(R u127 Z3295 127)⟩,⟨⟨(R u1 Z426 1),Z5102,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1470,Z6106,Z1470,Z1470⟩,⟨(R u113 Z2633 113),(R Z7116 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3635⟩,⟨⟨(R u70 Z702 70),(R (R Z5386 u102 102) u112 112),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u100 Z1799 100),Z6315,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2917 49),Z7596,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3881⟩,⟨⟨(R Z1048 u17 17),(R Z5581 u112 112),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨Z2146,(R Z6562 u118 118),Z2146,Z2146⟩,⟨(R Z3121 u108 108),Z7850,(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R (R (R Z4740 u72 72) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4989 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5846 u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6818 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3418⟩,⟨⟨Z480,Z5135,Z480,Z480⟩,⟨Z1510,Z6136,Z1510,Z1510⟩,⟨(R Z2695 u84 84),Z7160,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3697⟩,⟨⟨(R u79 Z751 79),Z5429,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1892,(R Z6444 u118 118),Z1892,Z1892⟩,⟨(R u113 Z2958 113),Z7646,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4078 u76 76) u96 96)⟩,⟨⟨(R u18 Z1094 18),(R Z5657 u96 96),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R Z2236 u108 108),Z6599,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3175,(R Z4799 u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R (R Z5023 u76 76) u102 102),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1392,Z5891,Z1392,Z1392⟩,⟨(R u113 Z2531 113),(R Z6838 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3510⟩,⟨⟨(R u15 Z531 15),(R Z5164 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6234,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2775,(R Z7341 u118 118),Z2775,Z2775⟩,Z3759⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5509,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,Z6483,Z1977,Z1977⟩,⟨(R Z3014 u106 106),(R Z7693 u94 94),(R Z3014 u106 106),(R Z3014 u106 106)⟩,Z4422⟩,⟨⟨(R u88 (R (R Z1231 u72 72) u84 84) 88),Z5707,(R u88 (R (R Z1231 u72 72) u84 84) 88),(R u88 (R (R Z1231 u72 72) u84 84) 88)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6664,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,(R (R Z3229 u94 94) u118 118),(R (R Z4858 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4938 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1287,(R (R Z5789 u102 102) u106 106),Z1287,Z1287⟩,⟨Z2354,Z6732,Z2354,Z2354⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z341 79),(R Z5050 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u20 Z1412 20),Z6007,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2575 113),Z7081,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3598⟩,⟨⟨(R u79 Z656 79),Z5338,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1733 u36 36),Z6280,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7466 u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3848⟩,⟨⟨(R u20 (R u18 Z974 18) 20),(R Z5557 u102 102),(R u20 (R u18 Z974 18) 20),(R u20 (R u18 Z974 18) 20)⟩,⟨(R Z2131 u106 106),Z6535,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u44 Z3091 44),(R Z7766 u118 118),(R u44 Z3091 44),(R u44 Z3091 44)⟩,Z4674⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4971 u76 76),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1304,(R Z5815 u102 102),Z1304,Z1304⟩,⟨Z2371,(R Z6777 u118 118),Z2371,Z2371⟩,Z3320⟩,⟨⟨(R u65 Z441 65),(R Z5108 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1496 u94 94),Z6112,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2645,(R Z7127 u94 94),Z2645,Z2645⟩,Z3642⟩,⟨⟨(R u70 Z715 70),(R (R Z5399 u106 106) u112 112),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1817,Z6347,Z1817,Z1817⟩,⟨(R u49 Z2927 49),(R Z7630 u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R Z3990 u72 72)⟩,⟨⟨Z1057,Z5585,Z1057,Z1057⟩,⟨(R u44 Z2150 44),Z6567,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u63 Z3127 63),(R (R Z4745 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4997 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1355,(R Z5850 u106 106),Z1355,Z1355⟩,⟨(R u49 Z2510 49),Z6823,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3437⟩,⟨⟨Z484,(R (R Z5141 u96 96) u106 106),Z484,Z484⟩,⟨Z1514,Z6147,Z1514,Z1514⟩,⟨(R u49 Z2719 49),Z7169,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3706⟩,⟨⟨(R u79 Z757 79),(R (R Z5474 u102 102) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1897,(R Z6452 u94 94),Z1897,Z1897⟩,⟨Z2989,Z7651,Z2989,Z2989⟩,(R Z4100 u76 76)⟩,⟨⟨(R Z1153 u24 24),(R Z5662 u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,Z6616,Z2241,Z2241⟩,Z3195,(R (R Z4819 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5027 u76 76) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1396 20),Z5966,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2535 113),(R Z6846 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3524⟩,⟨⟨(R u79 Z556 79),(R (R Z5174 u106 106) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6248,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2779,(R Z7352 u94 94),Z2779,Z2779⟩,Z3764⟩,⟨⟨(R u18 (R Z889 u17 17) 18),(R Z5521 u96 96),(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨(R u104 Z2004 104),Z6490,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3024 63),(R Z7697 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4478 u102 102)⟩,⟨⟨Z1235,(R (R Z5723 u96 96) u102 102),Z1235,Z1235⟩,⟨Z2318,Z6671,Z2318,Z2318⟩,(R u63 Z3247 63),(R (R Z4879 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4948 u76 76) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1292,(R (R Z5797 u102 102) u106 106),Z1292,Z1292⟩,⟨Z2358,Z6738,Z2358,Z2358⟩,(R u63 Z3269 63)⟩,⟨⟨(R Z349 u72 72),(R Z5054 u76 76),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6017,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2598 49),Z7106,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3615⟩,⟨⟨(R u79 Z660 79),(R Z5352 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6286 u118 118),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u104 Z2891 104),Z7487,(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3861⟩,⟨⟨(R u20 (R u18 Z985 18) 20),(R Z5567 u106 106),(R u20 (R u18 Z985 18) 20),(R u20 (R u18 Z985 18) 20)⟩,⟨(R u44 Z2137 44),Z6546,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3106,Z7805,Z3106,Z3106⟩,(R Z4694 u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z4975 u76 76) u112 112),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u18 Z1308 18),(R Z5833 u112 112),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6783,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3357⟩,⟨⟨(R u65 Z450 65),Z5114,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1502,Z6123,Z1502,Z1502⟩,⟨(R Z2668 u36 36),Z7134,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3649⟩,⟨⟨(R u15 Z735 15),Z5406,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z6408 u94 94),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u113 Z2940 113),(R Z7634 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z4006 u72 72) u96 96)⟩,⟨⟨Z1070,(R (R Z5601 u96 96) u106 106),Z1070,Z1070⟩,⟨Z2154,Z6579,Z2154,Z2154⟩,(R u127 Z3152 127),(R (R Z4749 u72 72) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5005 u76 76) u96 96) u106 106),Z141,Z141⟩,⟨Z1369,Z5860,Z1369,Z1369⟩,⟨(R u49 Z2518 49),Z6828,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3462⟩,⟨⟨(R Z506 u76 76),(R Z5145 u96 96),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1518,Z6158,Z1518,Z1518⟩,⟨(R u113 Z2744 113),Z7304,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3730⟩,⟨⟨(R u15 Z762 15),(R (R Z5490 u106 106) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1919 u102 102),Z6459,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2995,Z7677,Z2995,Z2995⟩,(R Z4116 u76 76)⟩,⟨⟨(R u88 Z1159 88),(R Z5679 u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u44 Z2248 44),(R Z6623 u118 118),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3199,(R Z4825 u72 72)⟩⟩,⟨⟨⟨(R (R u70 Z294 70) u72 72),(R (R Z5036 u76 76) u106 106),(R (R u70 Z294 70) u72 72),(R (R u70 Z294 70) u72 72)⟩,⟨Z1400,Z5982,Z1400,Z1400⟩,⟨(R u113 Z2540 113),Z6860,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3540⟩,⟨⟨(R u44 Z580 44),(R Z5189 u112 112),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1629,Z6255,Z1629,Z1629⟩,⟨(R u63 Z2826 63),Z7361,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3794⟩,⟨⟨Z934,(R Z5528 u112 112),Z934,Z934⟩,⟨Z2029,(R Z6495 u94 94),Z2029,Z2029⟩,⟨(R u127 Z3049 127),(R (R Z7710 u94 94) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4522 u96 96)⟩,⟨⟨(R Z1257 u17 17),(R (R Z5733 u96 96) u106 106),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2329,(R Z6695 u118 118),Z2329,Z2329⟩,(R u127 Z3251 127),(R Z4892 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4909 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1267,(R (R Z5739 u96 96) u112 112),Z1267,Z1267⟩,⟨Z2347,(R Z6703 u118 118),Z2347,Z2347⟩,(R u127 Z3256 127)⟩,⟨⟨(R (R (R u70 Z299 70) u72 72) u102 102),(R (R Z5041 u76 76) u106 106),(R (R (R u70 Z299 70) u72 72) u102 102),(R (R (R u70 Z299 70) u72 72) u102 102)⟩,⟨(R u20 Z1405 20),(R Z5988 u94 94),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u49 Z2547 49),Z7056,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3559⟩,⟨⟨(R u15 Z621 15),(R Z5320 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6263,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2847 127),Z7422,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3828⟩,⟨⟨(R Z964 u84 84),(R (R Z5538 u96 96) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2104,(R Z6519 u94 94),Z2104,Z2104⟩,⟨(R u127 Z3061 127),(R Z7731 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4594 u102 102) u106 106)⟩⟩,⟨⟨⟨Z35,(R Z4960 u76 76),Z35,Z35⟩,⟨(R u18 Z1297 18),(R (R Z5803 u102 102) u112 112),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2363,Z6767,Z2363,Z2363⟩,(R u63 Z3274 63)⟩,⟨⟨Z406,(R Z5081 u106 106),Z406,Z406⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z6024 u118 118),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2623 113),Z7112,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3620⟩,⟨⟨Z690,(R (R Z5369 u96 96) u112 112),Z690,Z690⟩,⟨(R Z1789 u36 36),(R Z6306 u94 94),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7585 u94 94),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3875⟩,⟨⟨(R Z1044 u17 17),Z5574,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z2143,Z6557,Z2143,Z2143⟩,⟨(R Z3118 u108 108),Z7839,(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R (R Z4735 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4982 u76 76) u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5841 u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6807 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3397⟩,⟨⟨Z472,(R Z5131 u106 106),Z472,Z472⟩,⟨Z1507,Z6131,Z1507,Z1507⟩,⟨(R u100 Z2685 100),Z7149,(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3680⟩,⟨⟨(R u79 Z747 79),Z5418,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6428,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2953 113),(R (R Z7641 u94 94) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4046 u72 72)⟩,⟨⟨(R u18 Z1081 18),(R Z5649 u112 112),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2229,Z6591,Z2229,Z2229⟩,(R u127 Z3164 127),(R (R Z4761 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5010 u76 76) u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1387,(R Z5871 u112 112),Z1387,Z1387⟩,⟨(R u113 Z2528 113),(R Z6835 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3493⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z5161 u102 102) u112 112),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1525,(R Z6164 u118 118),Z1525,Z1525⟩,⟨Z2769,Z7337,Z2769,Z2769⟩,Z3749⟩,⟨⟨(R u15 Z767 15),Z5497,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1930,Z6472,Z1930,Z1930⟩,⟨Z3009,Z7686,Z3009,Z3009⟩,(R Z4354 u112 112)⟩,⟨⟨Z1181,(R Z5703 u112 112),Z1181,Z1181⟩,⟨(R u44 Z2258 44),Z6660,(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R Z3226 u94 94),(R (R (R Z4852 u72 72) u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4916 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1283,(R (R Z5749 u96 96) u112 112),Z1283,Z1283⟩,⟨Z2351,Z6708,Z2351,Z2351⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z314 15),(R Z5045 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u20 Z1409 20),Z5996,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7067,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3589⟩,⟨⟨(R u79 Z646 79),(R Z5331 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6272,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2859,Z7450,Z2859,Z2859⟩,Z3832⟩,⟨⟨Z969,(R Z5554 u102 102),Z969,Z969⟩,⟨Z2109,(R (R Z6527 u94 94) u118 118),Z2109,Z2109⟩,⟨(R u44 Z3083 44),Z7758,(R u44 Z3083 44),(R u44 Z3083 44)⟩,(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R Z4967 u76 76),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1301,(R (R Z5811 u102 102) u112 112),Z1301,Z1301⟩,⟨Z2367,Z6773,Z2367,Z2367⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u65 Z434 65),Z5103,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1491,Z6107,Z1491,Z1491⟩,⟨(R u113 Z2634 113),Z7117,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3637⟩,⟨⟨(R u70 Z706 70),(R Z5388 u102 102),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u100 Z1800 100),Z6334,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u49 Z2920 49),Z7611,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3882⟩,⟨⟨Z1051,(R Z5582 u112 112),Z1051,Z1051⟩,⟨(R u44 Z2147 44),(R Z6563 u118 118),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3122 u108 108),(R Z7851 u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R (R (R Z4742 u72 72) u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4991 u76 76) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5847 u106 106) u112 112),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6819,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3420⟩,⟨⟨Z481,Z5136,Z481,Z481⟩,⟨Z1511,Z6138,Z1511,Z1511⟩,⟨Z2700,Z7162,Z2700,Z2700⟩,Z3699⟩,⟨⟨(R u79 Z752 79),(R Z5447 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1893,Z6446,Z1893,Z1893⟩,⟨Z2961,Z7648,Z2961,Z2961⟩,(R (R Z4086 u76 76) u102 102)⟩,⟨⟨(R (R Z1100 u6 6) u24 24),(R (R Z5659 u96 96) u112 112),(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R Z2237 u108 108),Z6600,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3177,(R (R Z4806 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R (R Z5024 u76 76) u102 102),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1393,Z5895,Z1393,Z1393⟩,⟨(R u113 Z2532 113),Z6840,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3517⟩,⟨⟨(R u79 Z550 79),(R Z5165 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6242,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2776,Z7342,Z2776,Z2776⟩,Z3761⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5510 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1989,Z6484,Z1989,Z1989⟩,⟨(R Z3015 u106 106),(R Z7694 u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩,(R Z4426 u96 96)⟩,⟨⟨(R (R u88 (R Z1232 u72 72) 88) u96 96),(R (R (R Z5718 u96 96) u102 102) u106 106),(R (R u88 (R Z1232 u72 72) 88) u96 96),(R (R u88 (R Z1232 u72 72) 88) u96 96)⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6667 u118 118),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,(R u63 Z3234 63),(R (R (R Z4869 u72 72) u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4943 u76 76) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1288,(R (R Z5792 u102 102) u112 112),Z1288,Z1288⟩,⟨Z2355,Z6735,Z2355,Z2355⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z343 79),(R (R Z5051 u76 76) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1413,Z6008,Z1413,Z1413⟩,⟨(R (R Z2593 u82 82) u118 118),Z7095,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3602⟩,⟨⟨(R u79 Z657 79),Z5339,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1735 u36 36),Z6282,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7483,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3849⟩,⟨⟨(R u20 Z978 20),(R Z5558 u102 102),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2133 u106 106),Z6536,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3093,Z7767,Z3093,Z3093⟩,(R Z4678 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4972 u76 76) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z1305 18),(R Z5816 u102 102),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2384,Z6778,Z2384,Z2384⟩,Z3324⟩,⟨⟨(R u65 Z446 65),Z5109,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1497 u94 94),Z6118,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2647,Z7129,Z2647,Z2647⟩,Z3644⟩,⟨⟨(R Z720 u94 94),(R Z5401 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6402,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u49 Z2929 49),Z7631,(R u49 Z2929 49),(R u49 Z2929 49)⟩,(R Z3994 u72 72)⟩,⟨⟨Z1058,Z5586,Z1058,Z1058⟩,⟨(R u44 Z2151 44),Z6568,(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u63 Z3128 63),(R (R Z4746 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5000 u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1364,(R Z5857 u112 112),Z1364,Z1364⟩,⟨(R u49 Z2511 49),Z6825,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3452⟩,⟨⟨Z485,(R Z5142 u96 96),Z485,Z485⟩,⟨Z1515,Z6148,Z1515,Z1515⟩,⟨(R u113 Z2738 113),Z7171,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3725⟩,⟨⟨(R u15 Z759 15),(R Z5481 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1911,Z6454,Z1911,Z1911⟩,⟨Z2990,Z7663,Z2990,Z2990⟩,(R (R Z4106 u76 76) u112 112)⟩,⟨⟨(R Z1154 u24 24),(R (R Z5673 u102 102) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2243 44),Z6618,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3196,(R (R Z4822 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5028 u76 76) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1397,Z5968,Z1397,Z1397⟩,⟨(R u113 Z2536 113),Z6847,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3525⟩,⟨⟨(R u79 Z557 79),(R Z5177 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6250 u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2806,Z7358,Z2806,Z2806⟩,Z3765⟩,⟨⟨Z917,(R Z5523 u102 102),Z917,Z917⟩,⟨(R u104 Z2006 104),Z6491,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z3025 63),(R Z7702 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4498 u112 112)⟩,⟨⟨Z1236,(R (R Z5724 u96 96) u102 102),Z1236,Z1236⟩,⟨Z2319,Z6672,Z2319,Z2319⟩,(R u127 Z3248 127),(R (R (R Z4885 u72 72) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4950 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u18 Z1293 18),(R (R (R Z5798 u102 102) u106 106) u112 112),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2359,Z6742,Z2359,Z2359⟩,(R u63 Z3270 63)⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),(R Z5056 u76 76),(R (R (R Z376 u6 6) u24 24) u40 40),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨(R (R Z1442 u84 84) u96 96),Z6018,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u49 Z2606 49),(R Z7107 u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3616⟩,⟨⟨Z669,Z5362,Z669,Z669⟩,⟨Z1765,(R Z6288 u118 118),Z1765,Z1765⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7567 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,Z3864⟩,⟨⟨(R u20 (R u18 Z986 18) 20),(R (R Z5568 u106 106) u112 112),(R u20 (R u18 Z986 18) 20),(R u20 (R u18 Z986 18) 20)⟩,⟨(R u44 Z2138 44),Z6547,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3108,Z7812,Z3108,Z3108⟩,(R Z4714 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4976 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1317,(R Z5834 u112 112),Z1317,Z1317⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6789,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,Z3366⟩,⟨⟨(R u65 Z452 65),(R Z5116 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1503,Z6124,Z1503,Z1503⟩,⟨Z2678,(R Z7135 u118 118),Z2678,Z2678⟩,Z3651⟩,⟨⟨(R u15 Z741 15),(R Z5408 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6410,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u113 Z2943 113),(R Z7635 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4014 u72 72) u102 102)⟩,⟨⟨Z1072,(R (R Z5604 u96 96) u112 112),Z1072,Z1072⟩,⟨Z2155,Z6580,Z2155,Z2155⟩,(R u127 Z3153 127),(R (R Z4750 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z5006 u76 76) u96 96),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1375,Z5862,Z1375,Z1375⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6829 u94 94),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,Z3464⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5146 u96 96),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1519,Z6159,Z1519,Z1519⟩,⟨(R u113 Z2745 113),Z7324,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3735⟩,⟨⟨(R u15 Z763 15),(R Z5491 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1920 u102 102),Z6460,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2998,Z7682,Z2998,Z2998⟩,(R Z4118 u76 76)⟩,⟨⟨(R u88 Z1161 88),(R Z5687 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 Z2249 44),(R Z6624 u118 118),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3201,(R (R Z4838 u72 72) u96 96)⟩⟩,⟨⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),(R (R Z5037 u76 76) u106 106),(R (R (R u70 Z295 70) u72 72) u102 102),(R (R (R u70 Z295 70) u72 72) u102 102)⟩,⟨Z1401,Z5983,Z1401,Z1401⟩,⟨(R u49 Z2543 49),Z6870,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3542⟩,⟨⟨(R u44 Z581 44),Z5191,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1630 u24 24),Z6256,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2834 127),Z7374,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3810⟩,⟨⟨Z935,Z5531,Z935,Z935⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6499 u94 94),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u127 Z3050 127),(R Z7720 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4530 u96 96)⟩,⟨⟨(R Z1259 u17 17),(R (R (R Z5734 u96 96) u106 106) u112 112),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2338,(R Z6696 u118 118),Z2338,Z2338⟩,(R u127 Z3252 127),(R (R Z4899 u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4910 u76 76) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1273,(R Z5742 u96 96),Z1273,Z1273⟩,⟨Z2348,(R Z6704 u118 118),Z2348,Z2348⟩,(R u127 Z3257 127)⟩,⟨⟨Z300,(R Z5042 u76 76),Z300,Z300⟩,⟨Z1406,Z5991,Z1406,Z1406⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z7057 u94 94),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3560⟩,⟨⟨(R u15 Z622 15),Z5327,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6264,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2849 127),(R Z7434 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3829⟩,⟨⟨(R Z965 u84 84),(R Z5540 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2105,(R Z6520 u94 94),Z2105,Z2105⟩,⟨(R u127 Z3062 127),Z7745,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4606 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4962 u76 76) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1298,(R Z5805 u102 102),Z1298,Z1298⟩,⟨Z2364,(R Z6768 u94 94),Z2364,Z2364⟩,(R u127 Z3291 127)⟩,⟨⟨(R u1 Z414 1),(R Z5084 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1447,Z6027,Z1447,Z1447⟩,⟨(R u113 Z2624 113),Z7114,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3632⟩,⟨⟨Z694,(R Z5372 u96 96),Z694,Z694⟩,⟨Z1791,Z6310,Z1791,Z1791⟩,⟨Z2912,(R Z7587 u94 94),Z2912,Z2912⟩,Z3879⟩,⟨⟨(R Z1045 u17 17),(R Z5577 u112 112),(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨Z2144,Z6559,Z2144,Z2144⟩,⟨Z3119,Z7841,Z3119,Z3119⟩,(R (R Z4736 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4984 u76 76) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5842 u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6814,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3412⟩,⟨⟨Z475,Z5132,Z475,Z475⟩,⟨Z1508,Z6132,Z1508,Z1508⟩,⟨(R u100 Z2687 100),(R Z7150 u118 118),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3682⟩,⟨⟨(R u79 Z748 79),Z5419,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1873,Z6436,Z1873,Z1873⟩,⟨(R u113 Z2955 113),(R Z7642 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4070 u76 76)⟩,⟨⟨(R u18 Z1083 18),(R (R Z5654 u96 96) u102 102),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2230,(R Z6595 u118 118),Z2230,Z2230⟩,(R u127 Z3165 127),(R Z4767 u72 72)⟩⟩,⟨⟨⟨(R Z218 u6 6),(R (R Z5011 u76 76) u96 96),(R Z218 u6 6),(R Z218 u6 6)⟩,⟨Z1389,Z5872,Z1389,Z1389⟩,⟨(R u113 Z2529 113),(R Z6836 u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3495⟩,⟨⟨(R u15 Z518 15),(R Z5162 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1553,Z6166,Z1553,Z1553⟩,⟨Z2773,Z7339,Z2773,Z2773⟩,Z3756⟩,⟨⟨(R u15 Z768 15),(R Z5504 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1932,Z6479,Z1932,Z1932⟩,⟨(R Z3012 u106 106),(R Z7687 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z4366⟩,⟨⟨(R u88 Z1212 88),(R Z5704 u112 112),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨(R u44 Z2261 44),Z6662,(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R (R Z3227 u94 94) u118 118),(R (R (R Z4855 u72 72) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),(R (R Z4917 u76 76) u112 112),(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨Z1285,(R Z5751 u96 96),Z1285,Z1285⟩,⟨Z2352,(R Z6711 u118 118),Z2352,Z2352⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z320 15),(R Z5046 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1410,Z5999,Z1410,Z1410⟩,⟨(R u113 Z2569 113),Z7070,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3591⟩,⟨⟨(R u79 Z647 79),(R Z5333 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6278,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2860,(R Z7451 u118 118),Z2860,Z2860⟩,Z3842⟩,⟨⟨(R u20 (R u18 Z972 18) 20),(R (R Z5555 u102 102) u112 112),(R u20 (R u18 Z972 18) 20),(R u20 (R u18 Z972 18) 20)⟩,⟨Z2122,(R Z6531 u94 94),Z2122,Z2122⟩,⟨(R u44 Z3085 44),Z7763,(R u44 Z3085 44),(R u44 Z3085 44)⟩,(R (R Z4660 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4968 u76 76) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u18 Z1302 18),(R (R Z5812 u102 102) u112 112),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2368,Z6775,Z2368,Z2368⟩,Z3317⟩,⟨⟨(R u65 Z437 65),(R Z5104 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1494 u94 94),Z6108,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2635 113),(R Z7118 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3639⟩,⟨⟨(R u70 Z708 70),(R Z5389 u102 102),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1809,Z6336,Z1809,Z1809⟩,⟨(R u49 Z2921 49),Z7627,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3883⟩,⟨⟨Z1052,(R Z5583 u112 112),Z1052,Z1052⟩,⟨(R u44 Z2148 44),(R Z6564 u118 118),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R Z3123 u108 108),(R Z7852 u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R (R Z4743 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4993 u76 76) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1341,(R (R Z5848 u106 106) u112 112),Z1341,Z1341⟩,⟨(R Z2478 u40 40),Z6820,(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3434⟩,⟨⟨Z482,Z5137,Z482,Z482⟩,⟨Z1512,Z6139,Z1512,Z1512⟩,⟨(R u49 Z2706 49),Z7167,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3703⟩,⟨⟨(R u79 Z753 79),(R (R Z5457 u96 96) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1894,Z6448,Z1894,Z1894⟩,⟨Z2965,Z7649,Z2965,Z2965⟩,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨(R u88 (R u70 Z1105 70) 88),(R Z5660 u96 96),(R u88 (R u70 Z1105 70) 88),(R u88 (R u70 Z1105 70) 88)⟩,⟨(R Z2238 u108 108),Z6607,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3182,(R Z4814 u72 72)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R (R (R Z5025 u76 76) u102 102) u112 112),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1394,Z5959,Z1394,Z1394⟩,⟨(R u113 Z2533 113),Z6842,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3521⟩,⟨⟨(R u79 Z551 79),(R Z5172 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6244,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2777,(R Z7343 u94 94),Z2777,Z2777⟩,Z3762⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5514 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2001 u40 40),(R Z6487 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z3016 u106 106),(R (R Z7695 u94 94) u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩,(R Z4454 u112 112)⟩,⟨⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u96 96),(R (R (R Z5721 u96 96) u102 102) u112 112),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u96 96)⟩,⟨Z2295,(R Z6668 u118 118),Z2295,Z2295⟩,(R u63 Z3238 63),(R (R (R Z4872 u72 72) u102 102) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4945 u76 76) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u18 Z1290 18),(R Z5795 u102 102),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2356,Z6736,Z2356,Z2356⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z344 79),(R (R Z5052 u76 76) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u20 Z1414 20),Z6015,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2594,(R Z7096 u94 94),Z2594,Z2594⟩,Z3613⟩,⟨⟨(R u79 Z658 79),Z5340,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1736 u36 36),Z6283,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7484 u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3854⟩,⟨⟨(R u20 Z980 20),Z5564,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2134 u106 106),Z6539,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3099,(R Z7768 u118 118),Z3099,Z3099⟩,(R Z4680 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4973 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z1306 18),(R (R Z5819 u106 106) u112 112),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z6781,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,Z3325⟩,⟨⟨(R u65 Z447 65),(R Z5111 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,Z6119,Z1499,Z1499⟩,⟨(R u20 Z2654 20),Z7131,(R u20 Z2654 20),(R u20 Z2654 20)⟩,Z3645⟩,⟨⟨(R u15 Z728 15),(R Z5402 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u100 Z1847 100),Z6404,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2930 49),(R Z7632 u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R Z3998 u72 72)⟩,⟨⟨Z1059,(R Z5591 u106 106),Z1059,Z1059⟩,⟨(R u44 Z2152 44),Z6571,(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u63 Z3140 63),(R (R (R Z4747 u72 72) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5001 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1366,(R Z5858 u112 112),Z1366,Z1366⟩,⟨(R u49 Z2514 49),Z6826,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3456⟩,⟨⟨Z491,(R Z5143 u96 96),Z491,Z491⟩,⟨Z1516,Z6155,Z1516,Z1516⟩,⟨(R u113 Z2739 113),(R Z7172 u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3726⟩,⟨⟨(R u15 Z760 15),Z5486,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1912,Z6455,Z1912,Z1912⟩,⟨Z2991,(R Z7665 u118 118),Z2991,Z2991⟩,(R (R Z4108 u76 76) u112 112)⟩,⟨⟨(R u88 Z1156 88),(R (R Z5676 u102 102) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u44 Z2245 44),Z6619,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3197,(R Z4823 u72 72)⟩⟩,⟨⟨⟨(R u70 Z281 70),(R (R Z5029 u76 76) u106 106),(R u70 Z281 70),(R u70 Z281 70)⟩,⟨Z1398,Z5979,Z1398,Z1398⟩,⟨(R u113 Z2537 113),Z6853,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3528⟩,⟨⟨(R Z562 u76 76),(R Z5183 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1627 u24 24),(R Z6252 u94 94),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2814 63),Z7359,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3767⟩,⟨⟨(R u20 Z922 20),(R Z5525 u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 Z2007 104),Z6492,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3037 63),(R Z7708 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4506⟩,⟨⟨Z1248,(R (R Z5728 u96 96) u112 112),Z1248,Z1248⟩,⟨Z2326,Z6691,Z2326,Z2326⟩,(R u127 Z3249 127),(R (R Z4886 u72 72) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4952 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1294,(R (R Z5799 u102 102) u106 106),Z1294,Z1294⟩,⟨Z2360,Z6745,Z2360,Z2360⟩,(R u63 Z3271 63)⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),Z5074,(R (R (R Z377 u6 6) u24 24) u40 40),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨(R (R Z1443 u76 76) u96 96),Z6019,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u49 Z2610 49),Z7108,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3617⟩,⟨⟨Z671,(R (R Z5366 u96 96) u106 106),Z671,Z671⟩,⟨(R Z1786 u36 36),Z6290,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u104 Z2902 104),Z7574,(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3866⟩,⟨⟨(R (R u20 Z995 20) u24 24),(R Z5570 u106 106),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨(R u44 Z2139 44),Z6548,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3110,Z7816,Z3110,Z3110⟩,(R Z4716 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z4977 u76 76),Z88,Z88⟩,⟨Z1318,(R Z5838 u106 106),Z1318,Z1318⟩,⟨Z2401,Z6790,Z2401,Z2401⟩,Z3392⟩,⟨⟨Z455,(R Z5120 u106 106),Z455,Z455⟩,⟨Z1504,(R Z6126 u94 94),Z1504,Z1504⟩,⟨(R u100 Z2679 100),Z7136,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3661⟩,⟨⟨(R u79 Z743 79),(R Z5412 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6411,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u113 Z2946 113),(R Z7637 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4018 u72 72)⟩,⟨⟨Z1074,(R Z5606 u96 96),Z1074,Z1074⟩,⟨Z2156,Z6587,Z2156,Z2156⟩,(R u127 Z3154 127),(R Z4754 u72 72)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5007 u76 76) u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1376,(R Z5865 u112 112),Z1376,Z1376⟩,⟨(R u113 Z2525 113),(R Z6830 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3488⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5147 u96 96),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1520,Z6160,Z1520,Z1520⟩,⟨(R Z2750 u118 118),Z7331,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3742⟩,⟨⟨(R u15 Z764 15),(R Z5492 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1922 u102 102),Z6463,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3002,(R Z7683 u118 118),Z3002,Z3002⟩,(R Z4326 u96 96)⟩,⟨⟨(R u88 Z1162 88),(R (R Z5689 u106 106) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u44 Z2252 44),Z6627,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3209,(R (R Z4845 u72 72) u112 112)⟩⟩,⟨⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R Z5038 u76 76) u106 106) u112 112),(R (R (R u70 Z296 70) u72 72) u102 102),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨(R u20 Z1402 20),Z5984,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2544 49),Z6878,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3543⟩,⟨⟨(R u44 Z583 44),Z5192,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1631 u24 24),Z6258,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2837 127),Z7392,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3813⟩,⟨⟨Z960,(R (R Z5533 u96 96) u102 102),Z960,Z960⟩,⟨(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112),(R Z6500 u94 94),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112),(R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112)⟩,⟨(R u127 Z3051 127),(R Z7727 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4534 u96 96)⟩,⟨⟨(R Z1260 u17 17),(R (R Z5735 u96 96) u106 106),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2343,Z6698,Z2343,Z2343⟩,(R u127 Z3253 127),(R Z4905 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4912 u76 76) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1280,(R (R Z5747 u96 96) u112 112),Z1280,Z1280⟩,⟨Z2349,Z6706,Z2349,Z2349⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z5043 u76 76) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1407,Z5992,Z1407,Z1407⟩,⟨(R u49 Z2549 49),Z7058,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3561⟩,⟨⟨(R u15 Z634 15),Z5328,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6270,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2850 127),(R Z7440 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3830⟩,⟨⟨(R Z966 u84 84),(R Z5541 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2107,(R Z6523 u94 94),Z2107,Z2107⟩,⟨(R u127 Z3063 127),Z7755,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4618 u102 102)⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z4964 u76 76),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z1299 18),(R (R Z5807 u102 102) u112 112),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2365,Z6769,Z2365,Z2365⟩,(R u127 Z3292 127)⟩,⟨⟨(R u1 Z415 1),(R Z5095 u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1452,Z6028,Z1452,Z1452⟩,⟨(R u113 Z2632 113),Z7115,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3633⟩,⟨⟨(R Z695 u6 6),(R (R Z5383 u102 102) u106 106),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R u100 Z1796 100),Z6311,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2914 49),Z7594,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3880⟩,⟨⟨(R Z1046 u17 17),Z5579,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z2145,Z6560,Z2145,Z2145⟩,⟨(R Z3120 u108 108),(R Z7842 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R (R Z4739 u72 72) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4987 u76 76) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1337 u94 94),(R (R Z5843 u106 106) u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6817,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3417⟩,⟨⟨Z478,(R Z5134 u112 112),Z478,Z478⟩,⟨Z1509,Z6135,Z1509,Z1509⟩,⟨(R u100 Z2690 100),Z7159,(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3686⟩,⟨⟨(R u79 Z750 79),(R Z5424 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1881,Z6440,Z1881,Z1881⟩,⟨(R u113 Z2956 113),Z7644,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4074 u76 76)⟩,⟨⟨Z1085,(R (R Z5656 u96 96) u106 106),Z1085,Z1085⟩,⟨Z2235,(R Z6596 u118 118),Z2235,Z2235⟩,(R u127 Z3166 127),(R (R Z4788 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R Z5022 u76 76) u102 102) u106 106),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1390,Z5882,Z1390,Z1390⟩,⟨(R u113 Z2530 113),(R (R Z6837 u94 94) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3496⟩,⟨⟨(R u15 Z519 15),(R Z5163 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6168,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2774,Z7340,Z2774,Z2774⟩,Z3758⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R Z5505 u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112)⟩,⟨Z1941,Z6482,Z1941,Z1941⟩,⟨Z3013,(R Z7689 u94 94),Z3013,Z3013⟩,Z4419⟩,⟨⟨(R (R u88 (R (R Z1229 u72 72) u84 84) 88) u96 96),Z5706,(R (R u88 (R (R Z1229 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1229 u72 72) u84 84) 88) u96 96)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6663,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,(R (R Z3228 u94 94) u118 118),(R (R Z4857 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4920 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1286,(R Z5752 u96 96),Z1286,Z1286⟩,⟨Z2353,(R Z6712 u118 118),Z2353,Z2353⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z340 79),(R (R Z5047 u76 76) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u20 Z1411 20),Z6000,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2570 113),Z7079,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3595⟩,⟨⟨(R u79 Z648 79),(R Z5336 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1712,Z6279,Z1712,Z1712⟩,⟨Z2870,Z7458,Z2870,Z2870⟩,Z3847⟩,⟨⟨(R u20 (R u18 Z973 18) 20),(R Z5556 u102 102),(R u20 (R u18 Z973 18) 20),(R u20 (R u18 Z973 18) 20)⟩,⟨(R Z2130 u106 106),(R Z6532 u94 94),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u44 Z3087 44),Z7765,(R u44 Z3087 44),(R u44 Z3087 44)⟩,(R Z4668 u106 106)⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4970 u76 76) u102 102),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u18 Z1303 18),(R (R Z5813 u102 102) u112 112),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2369,Z6776,Z2369,Z2369⟩,Z3318⟩,⟨⟨(R u65 Z440 65),(R Z5106 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1495 u94 94),Z6110,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2636 113),(R Z7125 u94 94),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3641⟩,⟨⟨(R u70 Z712 70),(R Z5397 u106 106),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1811,(R Z6343 u118 118),Z1811,Z1811⟩,⟨(R u49 Z2926 49),Z7629,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3886⟩,⟨⟨Z1053,Z5584,Z1053,Z1053⟩,⟨(R u44 Z2149 44),Z6566,(R u44 Z2149 44),(R u44 Z2149 44)⟩,Z3124,(R (R (R Z4744 u72 72) u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4995 u76 76) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1343,(R (R Z5849 u106 106) u112 112),Z1343,Z1343⟩,⟨(R u49 Z2509 49),Z6821,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3436⟩,⟨⟨Z483,(R (R Z5139 u96 96) u102 102),Z483,Z483⟩,⟨Z1513,Z6140,Z1513,Z1513⟩,⟨(R u49 Z2707 49),(R Z7168 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3704⟩,⟨⟨(R u79 Z754 79),(R (R Z5460 u96 96) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1896,(R Z6450 u94 94),Z1896,Z1896⟩,⟨Z2988,(R Z7650 u118 118),Z2988,Z2988⟩,(R Z4098 u76 76)⟩,⟨⟨Z1129,(R Z5661 u96 96),Z1129,Z1129⟩,⟨(R Z2240 u108 108),Z6615,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3194,(R (R Z4815 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5026 u76 76) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1395,Z5960,Z1395,Z1395⟩,⟨(R u113 Z2534 113),Z6845,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3522⟩,⟨⟨(R u79 Z555 79),(R Z5173 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6246,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2778,(R Z7350 u94 94),Z2778,Z2778⟩,Z3763⟩,⟨⟨(R u20 (R u18 Z875 18) 20),Z5519,(R u20 (R u18 Z875 18) 20),(R u20 (R u18 Z875 18) 20)⟩,⟨(R Z2002 u40 40),(R Z6488 u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z3017 u106 106),(R Z7696 u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩,(R Z4470 u96 96)⟩,⟨⟨(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u96 96),(R (R Z5722 u96 96) u102 102),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u96 96)⟩,⟨Z2300,Z6670,Z2300,Z2300⟩,(R u63 Z3241 63),(R (R Z4874 u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4946 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1291,(R (R Z5796 u102 102) u106 106),Z1291,Z1291⟩,⟨Z2357,(R Z6737 u94 94),Z2357,Z2357⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z346 79),(R (R Z5053 u76 76) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1424,Z6016,Z1424,Z1424⟩,⟨(R u49 Z2597 49),Z7104,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3614⟩,⟨⟨(R u79 Z659 79),(R Z5341 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1737,Z6284,Z1737,Z1737⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7486 u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3860⟩,⟨⟨(R u20 (R u18 Z984 18) 20),(R Z5566 u106 106),(R u20 (R u18 Z984 18) 20),(R u20 (R u18 Z984 18) 20)⟩,⟨Z2135,Z6540,Z2135,Z2135⟩,⟨Z3101,Z7791,Z3101,Z3101⟩,Z4686⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4974 u76 76),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1307,Z5831,Z1307,Z1307⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6782 u94 94),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,Z3352⟩,⟨⟨(R u65 Z449 65),Z5113,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1501,Z6120,Z1501,Z1501⟩,⟨(R u20 Z2665 20),Z7133,(R u20 Z2665 20),(R u20 Z2665 20)⟩,Z3647⟩,⟨⟨(R u15 Z732 15),(R Z5404 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1848 100),(R Z6406 u94 94),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2932 49),(R Z7633 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4002 u72 72)⟩,⟨⟨Z1064,(R (R Z5599 u96 96) u102 102),Z1064,Z1064⟩,⟨Z2153,Z6572,Z2153,Z2153⟩,(R u127 Z3151 127),(R (R Z4748 u72 72) u76 76)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5003 u76 76) u96 96) u102 102),Z139,Z139⟩,⟨Z1367,(R Z5859 u112 112),Z1367,Z1367⟩,⟨(R u49 Z2515 49),(R Z6827 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3458⟩,⟨⟨Z502,(R (R Z5144 u96 96) u112 112),Z502,Z502⟩,⟨Z1517,Z6156,Z1517,Z1517⟩,⟨(R u113 Z2743 113),Z7299,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3729⟩,⟨⟨(R u15 Z761 15),(R Z5488 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1918 u102 102),Z6456,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2992,Z7674,Z2992,Z2992⟩,(R Z4114 u76 76)⟩,⟨⟨(R u88 Z1158 88),(R Z5678 u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u44 Z2246 44),Z6620,(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3198,(R Z4824 u72 72)⟩⟩,⟨⟨⟨(R u70 Z290 70),(R Z5030 u76 76),(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u20 Z1399 20),Z5980,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2538 113),Z6859,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3536⟩,⟨⟨Z579,(R Z5188 u112 112),Z579,Z579⟩,⟨(R Z1628 u24 24),Z6254,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z2815 63),(R Z7360 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3774⟩,⟨⟨(R u20 Z926 20),Z5526,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 Z2010 104),(R Z6494 u94 94),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z3045 127),(R Z7709 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R (R Z4518 u96 96) u102 102)⟩,⟨⟨(R Z1256 u17 17),(R (R Z5732 u96 96) u106 106),(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2327,Z6692,Z2327,Z2327⟩,(R u127 Z3250 127),(R (R Z4890 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4957 u76 76) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1295,(R (R Z5800 u102 102) u106 106),Z1295,Z1295⟩,⟨Z2361,Z6747,Z2361,Z2361⟩,(R u63 Z3272 63)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5076,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6020,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2621 113),Z7109,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3618⟩,⟨⟨Z677,(R Z5367 u96 96),Z677,Z677⟩,⟨(R Z1787 u36 36),Z6291,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u88 Z2903 88),Z7575,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3868⟩,⟨⟨Z1023,(R Z5571 u106 106),Z1023,Z1023⟩,⟨(R u44 Z2140 44),Z6555,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3112,(R Z7817 u118 118),Z3112,Z3112⟩,(R Z4718 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4978 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1324,(R (R Z5839 u106 106) u112 112),Z1324,Z1324⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6791 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3393⟩,⟨⟨Z459,(R Z5127 u96 96),Z459,Z459⟩,⟨Z1505,(R Z6128 u94 94),Z1505,Z1505⟩,⟨(R u100 Z2681 100),Z7142,(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3663⟩,⟨⟨(R u79 Z744 79),(R Z5413 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6412,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u113 Z2947 113),(R Z7639 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4030 u72 72)⟩,⟨⟨Z1075,(R Z5632 u106 106),Z1075,Z1075⟩,⟨Z2189,Z6588,Z2189,Z2189⟩,(R u127 Z3162 127),(R Z4756 u72 72)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z5008 u76 76) u96 96) u112 112),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1381,(R Z5869 u112 112),Z1381,Z1381⟩,⟨(R u113 Z2526 113),(R Z6831 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3489⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5158 u102 102) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1521,(R Z6162 u118 118),Z1521,Z1521⟩,⟨Z2767,(R Z7332 u94 94),Z2767,Z2767⟩,Z3745⟩,⟨⟨(R u15 Z765 15),(R Z5493 u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,Z6470,Z1923,Z1923⟩,⟨Z3004,Z7684,Z3004,Z3004⟩,(R Z4334 u102 102)⟩,⟨⟨(R u88 Z1165 88),(R Z5692 u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u44 Z2254 44),Z6658,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3215,(R Z4848 u72 72)⟩⟩,⟨⟨⟨(R (R (R u70 Z297 70) u72 72) u102 102),(R (R Z5039 u76 76) u106 106),(R (R (R u70 Z297 70) u72 72) u102 102),(R (R (R u70 Z297 70) u72 72) u102 102)⟩,⟨(R u20 Z1403 20),(R Z5985 u94 94),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6881 u118 118),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3553⟩,⟨⟨(R u44 Z585 44),Z5315,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6260,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2841 127),(R Z7395 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3823⟩,⟨⟨Z961,(R (R Z5535 u96 96) u106 106),Z961,Z961⟩,⟨Z2083,(R Z6511 u94 94),Z2083,Z2083⟩,⟨(R u127 Z3056 127),(R (R Z7728 u94 94) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4538 u96 96) u112 112)⟩,⟨⟨Z1262,(R (R Z5736 u96 96) u106 106),Z1262,Z1262⟩,⟨Z2344,Z6699,Z2344,Z2344⟩,(R u127 Z3254 127),(R Z4907 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21535 ok21535)
